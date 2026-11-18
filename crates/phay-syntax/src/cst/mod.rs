//! Read-only access to lossless concrete syntax trees (CSTs).
//!
//! [`Cst`] retains original source, tokens, and diagnostics, with read-only access
//! to delimiter groups and parsed constructs. Inspect nodes with [`Cst::node`]
//! and [`CstNode::children`]; [`CstKind`] describes their structural shapes.
//! [`Cst::source`] provides original text and locations for token and node IDs.
//!
//! Use [`crate::group`] to construct delimiter structure, or the crate's parsing
//! entry points to identify grammar. [`Cst`] documents the shared losslessness
//! guarantees and available constructors. Walk and reconstruct source with
//! [`Cst::leaves`], or format [`Cst::tree`] for an indented inspection view.

use std::fmt;

use crate::diagnostic::{Diagnostic, merge_diagnostics};
use crate::source::{CstId, Source};
use crate::token::{Delimiter, Token};

mod group;
mod leaves;
mod tree;

pub use group::group;
pub use leaves::Leaves;
pub use tree::RenderedTree;

/// The structural kind of a CST node.
///
/// [`crate::group`] produces only roots and fixed delimiter groups.
/// Grammar entry points add nodes for recognized constructs, parameter/argument
/// lists, and skipped error regions. See [`Cst`] for available constructors.
/// [`crate::parse_expression`] identifies value expressions, distinct from type
/// syntax using the same tokens and delimiters.
/// Kinds do not guarantee valid grammar: recovery can leave required items or
/// punctuation missing. Inspect children and diagnostics rather than assuming
/// every grammar node has a complete, valid shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CstKind {
    /// The complete source, including leading and trailing trivia.
    Root,
    /// A delimiter group, possibly missing its closing token.
    Group(Delimiter),
    /// A `def` keyword, identifier name, optional `TypeAnnotation` after `:`,
    /// `=`, and an `Expression` initializer. See [`crate::parse_definition`].
    /// Recovery may omit required fields; binding and recursion are not checked.
    Definition,
    /// A `let` binding with the same structure as `Definition` but its own keyword.
    /// Polymorphic annotations are retained without semantic checks; initializers
    /// use the supported grammar documented by [`crate::parse_expression`].
    LetBinding,
    /// A value expression containing one primary, postfix, unary, or binary form,
    /// plus any attached trivia. A depth-rejected primary group stays under `Error`
    /// instead. Trailing trivia stays with the enclosing scope unless recovery
    /// includes it in skipped source.
    /// Presence does not imply error-free input: recovery can retain an expression
    /// after skipped input, and malformed strings keep their expression nodes.
    /// See [`crate::parse_expression`] for syntax, diagnostics, and examples.
    Expression,
    /// A unary `-` token followed by its operand form, in source order with trivia.
    /// Recovery may leave an `Error` child between the operator and operand,
    /// replace a rejected operand with `Error`, or omit the operand.
    /// See [`crate::parse_expression`] for precedence and an inspection example.
    UnaryExpression,
    /// Left operand form, binary operator token, and right operand form, in source
    /// order with trivia. Operands are not wrapped in extra `Expression` nodes;
    /// explicit parentheses retain a [`Self::ParenthesizedExpression`] node.
    /// Recovery may leave an `Error` child after the operator, replace a rejected
    /// operand with `Error`, or omit the right operand. The operator token is
    /// always present.
    BinaryExpression,
    /// One original `StringLiteral` token used as a value, with leading trivia.
    /// Quotes and escapes are not decoded; malformed strings retain this shape
    /// and their lexical diagnostics. Distinct from [`Self::StringLiteralType`].
    /// See [`crate::parse_expression`] for an inspection example.
    StringLiteralExpression,
    /// One original `NumericLiteral` token used as a value, with leading trivia.
    /// Its unsigned integer or decimal variant and exact spelling remain unchanged,
    /// without conversion or value validation. Negation and division have their
    /// own nodes, [`Self::UnaryExpression`] and [`Self::BinaryExpression`].
    /// Inspect [`Token::NumericLiteral`]'s payload for that classification.
    /// Distinct from [`Self::NumericLiteralType`]; see [`crate::parse_expression`]
    /// for an inspection example.
    NumericLiteralExpression,
    /// One original identifier token used as a value, with consumed leading trivia.
    /// Names are not resolved or checked against declarations.
    IdentifierExpression,
    /// Grouping whose sole child is its original parenthesis group. The group
    /// contains one `Expression` with surrounding trivia; recovery may retain
    /// errors or omit the expression. Unlike [`Self::TupleExpression`], there is
    /// significant content and no direct comma in the original group interior.
    /// The wrapper span matches the group, excluding preceding trivia, and
    /// delimiter accessors belong to the group, not this wrapper.
    ParenthesizedExpression,
    /// A tuple value whose sole child is its original parenthesis group. Empty
    /// interiors and interiors with a direct comma use this kind, even during
    /// recovery. Elements are `Expression` children inside that group, with
    /// punctuation, trivia, and any errors retained in source order.
    /// `(x,)` is a one-element tuple, distinct from grouping `(x)`.
    /// The wrapper span matches the group; delimiter accessors belong to the group.
    TupleExpression,
    /// A collection value whose sole child is its original bracket group.
    /// Full `Expression` elements, commas, trivia, and any errors remain inside
    /// the group in source order. Empty and singleton collections keep this shape;
    /// order and duplicates remain uninterpreted. Distinct from [`Self::Collection`].
    /// The wrapper span matches the group; delimiter accessors belong to the group.
    CollectionExpression,
    /// A record value whose sole child is its original brace group.
    /// The group contains `RecordField` nodes, real commas, trivia, and any errors
    /// in source order. Empty records and one trailing comma are allowed; duplicate
    /// field names remain unchecked. Distinct from the record type [`Self::Record`].
    /// The wrapper span matches the group, excluding preceding trivia; delimiter
    /// accessors belong to the child group, not this wrapper.
    /// See [`crate::parse_expression`] for field inspection and recovery examples.
    RecordExpression,
    /// A block whose sole child is its original brace group.
    /// The group contains [`Self::Definition`], [`Self::LetBinding`], and
    /// [`Self::Expression`] statement nodes in source order. Semicolon
    /// terminators are separate token children of the group, not part of the
    /// statements. Recovery can retain skipped input under [`Self::Error`].
    /// `{;}` has no statement nodes; `{}` is an empty record.
    /// The span matches the group; delimiter accessors belong to that group.
    /// See [`crate::parse_expression`] for an example of inspecting statements.
    BlockExpression,
    /// An identifier field name, real `:`, and full `Expression` value in a record.
    /// The name and colon are direct token children; the name is not an
    /// `IdentifierExpression`. The field includes consumed leading trivia, and
    /// its value expression includes trivia consumed after the colon. Separating
    /// commas stay in the brace group.
    /// Recovery may omit the name, colon, or value and retain skipped source under
    /// `Error`; a real name or colon always remains. Distinct from the type
    /// property [`Self::RecordProperty`]. No binding or duplicate-field rules are
    /// applied here.
    RecordField,
    /// A flat, source-ordered primary followed by projection/call/index suffixes
    /// and intervening trivia. Each suffix operates on the accumulated value to
    /// its left; suffix nodes do not contain a separate receiver child.
    /// Emitted only when at least one suffix occurs. Recovery can retain
    /// depth-rejected primaries or suffix groups under `Error` instead.
    /// See [`crate::parse_expression`] for syntax and an inspection example.
    PostfixExpression,
    /// A real `.` token followed by an identifier field name, with consumed
    /// leading/intervening trivia. Recovery may omit the name or retain skipped
    /// source under `Error`. The field token is not an `IdentifierExpression`.
    ProjectionSuffix,
    /// A call suffix whose sole child is its original parenthesis group.
    /// Full `Expression` arguments, real commas, trivia, and recovery errors
    /// remain inside the group. Empty lists and trailing commas are allowed.
    /// The wrapper span matches the group, excluding preceding trivia; delimiter
    /// accessors belong to the group, not this suffix.
    /// The callee is the preceding prefix of [`Self::PostfixExpression`].
    CallSuffix,
    /// An index suffix whose sole child is its original bracket group.
    /// Its shape follows [`Self::CallSuffix`], with full expressions as indices.
    /// Zero indices, multiple indices, and one tuple/collection-valued index
    /// remain distinct syntax; their validity and meaning are not checked here.
    IndexSuffix,
    /// A `type` keyword and identifier name, with optional direct `TypeParameters`,
    /// header `Tuple`, and body `Type` children. Real punctuation and trivia
    /// remain between them. See [`crate::parse_type_definition`] for syntax.
    TypeDefinition,
    /// An optional `TypeParameters` prefix followed by a full `Type`, with trivia
    /// retained between them. No leading declaration colon is included. Recovery
    /// can omit the type; parameters are not bound or semantically checked here.
    TypeAnnotation,
    /// Identifier-only parameter declarations, with real angle delimiters, commas,
    /// and trivia. Empty lists and trailing commas after a name are valid.
    TypeParameters,
    /// A type expression wrapping one reference, union, intersection, definition,
    /// tuple, collection, record, function, or literal-type node, with any attached
    /// trivia.
    /// A depth-rejected form is retained under `Error` instead.
    Type,
    /// A string singleton type, retaining one original `StringLiteral` token and
    /// any leading trivia. Quotes and escapes are not decoded. Lexically malformed
    /// strings keep this kind and their diagnostics; no value is computed here.
    StringLiteralType,
    /// A numeric singleton type: an optional `-`, then one integer or decimal,
    /// or two integers separated by `/`. The sign, slash, numbers, and consumed
    /// trivia remain direct token children.
    /// Recovery may omit required numbers after a real minus or slash. No numeric
    /// conversion or denominator validation occurs. See [`crate::parse_type`].
    NumericLiteralType,
    /// A tuple whose sole child is its original parenthesis group. Parsed
    /// elements are children of that group, interleaved with commas and trivia.
    /// An empty tuple retains only real delimiters and trivia inside the group.
    /// A singleton tuple preserves grouping syntax, with or without a trailing
    /// comma; it denotes its element's type.
    /// Delimiter accessors belong to the child group, not this wrapper.
    Tuple,
    /// A collection whose sole child is its original bracket group. Parsed full
    /// type elements are children of that group, interleaved with commas and trivia.
    /// Empty and singleton collections retain this shape; elements stay in source
    /// order, including duplicates, without semantic interpretation.
    /// The wrapper's span matches the group, excluding preceding trivia.
    /// Delimiter accessors belong to the child group, not this wrapper; recovery
    /// may leave it incomplete or retain skipped input under `Error` nodes.
    /// See [`crate::parse_type`] for collection syntax and an inspection example.
    Collection,
    /// A parameter `Tuple`, `->`, and a full return `Type`, with intervening trivia.
    /// Parameters remain inside the tuple's original parenthesis group.
    /// Return types consume complete unions and intersections; chained arrows
    /// associate to the right. Recovery may omit required syntax or retain
    /// depth-rejected parameters/returns under `Error` nodes.
    FunctionType,
    /// A record whose sole child is its original brace group. The group contains
    /// `RecordProperty` nodes and `..` tokens in source order, with real commas,
    /// delimiters, and trivia. Marker placement and duplicate names are unchecked.
    Record,
    /// An identifier property name, `:`, and a full `Type`; recovery may omit
    /// required syntax. The type can contain declarations or nested records.
    RecordProperty,
    /// A flat sequence of union operands and `|` tokens, not a binary operator tree.
    /// Emitted only when a real `|` occurs; recovery may omit operands.
    Union,
    /// A flat sequence of intersection operands and `&` tokens, not a binary
    /// operator tree. Emitted only when a real `&` occurs; recovery may omit
    /// operands. See [`crate::parse_type`] for precedence.
    Intersection,
    /// Flat, source-ordered `TypeSegment` children with real `::` separators and
    /// an optional direct `Tuple` child for the whole reference. An absent suffix
    /// and an empty suffix remain distinct: `Foo` has no tuple, while `Foo()` does.
    TypeRef,
    /// An identifier token with an optional `GenericArguments` child and trivia.
    TypeSegment,
    /// A nonempty angle-bracketed argument list with an optional trailing comma;
    /// recovery can leave items or a closer missing.
    GenericArguments,
    /// Source retained while skipping malformed or extra input during recovery.
    Error,
}

/// A node's kind, source-ordered children, and delimiter completion information.
///
/// Children refer to original tokens or other nodes by ID; spans live in the
/// owning [`Cst`]'s [`Source`]. Opening and present closing delimiters are token
/// children, not text synthesized by the node. Trivia and invalid input remain
/// ordinary leaves in their original positions.
///
/// A group's span starts at its opener and ends after its real closer, or at
/// the recovery/EOF boundary if incomplete. It includes all internal trivia,
/// but no trivia outside the group. Only an empty root has no children and a
/// zero-width span.
///
/// Grammar node spans cover their consumed children, including attached trivia;
/// child spans cover the node contiguously. Missing syntax contributes no empty
/// placeholder nodes. Generic argument and type parameter lists start at their
/// real `<` and expose any real `>` through the delimiter accessors, even when
/// their contents required recovery.
///
/// Node data is read-only. Its debug output contains child IDs rather than
/// recursively expanded descendants or source spans.
#[derive(Debug)]
pub struct CstNode {
    /// Structural or grammar kind. A fixed group or angle-bracketed list always
    /// starts with its real opening token, with preceding trivia outside it.
    kind: CstKind,
    /// Valid token/node IDs, in source order. Each child belongs to one parent;
    /// the root reaches every node and every source token exactly once. Child
    /// spans cover the node contiguously; only an empty root has no children.
    children: Vec<CstId>,
    /// `None` except for a group or angle-bracketed list with a real closer. If
    /// present, this is also the last child and identifies the matching closing
    /// token, not another leaf.
    closing: Option<CstId>,
}

impl CstNode {
    /// Returns the node's structural or grammar category.
    pub fn kind(&self) -> CstKind {
        self.kind
    }

    /// Returns direct child IDs in source order, including delimiter tokens,
    /// trivia, and invalid input. This does not traverse descendants.
    pub fn children(&self) -> &[CstId] {
        &self.children
    }

    /// Returns the real opener for a fixed group, generic argument list, or type
    /// parameter list. Other node kinds return `None`; for record values, blocks, and
    /// call/index suffixes, inspect their child group instead.
    pub fn opening_delimiter(&self) -> Option<CstId> {
        match self.kind {
            CstKind::Group(_) | CstKind::GenericArguments | CstKind::TypeParameters => {
                self.children.first().copied()
            }
            _ => None,
        }
    }

    /// Returns a fixed group's, generic argument list's, or type parameter list's
    /// real closer. Record values, blocks, and call/index suffixes expose their delimiters
    /// on the child group.
    /// Incomplete groups/lists and other node kinds return `None`.
    /// Inspect [`Self::kind`] to distinguish those cases.
    ///
    /// Missing closers contribute no token or source text. A present closer's
    /// ID also occurs once in [`Self::children`]; this accessor only references it.
    pub fn closing_delimiter(&self) -> Option<CstId> {
        self.closing
    }
}

/// A lossless syntax tree with its original source, tokens, locations, and errors.
///
/// The root covers the complete source, including empty input. Each source
/// token is reachable exactly once through source-ordered children, including
/// whitespace, comments, and malformed input. Missing syntax adds no synthetic
/// tokens. [`CstKind`] and [`CstNode`] describe the structure, including incomplete
/// nodes produced by recovery.
///
/// All original token IDs and spans remain valid after grouping or parsing.
/// Token and node lookups accept the same ID type but return `None` for the other
/// kind of ID. Keep IDs with their owning tree; [`CstId`] describes source-local
/// identity and reparse limits. Use [`Self::source`] for text and location lookups.
///
/// Construct with [`crate::group`], [`crate::parse_type`],
/// [`crate::parse_type_definition`], [`crate::parse_type_annotation`],
/// [`crate::parse_expression`], [`crate::parse_definition`], or
/// [`crate::parse_let_binding`]. Walk tokens with [`Self::leaves`].
/// Grouping, traversal, and destruction do not recurse through nesting; type and
/// expression recognition use bounded recursive descent. Debug output summarizes
/// the root ID and counts without dumping source text or expanding the tree.
/// Use [`Self::tree`] for an expanded, indented view with token text.
pub struct Cst {
    /// Owns immutable text and the side table: token spans followed by one span
    /// per arena node. Diagnostics allocate no entries.
    source: Source,
    /// Original token order and payloads, unchanged from lexical output.
    tokens: Vec<Token>,
    /// Node `i` has span-table ID `tokens.len() + i`. Child IDs form an acyclic
    /// tree with one root; original token IDs are never renumbered. Keeping child
    /// IDs rather than owned child nodes also makes tree destruction nonrecursive.
    nodes: Vec<CstNode>,
    /// A valid node ID whose kind is `Root` and whose span is the whole source.
    root: CstId,
    /// Ordered by primary start byte. Stage order breaks ties: lexical, grouping,
    /// then grammar. Each stage retains its emission order.
    diagnostics: Vec<Diagnostic>,
}

impl Cst {
    /// Returns the root node's ID, including for an empty source.
    pub fn root(&self) -> CstId {
        self.root
    }

    /// Returns the unchanged original source and locations for tokens and nodes.
    ///
    /// Use [`Source::slice`] or [`Source::span`] with either kind of ID.
    ///
    /// ```
    /// use phay_syntax::{group, lex, source::Span};
    ///
    /// let lexed = lex(" (x) ");
    /// let name = lexed.token_id(2).unwrap();
    /// let tree = group(lexed);
    /// let parens = tree.node(tree.root()).unwrap().children()[1];
    /// assert_eq!(tree.source().slice(name), Some("x")); // The token ID survives grouping.
    /// assert_eq!(tree.source().span(name), Some(Span { start: 2, end: 3 }));
    /// assert_eq!(tree.source().slice(parens), Some("(x)"));
    /// assert!(tree.node(name).is_none()); // Token and node lookups distinguish the IDs.
    /// assert!(tree.token(parens).is_none());
    /// ```
    pub fn source(&self) -> &Source {
        &self.source
    }

    /// Returns all original tokens in source order. This is the flat lexical
    /// stream; use [`Self::leaves`] to select tokens by subtree.
    pub fn tokens(&self) -> &[Token] {
        &self.tokens
    }

    /// Returns the original token's ID at `index`, or `None` past the token list.
    /// Node entries in the span table do not extend this token index range.
    pub fn token_id(&self, index: usize) -> Option<CstId> {
        self.tokens.get(index)?;
        self.source.id(index)
    }

    /// Returns the token for an ID, or `None` for node or out-of-range IDs.
    /// Supply an ID from this tree; foreign IDs with valid indices are not detected.
    pub fn token(&self, id: CstId) -> Option<&Token> {
        self.tokens.get(id.index())
    }

    /// Returns the node for an ID, or `None` for token or out-of-range IDs.
    /// Supply an ID from this tree; foreign IDs with valid indices are not detected.
    pub fn node(&self, id: CstId) -> Option<&CstNode> {
        let index = id.index().checked_sub(self.tokens.len())?;
        self.nodes.get(index)
    }

    /// Iterates over the token IDs beneath `id`, in source order.
    ///
    /// Pass [`Self::root`] for the whole tree, any node ID for its subtree, or a
    /// token ID to yield just that token. Includes real delimiters, trivia, and
    /// invalid input; missing closers add no leaves. An empty root yields nothing.
    /// Concatenating the leaves' source slices reconstructs the starting ID's text.
    /// Unlike [`Self::tokens`], this follows the tree and can select a subtree.
    ///
    /// Traversal is lazy and nonrecursive, with auxiliary memory proportional to
    /// nesting depth. Returns `None` for out-of-range IDs. Supply an ID from this
    /// tree; foreign IDs with valid indices are not detected.
    ///
    /// ```
    /// use phay_syntax::{group, lex};
    ///
    /// let source = " (a [b]) tail";
    /// let tree = group(lex(source));
    /// let parens = tree.node(tree.root()).unwrap().children()[1];
    /// let text: String = tree.leaves(parens).unwrap()
    ///     .map(|id| tree.source().slice(id).unwrap())
    ///     .collect();
    /// assert_eq!(text, "(a [b])");
    ///
    /// let reconstructed: String = tree.leaves(tree.root()).unwrap()
    ///     .map(|id| tree.source().slice(id).unwrap())
    ///     .collect();
    /// assert_eq!(reconstructed, source); // Includes trivia outside the subtree too.
    /// ```
    pub fn leaves(&self, id: CstId) -> Option<Leaves<'_>> {
        Leaves::new(self, id)
    }

    /// Returns an indented view of a whole tree, subtree, or single token.
    ///
    /// Use with `{}` formatting or `.to_string()`. Each node or token occupies
    /// one line, with two spaces per nesting level starting at zero for `id`.
    /// Tokens show their variant name and quoted original spelling, escaping
    /// quotes, backslashes, and control characters. Numeric labels use the inner
    /// [`crate::token::NumericLiteral`] variant name. Trivia and invalid input
    /// are included. Incomplete groups and angle-bracketed lists are marked
    /// `(missing closer)` without adding synthetic tokens. Stray closing tokens
    /// remain visible as ordinary leaves.
    /// There is no trailing newline. IDs, spans, and diagnostics are not printed.
    ///
    /// Creating the view borrows the tree without traversing it. Formatting
    /// streams output without recursive traversal or collecting an intermediate
    /// string; auxiliary memory follows nesting depth. Deep indentation can make
    /// output much larger than the source. This is an inspection aid, not a
    /// serialization format; [`Self::leaves`] can reconstruct original text.
    ///
    /// Returns `None` for out-of-range IDs. Supply an ID from this tree; foreign
    /// IDs with valid indices are not detected.
    ///
    /// ```
    /// use phay_syntax::{group, lex};
    ///
    /// let cst = group(lex("([)"));
    /// let view = cst.tree(cst.root()).unwrap();
    /// assert_eq!(view.to_string(), concat!(
    ///     "Root\n",
    ///     "  Group(Parenthesis)\n",
    ///     "    OpenParen \"(\"\n",
    ///     "    Group(Bracket) (missing closer)\n",
    ///     "      OpenBracket \"[\"\n",
    ///     "    CloseParen \")\"",
    /// ));
    /// ```
    pub fn tree(&self, id: CstId) -> Option<RenderedTree<'_>> {
        RenderedTree::new(self, id)
    }

    /// Returns lexical, grouping, and grammar errors ordered by primary start byte.
    ///
    /// Includes the errors retained from [`crate::Lexed::diagnostics`] and those
    /// added during grouping or parsing. [`Diagnostic`] describes the primary
    /// span to highlight and any related opener locations.
    ///
    /// At the same position, lexical errors precede grouping errors, followed by
    /// grammar errors. Each stage retains emission order; missing closers follow
    /// innermost-first when several constructs finish together. Related opening
    /// spans do not affect ordering, and no diagnostics are deduplicated.
    ///
    /// ```
    /// use phay_syntax::{diagnostic::DiagnosticKind, group, lex};
    ///
    /// let tree = group(lex(") @"));
    /// let errors = tree.diagnostics();
    /// // Source order wins even though grouping detects ')' after lexing detects '@'.
    /// assert!(matches!(errors[0].kind, DiagnosticKind::UnexpectedClosingDelimiter { .. }));
    /// assert!(matches!(errors[1].kind, DiagnosticKind::UnrecognizedCharacter { character: '@' }));
    /// assert_eq!(errors[0].span.start, 0);
    /// assert_eq!(errors[1].span.start, 2);
    /// ```
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    /// Appends a nonempty grammar node after recognition. Children must be disjoint
    /// source-ordered ranges from an original scope or completed grammar nodes.
    /// Scope edges are replaced after allocation; transient duplicate edges are
    /// private to construction. Each allocation appends a node and its span.
    pub(crate) fn append_grammar_node(&mut self, kind: CstKind, children: Vec<CstId>) -> CstId {
        debug_assert!(!matches!(kind, CstKind::Root | CstKind::Group(_)));
        let first = self.source.span(children[0]).unwrap();
        let last_id = *children.last().unwrap();
        let last = self.source.span(last_id).unwrap();
        let closing = (matches!(kind, CstKind::GenericArguments | CstKind::TypeParameters)
            && self.token(last_id) == Some(&Token::GreaterThan))
        .then_some(last_id);
        debug_assert_eq!(
            self.source.span_count(),
            self.tokens.len() + self.nodes.len()
        );
        let id = self
            .source
            .alloc_span(crate::source::Span {
                start: first.start,
                end: last.end,
            })
            .unwrap();
        self.nodes.push(CstNode {
            kind,
            children,
            closing,
        });
        id
    }

    /// Replaces only root edges after all grammar events are materialized. The
    /// root ID and span stay valid; every original child must occur exactly once
    /// beneath these new edges. Transient duplicate edges must not escape parsing.
    pub(crate) fn finish_parse(&mut self, children: Vec<CstId>, diagnostics: Vec<Diagnostic>) {
        let root = self.root.index() - self.tokens.len();
        self.nodes[root].children = children;
        self.diagnostics = merge_diagnostics(std::mem::take(&mut self.diagnostics), diagnostics);
    }

    /// Reparents a parsed fixed-group interior without allocating another group
    /// occurrence. The original real delimiters, completion metadata, and span
    /// must remain unchanged; every old interior child must still occur once.
    pub(crate) fn finish_group_parse(&mut self, id: CstId, children: Vec<CstId>) {
        let index = id.index() - self.tokens.len();
        debug_assert!(matches!(self.nodes[index].kind, CstKind::Group(_)));
        self.nodes[index].children = children;
    }
}

impl fmt::Debug for Cst {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Cst")
            .field("root", &self.root)
            .field("token_count", &self.tokens.len())
            .field("node_count", &self.nodes.len())
            .field("diagnostic_count", &self.diagnostics.len())
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::{Cst, CstKind, CstNode};
    use crate::diagnostic::{Diagnostic, DiagnosticKind};
    use crate::lex;
    use crate::source::{Source, Span};
    use crate::token::{Delimiter, Token};

    /// Assembles a root-only fixture without classifying or matching delimiters.
    fn flat_tree(text: &str) -> Cst {
        let lexed = lex(text);
        let children = (0..lexed.tokens().len())
            .map(|index| lexed.token_id(index).unwrap())
            .collect();
        let (mut source, tokens, diagnostics) = lexed.into_parts();
        let root = source
            .alloc_span(Span {
                start: 0,
                end: text.len(),
            })
            .unwrap();
        Cst {
            source,
            tokens,
            nodes: vec![CstNode {
                kind: CstKind::Root,
                children,
                closing: None,
            }],
            root,
            diagnostics,
        }
    }

    /// Assembles a known complete group with trivia outside it; not a grouper.
    fn complete_group_tree() -> Cst {
        let lexed = lex(" (x) ");
        let ids: Vec<_> = (0..lexed.tokens().len())
            .map(|index| lexed.token_id(index).unwrap())
            .collect();
        let (mut source, tokens, diagnostics) = lexed.into_parts();
        let group = source.alloc_span(Span { start: 1, end: 4 }).unwrap();
        let root = source.alloc_span(Span { start: 0, end: 5 }).unwrap();
        Cst {
            source,
            tokens,
            nodes: vec![
                CstNode {
                    kind: CstKind::Group(Delimiter::Parenthesis),
                    children: vec![ids[1], ids[2], ids[3]],
                    closing: Some(ids[3]),
                },
                CstNode {
                    kind: CstKind::Root,
                    children: vec![ids[0], group, ids[4]],
                    closing: None,
                },
            ],
            root,
            diagnostics,
        }
    }

    #[test]
    fn empty_source_has_a_root_but_no_source_or_eof_tokens() {
        let tree = flat_tree("");
        let root = tree.root();
        let node = tree.node(root).unwrap();
        assert_eq!(root.index(), 0);
        assert_eq!(node.kind(), CstKind::Root);
        assert!(node.children().is_empty());
        assert_eq!(node.opening_delimiter(), None);
        assert_eq!(node.closing_delimiter(), None);
        assert!(tree.tokens().is_empty());
        assert_eq!(tree.token_id(0), None);
        assert_eq!(tree.token(root), None);
        assert_eq!(tree.source().span_count(), 1);
        assert_eq!(tree.source().span(root), Some(Span { start: 0, end: 0 }));
        assert_eq!(tree.source().slice(root), Some(""));
    }

    #[test]
    fn complete_group_keeps_delimiter_leaves_and_surrounding_trivia_in_order() {
        let tree = complete_group_tree();
        let root = tree.node(tree.root()).unwrap();
        assert_eq!(root.kind(), CstKind::Root);
        assert_eq!(root.opening_delimiter(), None);
        assert_eq!(root.closing_delimiter(), None);
        assert_eq!(root.children().len(), 3);
        assert_eq!(
            tree.token(root.children()[0]),
            Some(&Token::Trivia(" ".into()))
        );
        assert_eq!(
            tree.token(root.children()[2]),
            Some(&Token::Trivia(" ".into()))
        );

        let group_id = root.children()[1];
        let group = tree.node(group_id).unwrap();
        assert_eq!(group.kind(), CstKind::Group(Delimiter::Parenthesis));
        let expected: Vec<_> = (1..=3).map(|index| tree.token_id(index).unwrap()).collect();
        assert_eq!(group.children(), expected);
        assert_eq!(group.opening_delimiter(), Some(expected[0]));
        assert_eq!(group.closing_delimiter(), Some(expected[2]));
        assert_eq!(tree.token(expected[0]), Some(&Token::OpenParen));
        assert_eq!(tree.token(expected[2]), Some(&Token::CloseParen));
        assert_eq!(
            tree.source().span(group_id),
            Some(Span { start: 1, end: 4 })
        );
        assert_eq!(tree.source().slice(group_id), Some("(x)"));
        assert_eq!(tree.source().slice(tree.root()), Some(" (x) "));
    }

    #[test]
    fn token_and_node_id_ranges_are_disjoint_and_out_of_range_lookups_are_safe() {
        let tree = complete_group_tree();
        for index in 0..tree.tokens().len() {
            let id = tree.token_id(index).unwrap();
            assert_eq!(id.index(), index);
            assert_eq!(tree.token(id), Some(&tree.tokens()[index]));
            assert!(tree.node(id).is_none());
        }
        let group = tree.node(tree.root()).unwrap().children()[1];
        assert_eq!(group.index(), tree.tokens().len());
        assert_eq!(tree.root().index(), tree.tokens().len() + 1);
        assert_eq!(tree.token(group), None);
        assert_eq!(tree.token(tree.root()), None);
        assert_eq!(tree.token_id(tree.tokens().len()), None);
        assert_eq!(tree.token_id(usize::MAX), None);

        // Manufacture only an out-of-range index, not an ownership-check fixture:
        // foreign IDs with in-range indices are deliberately not detected.
        let mut other = Source::new("");
        for _ in 0..=tree.source().span_count() {
            other.alloc_span(Span { start: 0, end: 0 }).unwrap();
        }
        let out_of_range = other.id(tree.source().span_count()).unwrap();
        assert_eq!(tree.token(out_of_range), None);
        assert!(tree.node(out_of_range).is_none());
        assert_eq!(tree.source().span(out_of_range), None);
    }

    #[test]
    fn original_tokens_diagnostics_and_token_spans_survive_node_allocation() {
        let tree = flat_tree("@name");
        assert_eq!(tree.source().text(), "@name");
        assert_eq!(
            tree.tokens(),
            &[Token::Invalid("@".into()), Token::Identifier("name".into())],
        );
        let invalid = tree.token_id(0).unwrap();
        let name = tree.token_id(1).unwrap();
        assert_eq!(tree.source().span(invalid), Some(Span { start: 0, end: 1 }));
        assert_eq!(tree.source().span(name), Some(Span { start: 1, end: 5 }));
        assert_eq!(tree.source().slice(name), Some("name"));
        assert_eq!(tree.source().span_count(), 3);
        assert_eq!(
            tree.diagnostics(),
            &[Diagnostic {
                kind: DiagnosticKind::UnrecognizedCharacter { character: '@' },
                span: Span { start: 0, end: 1 },
            }],
        );
    }

    #[test]
    fn incomplete_group_metadata_adds_no_synthetic_source_token() {
        let lexed = lex("(x");
        let opening = lexed.token_id(0).unwrap();
        let name = lexed.token_id(1).unwrap();
        let (mut source, tokens, mut diagnostics) = lexed.into_parts();
        let group = source.alloc_span(Span { start: 0, end: 2 }).unwrap();
        let root = source.alloc_span(Span { start: 0, end: 2 }).unwrap();
        diagnostics.push(Diagnostic {
            kind: DiagnosticKind::MissingClosingDelimiter {
                delimiter: Delimiter::Parenthesis,
                opening: Span { start: 0, end: 1 },
            },
            span: Span { start: 2, end: 2 },
        });
        let tree = Cst {
            source,
            tokens,
            nodes: vec![
                CstNode {
                    kind: CstKind::Group(Delimiter::Parenthesis),
                    children: vec![opening, name],
                    closing: None,
                },
                CstNode {
                    kind: CstKind::Root,
                    children: vec![group],
                    closing: None,
                },
            ],
            root,
            diagnostics,
        };
        let node = tree.node(group).unwrap();
        assert_eq!(node.kind(), CstKind::Group(Delimiter::Parenthesis));
        assert_eq!(node.opening_delimiter(), Some(opening));
        assert_eq!(node.closing_delimiter(), None);
        assert_eq!(node.children(), [opening, name]);
        assert_eq!(tree.tokens().len(), 2);
        assert_eq!(tree.source().span_count(), 4);
        assert_eq!(tree.source().slice(group), Some("(x"));
        assert_eq!(tree.diagnostics().len(), 1);
        assert_eq!(tree.diagnostics()[0].span, Span { start: 2, end: 2 });
    }

    #[test]
    fn nested_nodes_are_arena_references_not_recursively_owned_children() {
        let lexed = lex("([])");
        let ids: Vec<_> = (0..lexed.tokens().len())
            .map(|index| lexed.token_id(index).unwrap())
            .collect();
        let (mut source, tokens, diagnostics) = lexed.into_parts();
        let inner = source.alloc_span(Span { start: 1, end: 3 }).unwrap();
        let outer = source.alloc_span(Span { start: 0, end: 4 }).unwrap();
        let root = source.alloc_span(Span { start: 0, end: 4 }).unwrap();
        let tree = Cst {
            source,
            tokens,
            nodes: vec![
                CstNode {
                    kind: CstKind::Group(Delimiter::Bracket),
                    children: vec![ids[1], ids[2]],
                    closing: Some(ids[2]),
                },
                CstNode {
                    kind: CstKind::Group(Delimiter::Parenthesis),
                    children: vec![ids[0], inner, ids[3]],
                    closing: Some(ids[3]),
                },
                CstNode {
                    kind: CstKind::Root,
                    children: vec![outer],
                    closing: None,
                },
            ],
            root,
            diagnostics,
        };
        assert_eq!(tree.node(root).unwrap().children(), [outer]);
        assert_eq!(
            tree.node(outer).unwrap().children(),
            [ids[0], inner, ids[3]]
        );
        assert_eq!(tree.node(inner).unwrap().children(), [ids[1], ids[2]]);
        assert_eq!(tree.source().slice(inner), Some("[]"));
        assert_eq!(tree.source().slice(outer), Some("([])"));
        assert_eq!(tree.source().span_count(), 7);
    }

    #[test]
    fn token_and_root_spans_share_the_original_utf8_byte_coordinates() {
        let tree = flat_tree("\"é\"");
        let token = tree.token_id(0).unwrap();
        assert_ne!(token, tree.root());
        assert_eq!(tree.source().span(token), Some(Span { start: 0, end: 4 }));
        assert_eq!(tree.source().span(tree.root()), tree.source().span(token));
        assert_eq!(tree.source().slice(tree.root()), Some("\"é\""));
        assert_eq!(
            tree.token(token),
            Some(&Token::StringLiteral("\"é\"".into()))
        );
    }

    #[test]
    fn debug_output_summarizes_the_tree_and_keeps_node_children_id_based() {
        let tree = complete_group_tree();
        let summary = format!("{tree:?}");
        assert!(summary.contains("root: CstId("));
        assert!(summary.contains("token_count: 5"));
        assert!(summary.contains("node_count: 2"));
        assert!(!summary.contains(" (x) "));
        assert!(!summary.contains("Span"));
        let group = tree.node(tree.root()).unwrap().children()[1];
        let node = format!("{:?}", tree.node(group).unwrap());
        assert!(node.contains("Group(Parenthesis)"));
        assert!(node.contains("CstId("));
        assert!(!node.contains("Span"));
        assert!(!node.contains("Identifier"));
    }
}
