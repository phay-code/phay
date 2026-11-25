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
/// Expressions, types, and patterns have distinct kinds even when they use the
/// same tokens and delimiters.
/// Kinds do not guarantee valid grammar: recovery can leave required items or
/// punctuation missing. Inspect children and diagnostics rather than assuming
/// every grammar node has a complete, valid shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CstKind {
    /// The complete source, including trivia. See [`crate::parse_source_file`]
    /// for the root's statement list in a parsed file.
    Root,
    /// A delimiter group, possibly missing its closing token.
    Group(Delimiter),
    /// A `def` keyword, binding pattern, optional `TypeAnnotation` after `:`,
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
    /// A value name with `::` qualification or explicit type arguments.
    /// Contains flat [`Self::NameSegment`] children, real `::` tokens, trivia,
    /// and any recovery errors in source order. A missing segment adds no node.
    /// A lone name without arguments uses [`Self::IdentifierExpression`].
    NamePathExpression,
    /// An identifier in a value name path, with consumed leading trivia and
    /// an optional [`Self::GenericArguments`] child. No name or arity checks apply.
    NameSegment,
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
    /// A bare [`Self::FunctionParameter`] or parenthesized
    /// [`Self::FunctionParameters`], the real `->`, and a full `Expression` body.
    /// Trivia stays in source order. Recovery can omit the body or retain
    /// depth-rejected syntax under `Error`. See [`crate::parse_expression`].
    FunctionExpression,
    /// A list of [`Self::FunctionParameter`] nodes inside their original
    /// parenthesis group. That group owns the delimiters, commas, and trivia.
    /// Empty lists and one trailing comma after a parameter are allowed.
    FunctionParameters,
    /// A binding pattern, with optional `:` and [`Self::TypeAnnotation`] in a
    /// parenthesized parameter list. A bare parameter has a name or wildcard
    /// pattern. Recovery can leave an `Error` in place of the pattern.
    FunctionParameter,
    /// An identifier other than `_` in a pattern, with consumed leading trivia.
    NamePattern,
    /// The identifier `_` in a pattern, with consumed leading trivia.
    WildcardPattern,
    /// A grouped pattern. Its sole child is the original parenthesis group,
    /// which contains the inner pattern or recovery errors.
    ParenthesizedPattern,
    /// A tuple pattern. Its sole child is the original parenthesis group,
    /// which owns the element patterns, commas, trivia, and recovery errors.
    /// Empty interiors and direct commas select this kind.
    TuplePattern,
    /// A record pattern whose sole child is its original brace group.
    /// The group contains [`Self::RecordPatternField`] nodes, real `..` tokens,
    /// commas, trivia, and recovery errors in source order.
    RecordPattern,
    /// An identifier field name, `:`, and a subpattern. A recovered field
    /// retains at least a real name or colon. The field name is not a pattern.
    RecordPatternField,
    /// A record value whose sole child is its original brace group.
    /// The group contains `RecordField` nodes, real commas, trivia, and any errors
    /// in source order. Empty records and one trailing comma are allowed; duplicate
    /// field names remain unchecked. Distinct from the record type [`Self::Record`].
    /// The wrapper span matches the group, excluding preceding trivia; delimiter
    /// accessors belong to the child group, not this wrapper.
    /// See [`crate::parse_expression`] for field inspection and recovery examples.
    RecordExpression,
    /// A block whose sole child is its original brace group.
    /// The group contains a [`Self::StatementList`] for parsed items. Empty
    /// blocks `{}` and `{;}` have no list; the latter keeps its semicolon in
    /// the group. In expression position, `{}` is a record, not a block.
    /// The span matches the group; delimiter accessors belong to that group.
    Block,
    /// The contents of a source file's root or a block's brace group.
    /// Contains [`Self::TypeDefinition`], [`Self::Definition`],
    /// [`Self::LetBinding`], [`Self::Module`], [`Self::Ruleset`], [`Self::Axiom`],
    /// and [`Self::Expression`] children in source order, with semicolons,
    /// consumed trivia, and any [`Self::Error`]
    /// nodes. Empty and trivia-only files and empty blocks have no list node.
    /// See [`crate::parse_source_file`] for syntax and an inspection example.
    StatementList,
    /// A `mod` keyword, identifier name, and [`Self::Block`] body. The
    /// containing [`Self::StatementList`] owns any following semicolon.
    /// Recovery can omit the name or body, or retain an over-depth body under
    /// [`Self::Error`]. Modules are items, not expressions.
    Module,
    /// A `ruleset` keyword, identifier name, and [`Self::Block`] body.
    /// The body accepts the same items as any block. Recovery can omit the name
    /// or body, or retain an over-depth body under [`Self::Error`].
    Ruleset,
    /// An `axiom` keyword with consumed leading trivia and no payload.
    /// The containing [`Self::StatementList`] owns any following semicolon.
    Axiom,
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
    /// A flat, source-ordered primary followed by projection and call suffixes
    /// and intervening trivia. Each suffix operates on the accumulated value to
    /// its left; suffix nodes do not contain a separate receiver child.
    /// Emitted only when at least one suffix occurs. Recovery can retain
    /// depth-rejected primaries or suffix groups under `Error` instead.
    /// See [`crate::parse_expression`] for syntax and an inspection example.
    PostfixExpression,
    /// A real `.` token, an identifier field name, and an optional direct
    /// [`Self::GenericArguments`] child, with consumed trivia. The arguments
    /// belong to the projection even when there is no subsequent call.
    /// Recovery may omit the name or retain skipped source under `Error`.
    ProjectionSuffix,
    /// A call suffix whose sole child is its original parenthesis group.
    /// Full `Expression` arguments, real commas, trivia, and recovery errors
    /// remain inside the group. Empty lists and trailing commas are allowed.
    /// The wrapper span matches the group, excluding preceding trivia; delimiter
    /// accessors belong to the group, not this suffix.
    /// The callee is the preceding prefix of [`Self::PostfixExpression`].
    CallSuffix,
    /// A `type` keyword and identifier name, with optional direct `TypeParameters`,
    /// header `Tuple`, and body `Type` children. Real punctuation and trivia
    /// remain between them. See [`crate::parse_type_definition`] for syntax.
    TypeDefinition,
    /// An optional `TypeParameters` prefix followed by a full `Type`, with trivia
    /// retained between them. No leading declaration colon is included. Recovery
    /// can omit the type; parameters are not bound or semantically checked here.
    TypeAnnotation,
    /// Identifier-only parameter declarations in one original bracket group.
    /// Empty lists and trailing commas after a name are valid.
    TypeParameters,
    /// A type expression wrapping one reference, union, intersection, definition,
    /// tuple, record, function, or literal-type node, with any attached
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
    /// A parameter `Tuple` or unsuffixed `TypeRef`, `->`, and a full return `Type`.
    /// A tuple retains its original parenthesis group; a shorthand parameter
    /// retains its reference directly, with no synthetic tuple. Trivia stays in
    /// source order.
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
    /// A nonempty type argument list with an optional trailing comma in one
    /// original bracket group. Recovery can leave items or a closer missing.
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
/// placeholder nodes. Generic argument and type parameter list wrappers retain
/// their original bracket group, which exposes the real delimiters.
///
/// Node data is read-only. Its debug output contains child IDs rather than
/// recursively expanded descendants or source spans.
#[derive(Debug)]
pub struct CstNode {
    /// Structural or grammar kind. A fixed group always
    /// starts with its real opening token, with preceding trivia outside it.
    kind: CstKind,
    /// Valid token/node IDs, in source order. Each child belongs to one parent;
    /// the root reaches every node and every source token exactly once. Child
    /// spans cover the node contiguously; only an empty root has no children.
    children: Vec<CstId>,
    /// `None` except for a group with a real closer. If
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

    /// Returns the real opener for a fixed group. Other node kinds return `None`.
    /// For wrappers such as generic argument lists, inspect their child group.
    pub fn opening_delimiter(&self) -> Option<CstId> {
        match self.kind {
            CstKind::Group(_) => self.children.first().copied(),
            _ => None,
        }
    }

    /// Returns a fixed group's real closer. Incomplete groups and other node
    /// kinds return `None`; wrappers expose delimiters on their child group.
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
/// [`crate::parse_source_file`], [`crate::parse_pattern`],
/// [`crate::parse_expression`], [`crate::parse_definition`], or
/// [`crate::parse_let_binding`]. Walk tokens with [`Self::leaves`].
/// Grouping, traversal, and destruction do not recurse through nesting. Type,
/// expression, and pattern recognition use bounded recursive descent. Debug
/// output summarizes the root ID and counts without expanding the tree.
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
    /// are included. Incomplete groups are marked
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
        let last = self.source.span(*children.last().unwrap()).unwrap();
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
            closing: None,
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
mod tests;
