//! Internal grammar parsing over a grouped CST.
//!
//! A cursor reads one root or group's direct children, treating nested groups as
//! single items. Lookahead ignores trivia; consumption records raw child positions
//! so callers can retain skipped trivia when constructing grammar nodes. Helpers
//! borrow the tree without allocating syntax IDs or changing existing diagnostics.
//!
//! Fixed delimiter groups get their own cursor, with their real opener and
//! closer outside its input range. Grammar rules decide what may be empty.
//!
//! Public entry points group lexical input before recognizing syntax.
//! `types` recognizes types, type definitions, and type annotations.
//! `patterns` recognizes binding patterns in declarations and function parameters.
//! `values` recognizes expressions and `def`/`let` declarations, delegating
//! declaration annotations to `types`. `modules` parses modules and rulesets with
//! explicit block bodies, and `statements` shares item rules between files
//! and `blocks`. All use event and recovery support in `grammar`.
//! `build` appends grammar nodes only after immutable recognition cursors drop.

use crate::cst::{Cst, CstKind};
use crate::diagnostic::{Diagnostic, DiagnosticKind, ExpectedSyntax as Expected};
use crate::source::{CstId, Span};
use crate::token::Token;

mod blocks;
mod build;
mod grammar;
mod modules;
mod patterns;
mod statements;
mod types;
mod values;

/// Maximum simultaneously active recursive type constructs accepted by the parsers.
///
/// Deeper input is preserved in an error node and skipped iteratively, rather
/// than descending further on the call stack. Type argument lists, type tuple
/// and record interiors, definition bodies, and function return types share
/// this budget. It also applies to type arguments in value paths and projections.
/// Flat unions, intersections, paths, and parameter declarations do not themselves
/// consume it.
pub const MAX_TYPE_NESTING: usize = 64;

/// Maximum active expression and pattern group interiors, explicit blocks,
/// and function bodies combined.
///
/// Grouping, tuple, record, call-argument, and function-parameter interiors
/// share this budget with grouped, tuple, and record pattern interiors, expression
/// blocks, module bodies, ruleset bodies, and function bodies, independently of
/// [`MAX_TYPE_NESTING`]. Literals, name paths, postfix operations, and operator
/// chains do not themselves consume it.
/// Rejected groups and function bodies are retained under error nodes without
/// recursive descent. The budget is restored for following elements and
/// suffixes. It bounds recursion, not CST depth: operator nodes can nest more
/// deeply.
pub const MAX_EXPRESSION_NESTING: usize = 64;

/// Parses one complete pattern into a lossless CST.
///
/// An identifier is a name pattern, except `_`, which is a wildcard. `(p)` groups
/// a pattern, `(p,)` is a singleton tuple, and `()` is an empty tuple. Tuple
/// elements are patterns, so tuples may nest. One trailing comma is allowed
/// after an element.
///
/// A record pattern is a comma-separated list of `field: pattern` entries and
/// `..` markers in braces. Field names are identifiers; shorthand is not
/// supported. Records can be empty, can nest with other patterns, and allow one
/// trailing comma. As in [record types](parse_type), `..` is an ordinary list
/// item indicating that unlisted fields are allowed. It binds no name. The
/// parser preserves repeated fields and markers without validating them.
///
/// This entry point parses one pattern in isolation, using the same grammar as
/// declaration bindings and parenthesized function parameters. It does not
/// check bindings or match values. Malformed or extra input is retained with
/// diagnostics. Grouping, tuple, and record interiors use
/// [`MAX_EXPRESSION_NESTING`].
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_pattern, token::Token};
///
/// let cst = parse_pattern(lex("{ position: (x, _), label: name, .. }"));
/// assert!(cst.diagnostics().is_empty());
/// let id = cst.node(cst.root()).unwrap().children()[0];
/// let record = cst.node(id).unwrap();
/// assert_eq!(record.kind(), CstKind::RecordPattern);
/// let braces = cst.node(record.children()[0]).unwrap();
/// // The openness marker remains a token beside the field nodes.
/// assert!(braces.children().iter().any(|id| cst.token(*id) == Some(&Token::DotDot)));
/// ```
pub fn parse_pattern(lexed: crate::Lexed) -> Cst {
    parse_complete(lexed, patterns::parse_pattern, patterns::starts_pattern)
}

/// Parses a source file into a lossless CST.
///
/// A file contains zero or more items. Blocks use the same list grammar:
///
/// ```text
/// SourceFile    = [ StatementList ] EOF
/// StatementList = Item [ ";" ] { Item [ ";" ] }
/// Item          = TypeDefinition | Definition | LetBinding | Module
///               | Ruleset | Axiom | Expression
/// Module        = "mod" Identifier Block
/// Ruleset       = "ruleset" Identifier Block
/// Axiom         = "axiom"
/// Block         = "{" [ ";" | StatementList ] "}"
/// ```
///
/// Brackets mean optional syntax and braces mean repetition. Each item may end
/// with one semicolon; a semicolon alone is not an item. Newlines are trivia
/// and cannot end an item that can continue: `f\n(x)` is one call, while
/// `f; (x)` is two expressions. A `type` definition uses the same greedy body
/// rule as [`parse_type_definition`]; e.g. `type A = type B` is one item.
///
/// Module and ruleset bodies always use block syntax, not record syntax.
/// Both `{}` and `{;}` are valid empty bodies. Modules and rulesets can nest,
/// and their bodies accept every item. A ruleset name is one identifier, not a
/// qualified path. `axiom` can occur in any statement list, not just inside a
/// ruleset. It has no payload: `axiom x` is an axiom item followed by the
/// expression `x`. Neither construct is a value expression.
///
/// The root contains a [`CstKind::StatementList`] unless the file is empty or
/// trivia-only. Items and real terminators are direct children of the list;
/// trailing trivia normally remains at the root. Recovery retains skipped
/// input under [`CstKind::Error`] and can resume at later items. A module
/// or ruleset missing its name or body keeps its item node. Inspect
/// [`Cst::diagnostics`] for lexical, grouping, and grammar errors. The parser
/// does not decide which recognized items are semantically valid in a given scope.
/// Recovery leaves direct `;`, `axiom`, `def`, `let`, `mod`, and `ruleset` to the
/// enclosing statement list. Markers inside a nested group do not end an outer
/// item. A `type` keyword can start a new item or continue the current type.
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_source_file};
///
/// let cst = parse_source_file(lex(
///     "type Count = Int; mod Inner { def zero: Count = 0 }\n\
///      ruleset R { axiom; let y = 1; }\naxiom; let x = 0; x",
/// ));
/// assert!(cst.diagnostics().is_empty());
/// let root = cst.node(cst.root()).unwrap();
/// let list = cst.node(root.children()[0]).unwrap();
/// assert_eq!(list.kind(), CstKind::StatementList);
/// let kinds: Vec<_> = list.children().iter().filter_map(|id|
///     cst.node(*id).map(|item| item.kind())).collect();
/// assert_eq!(kinds, [
///     CstKind::TypeDefinition, CstKind::Module, CstKind::Ruleset, CstKind::Axiom,
///     CstKind::LetBinding, CstKind::Expression,
/// ]);
/// ```
pub fn parse_source_file(lexed: crate::Lexed) -> Cst {
    parse_root(lexed, |cursor, events, recovery| {
        statements::parse_statements(cursor, events, recovery)
            .expect("statement lists recover from invalid input");
    })
}

/// Parses one complete type into a lossless CST, recovering from malformed input.
///
/// Consumes lexical output and groups fixed delimiters before recognizing type
/// syntax. [`Cst`] describes source preservation and [`CstKind`] describes node
/// shapes. The supported forms are type references, unions, intersections,
/// tuple, function, and record types, string and numeric
/// singleton types, and type definitions. See [`parse_expression`] for function
/// expressions in value positions.
///
/// # References and type arguments
///
/// A reference is a `::`-separated path of identifiers. Each segment can supply
/// generic arguments, which are full types separated by commas inside `[` and `]`.
/// Argument lists must be nonempty: `Box[A,]` is valid, but `Box[]` is not.
///
/// The entire path may end in one tuple suffix, as in `module::Foo[A](B, type C)`.
/// The suffix belongs to the whole reference, not an individual segment; no
/// further `::` or type arguments may follow it. Trivia does not prevent
/// attachment: `Foo (Bar)` also has a suffix. Names, generic argument counts, and
/// the meaning and arity of tuple suffixes are not checked.
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_type};
///
/// let source = "module::Outer[A, B[C]]::Inner[D](E, type F)";
/// let cst = parse_type(lex(source));
/// assert!(cst.diagnostics().is_empty());
/// let ty = cst.node(cst.root()).unwrap().children()[0];
/// assert_eq!(cst.node(ty).unwrap().kind(), CstKind::Type);
/// assert_eq!(cst.source().slice(ty), Some(source));
/// ```
///
/// # Tuples, unions, and intersections
///
/// Tuples are parenthesized lists of full types: `()`,
/// `(Foo, type Bar[A], Baz | Qux)`. One-element tuples `(Foo)` and `(Foo,)` denote
/// the same type as `Foo`, but retain their [`CstKind::Tuple`] nodes.
/// Every comma-separated list allows one trailing comma after an element.
/// Comma-only lists such as `(,)` and `Box[,]`, repeated commas, and missing
/// infix operands are errors.
///
/// Union `|` and intersection `&` operators combine types. As in TypeScript,
/// `&` binds tighter: `A | B & C` means `A | (B & C)`. A singleton tuple changes
/// grouping: `(A | B) & C`. Each operator chain retains a flat operand list,
/// rather than a binary operator tree.
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_type};
///
/// let cst = parse_type(lex("A | B & C"));
/// assert!(cst.diagnostics().is_empty());
/// let ty = cst.node(cst.root()).unwrap().children()[0];
/// let union = cst.node(cst.node(ty).unwrap().children()[0]).unwrap();
/// assert_eq!(union.kind(), CstKind::Union);
/// // The intersection is one operand of the outer union.
/// assert!(union.children().iter().any(|id|
///     cst.node(*id).is_some_and(|node| node.kind() == CstKind::Intersection)));
/// ```
///
/// # Function types
///
/// Function types use a parameter tuple and a complete return type: `() -> R`,
/// `(A) -> B`, or `(A, B,) -> C`. For one parameter, an unsuffixed type path can
/// omit the parentheses: `A -> B` or `Core::Box[T] -> T`. Arrows associate to the
/// right, and returns include following unions and intersections: `A -> B -> C | D`
/// means `A -> (B -> (C | D))`. To put the entire function in a union, write
/// `(A -> B) | C`.
///
/// Use a tuple for other parameter forms, such as `(A | B) -> C`. Reference and
/// type-definition header suffixes remain ordinary tuples: `Foo(A) -> B` and
/// `type Foo(A) -> B` are invalid, but `(Foo(A)) -> B` is valid. Parameter
/// tuple elements are types, not parameter declarations. Use
/// [`parse_type_annotation`] for an optional prefix of type parameters.
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_type};
///
/// let cst = parse_type(lex("(A, B) -> C | D"));
/// assert!(cst.diagnostics().is_empty());
/// let ty = cst.node(cst.root()).unwrap().children()[0];
/// let function = cst.node(cst.node(ty).unwrap().children()[0]).unwrap();
/// assert_eq!(function.kind(), CstKind::FunctionType);
/// let result = function.children().iter().find_map(|id|
///     cst.node(*id).filter(|node| node.kind() == CstKind::Type)).unwrap();
/// assert!(result.children().iter().any(|id|
///     cst.node(*id).is_some_and(|node| node.kind() == CstKind::Union)));
/// assert!(parse_type(lex("Core::Box[T] -> T")).diagnostics().is_empty());
/// assert!(!parse_type(lex("Foo(A) -> B")).diagnostics().is_empty());
/// ```
///
/// # Records and singleton types
///
/// Records contain comma-separated `name: Type` properties and `..` markers.
/// Property names are identifiers; values use full types, including nested
/// records and definitions. `{}` is an empty closed record; `{ .. }` requests
/// openness. A trailing comma may follow any item, including `..`. The parser
/// does not check marker placement, marker multiplicity, or property uniqueness.
///
/// A string or numeric literal denotes exactly one value, a *singleton type*.
/// For example, `"open" | "closed"` describes either of two strings, while
/// `42 | -1.5 | -1/2` describes any of three numbers. Literals are accepted
/// wherever a type is expected, without path, generic-argument, or tuple suffixes.
/// See [`crate::lex`] for literal spellings. The parser preserves token variants
/// and spelling without decoding escapes, converting or normalizing values, or
/// checking singleton-type semantics. Malformed strings keep their literal-type
/// shape and lexical diagnostics. Even `1/0` is valid syntax; denominator checks
/// belong to later stages.
///
/// A numeric singleton is an integer, a decimal, or two integers separated by
/// `/`. A single optional `-` precedes the whole spelling. Trivia can separate
/// these tokens: `- 2` and `-1 / 2` are valid, but `1/-2` and `1/2.0` are not.
/// The original tokens remain direct children of [`CstKind::NumericLiteralType`].
/// In contrast, [`parse_expression`] reads `-1 / 2` as division with a negated
/// left operand.
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_type};
///
/// let record = parse_type(lex(r#"{ kind: "circle", scale: -1/2, tag: type Tag, .., }"#));
/// assert!(record.diagnostics().is_empty());
/// // Marker placement, multiplicity, and property uniqueness are semantic checks.
/// assert!(parse_type(lex("{ x: A, .., x: B, .. }")).diagnostics().is_empty());
///
/// let cst = parse_type(lex("-001 / 000"));
/// assert!(cst.diagnostics().is_empty()); // No numeric conversion or denominator check.
/// let ty = cst.node(cst.root()).unwrap().children()[0];
/// let literal = cst.node(ty).unwrap().children()[0];
/// assert_eq!(cst.node(literal).unwrap().kind(), CstKind::NumericLiteralType);
/// let parts: Vec<_> = cst.node(literal).unwrap().children().iter()
///     .filter_map(|id| cst.source().slice(*id))
///     .collect();
/// assert_eq!(parts, ["-", "001", " ", "/", " ", "000"]);
/// ```
///
/// # Type definitions
///
/// Definitions, including bodyless `type Name`, are accepted in every type
/// position, for example `Box[type Tag]`. [`parse_type_definition`] documents
/// their headers, shared parameter-list rules, and greedy explicit bodies.
/// Context restrictions, enum variant scoping, binding, and other semantic
/// validation belong to later compiler stages.
///
/// # Errors and recovery
///
/// Read lexical, grouping, and grammar errors through [`Cst::diagnostics`].
/// Recovery retains skipped input in [`CstKind::Error`] nodes and resumes at
/// local path/list/infix boundaries, preserving later arguments where possible.
/// Missing syntax adds no synthetic tokens or empty placeholder nodes.
/// A minus without a number or a slash without an integer denominator retains
/// an incomplete [`CstKind::NumericLiteralType`]. For example, `Box[1/, 2]`
/// retains two arguments and reports the missing denominator at the comma.
/// Additional significant input after the type is an error, not a second type.
///
/// Leading trivia attaches to the construct consuming it. An argument list
/// begins at its `[`, leaving preceding trivia with the segment. Trailing trivia
/// stays under the root or enclosing parsed group unless consumed during recovery.
/// Recursive recognition is bounded by [`MAX_TYPE_NESTING`]; rejected source
/// remains in the tree without further recursive recognition.
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_type};
///
/// let source = "Outer[A,, B]";
/// let cst = parse_type(lex(source));
/// assert_eq!(cst.diagnostics().len(), 1);
/// let ty = cst.node(cst.root()).unwrap().children()[0];
/// let reference = cst.node(cst.node(ty).unwrap().children()[0]).unwrap();
/// let segment = cst.node(reference.children()[0]).unwrap();
/// let arguments = segment.children().iter().find_map(|id|
///     cst.node(*id).filter(|node| node.kind() == CstKind::GenericArguments)).unwrap();
/// let arguments = cst.node(arguments.children()[0]).unwrap(); // Original bracket group.
/// let parsed: Vec<_> = arguments.children().iter().filter_map(|id|
///     cst.node(*id).filter(|node| node.kind() == CstKind::Type)
///         .map(|_| cst.source().slice(*id).unwrap().trim())).collect();
/// assert_eq!(parsed, ["A", "B"]); // Recovery still recognizes the later argument.
/// assert_eq!(cst.source().text(), source);
/// ```
pub fn parse_type(lexed: crate::Lexed) -> Cst {
    parse_complete(lexed, types::parse_type, types::starts_type)
}

/// Parses one complete type annotation with an optional generic parameter prefix.
///
/// Consumes lexical output, groups fixed delimiters, and returns a lossless CST.
/// A [`CstKind::TypeAnnotation`] wraps an optional parameter list and a full type;
/// it excludes a declaration's preceding `:`. The syntax is:
///
/// ```text
/// TypeAnnotation = [ TypeParameters ] Type
/// ```
///
/// Brackets above mean optional syntax, not literal bracket tokens. See
/// [`parse_type_definition`] for shared identifier-only parameter-list rules,
/// and [`parse_type`] for all supported type forms, precedence, and recovery.
/// Parameter binding, duplicate-name checks, and restrictions on polymorphic
/// annotations belong to later stages. The prefix adds no recursive nesting cost;
/// the type uses the shared [`MAX_TYPE_NESTING`] budget.
///
/// # Prefixes and boundaries
///
/// The parameter prefix belongs only to annotations, not the general type
/// grammar. Use this entry point rather than [`parse_type`] for `[T] (T) -> T`;
/// prefixes cannot appear wherever an ordinary nested type is expected.
///
/// Type definitions retain their greedy body rule inside annotations. When
/// used in a value declaration, group the definition itself to leave a later `=`
/// for the initializer, for example `[T] (type Alias)`. See
/// [`parse_definition`] and [`parse_let_binding`] for complete declarations.
/// This standalone entry point rejects extra significant input, including `=`
/// and any initializer; it does not parse a declaration header.
///
/// # Errors and recovery
///
/// All original tokens, groups, spans, and trivia remain available in the CST,
/// with lexical, grouping, and grammar errors in [`Cst::diagnostics`].
/// A missing type produces a diagnostic, not an empty placeholder node. The
/// grouper reports a missing `]`; the parameter parser stays inside the
/// resulting bracket group, including when the group is incomplete.
///
/// # Examples
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_type_annotation};
///
/// let cst = parse_type_annotation(lex("[A, B] (List[A], (A) -> B) -> List[B]"));
/// assert!(cst.diagnostics().is_empty());
/// let annotation = cst.node(cst.root()).unwrap().children()[0];
/// assert_eq!(cst.node(annotation).unwrap().kind(), CstKind::TypeAnnotation);
/// assert!(parse_type_annotation(lex("Int")).diagnostics().is_empty());
/// assert!(parse_type_annotation(lex("[] () -> -1/2")).diagnostics().is_empty());
/// assert!(parse_type_annotation(lex("[T,] (T) -> T")).diagnostics().is_empty());
///
/// let incomplete = parse_type_annotation(lex("[T]"));
/// assert_eq!(incomplete.diagnostics().len(), 1);
/// let annotation = incomplete.node(incomplete.root()).unwrap().children()[0];
/// assert!(!incomplete.node(annotation).unwrap().children().iter().any(|id|
///     incomplete.node(*id).is_some_and(|node| node.kind() == CstKind::Type)));
/// ```
pub fn parse_type_annotation(lexed: crate::Lexed) -> Cst {
    parse_complete(lexed, types::parse_annotation, types::starts_annotation)
}

/// Parses one type definition, optionally inside singleton tuple wrappers.
///
/// Consumes lexical output, groups fixed delimiters, and returns a lossless CST.
/// A definition has an identifier name, optional generic parameters, an optional
/// header tuple, and an optional body:
///
/// ```text
/// TypeDefinition = "type" Identifier [ TypeParameters ] [ Tuple ] [ "=" Type ]
/// ```
///
/// Brackets above mean optional syntax. See [`CstKind::TypeDefinition`] for the
/// child shape, and [`parse_type`] for the tuple and body grammar. Header tuples,
/// bodies, and singleton wrappers share the [`MAX_TYPE_NESTING`] budget.
///
/// # Type parameters
///
/// These identifier-only lists are shared with [`parse_type_annotation`]:
///
/// ```text
/// TypeParameters = "[" [ Identifier { "," Identifier } [ "," ] ] "]"
/// ```
///
/// Braces above mean repetition. Lists may be absent, explicitly empty (`[]`),
/// or contain comma-separated names with one optional trailing comma after a name.
/// An explicitly empty list remains distinct from absence in the CST. Parameters
/// declare names, not types: `T` is valid, but `module::T`, `Box[T]`, and constraints
/// such as `T: A` are not. Comma-only and repeated-comma lists are errors.
///
/// Parameter binding, their intended generic ("forall") interpretation,
/// duplicate-name checks, and resolution of references belong to later semantic
/// analysis. Parameter lists do not consume the recursive type-nesting budget.
///
/// # Header tuples and bodies
///
/// The optional header tuple follows the parameters and precedes `=`. Its
/// elements are full types, not identifier-only declarations:
/// `type Foo[A, B](Bar, type Baz)`. It may be empty and is independent of the
/// optional body, as in `type Baz(Qux) = Corge`. The parser does not assign meaning
/// or check arity for this suffix.
///
/// The body is optional in every type position, even for a standalone definition.
/// If `=` occurs, a body is required. Definitions can occur throughout the type
/// grammar, permitting enum-like syntax such as `type boolean = type true | type false`.
/// Context restrictions and enum variant scoping are not enforced here.
///
/// An explicit body consumes a complete following type, including unions and
/// intersections. In [`parse_type`], `A | type B = C | D` means
/// `A | (type B = (C | D))`, and `A & type B = C | D` means
/// `A & (type B = (C | D))`.
///
/// Parenthesize the definition itself to end its body: `A | (type B = C) | D`.
/// Parentheses around only the body do not end the surrounding definition.
/// An enclosing list separator also ends a body: `(type B = C | D, E)` contains
/// two elements, a definition with body `C | D`, followed by `E`.
///
/// # Standalone input and recovery
///
/// This entry point accepts one definition, optionally inside nested singleton
/// tuple wrappers with an optional trailing comma: `(type Foo,)`.
/// Wrappers retain the same [`CstKind::Tuple`] shape as other tuples.
/// Use [`parse_type`] for a union or intersection of definitions or a multi-element
/// tuple. Additional significant input, including a second definition, is an error.
///
/// [`Cst::diagnostics`] includes lexical, grouping, and grammar errors.
/// Malformed input stays in the tree, with skipped source under [`CstKind::Error`].
/// Missing syntax adds no synthetic tokens or empty placeholder nodes.
/// Malformed parameters recover inside their bracket group, leaving any tuple
/// suffix or `=` outside that group for the definition.
///
/// # Examples
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_type_definition};
///
/// let cst = parse_type_definition(lex("type Pair[A, B] = Tuple[A, B]"));
/// assert!(cst.diagnostics().is_empty());
/// let definition = cst.node(cst.root()).unwrap().children()[0];
/// assert_eq!(cst.node(definition).unwrap().kind(), CstKind::TypeDefinition);
/// assert_eq!(cst.source().slice(definition), Some("type Pair[A, B] = Tuple[A, B]"));
/// assert!(parse_type_definition(lex("type Unit[] = Core::Unit")).diagnostics().is_empty());
/// assert!(parse_type_definition(lex("(type Box[T,] = T,)")).diagnostics().is_empty());
/// assert!(parse_type_definition(lex("type Foo[A, B,](Bar, type Baz,)")).diagnostics().is_empty());
/// assert!(parse_type_definition(lex("type boolean = type true | type false")).diagnostics().is_empty());
/// assert!(!parse_type_definition(lex("type Box[T,,] = T")).diagnostics().is_empty());
/// ```
///
/// Inspect a definition operand's body to see its association with a union:
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_type};
///
/// let cst = parse_type(lex("A | type B = C | D"));
/// assert!(cst.diagnostics().is_empty());
/// let ty = cst.node(cst.root()).unwrap().children()[0];
/// let union = cst.node(cst.node(ty).unwrap().children()[0]).unwrap();
/// let definition = union.children().iter().find_map(|id|
///     cst.node(*id).filter(|node| node.kind() == CstKind::TypeDefinition)).unwrap();
/// let body = definition.children().iter().find(|id|
///     cst.node(**id).is_some_and(|node| node.kind() == CstKind::Type)).unwrap();
/// assert_eq!(cst.source().slice(*body), Some(" C | D")); // Both operands belong to B.
/// ```
pub fn parse_type_definition(lexed: crate::Lexed) -> Cst {
    parse_complete(lexed, types::parse_definition, types::starts_definition)
}

/// Parses one complete expression into a lossless CST, allowing one trailing `;`.
///
/// Consumes lexical output and groups fixed delimiters before recognizing:
///
/// ```text
/// Standalone     = Expression [ ";" ]
/// Expression     = Or
/// Or             = And { "||" And }
/// And            = Equality { "&&" Equality }
/// Equality       = Comparison { ("==" | "!=") Comparison }
/// Comparison     = Addition { ("<" | "<=" | ">" | ">=") Addition }
/// Addition       = Multiplication { ("+" | "-") Multiplication }
/// Multiplication = Negation { ("*" | "/" | "%") Negation }
/// Negation       = "-" Negation | Power
/// Power          = Postfix [ "^" Negation ]
/// Postfix        = Primary { Projection | Call }
/// Primary        = StringLiteral | NumericLiteral | NamePath
///                | Grouping | Tuple | Record | Block | FunctionExpression
/// FunctionExpression = ( Identifier | FunctionParameters ) "->" Expression
/// FunctionParameters = "(" [ FunctionParameter { "," FunctionParameter } [ "," ] ] ")"
/// FunctionParameter  = Pattern [ ":" TypeAnnotation ]
/// NamePath       = NameSegment { "::" NameSegment }
/// NameSegment    = Identifier [ TypeArguments ]
/// TypeArguments  = "[" Type { "," Type } [ "," ] "]"
/// Projection     = "." Identifier [ TypeArguments ]
/// Call           = "(" [ ExpressionList ] ")"
/// Grouping       = "(" Expression ")"
/// Tuple          = "(" ")" | "(" Expression "," [ ExpressionList ] ")"
/// Record         = "{" [ RecordField { "," RecordField } [ "," ] ] "}"
/// RecordField    = Identifier ":" Expression
/// Block          = "{" [ ";" | StatementList ] "}"
/// ExpressionList = Expression { "," Expression } [ "," ]
/// ```
///
/// Brackets above mean optional syntax, braces mean repetition, and quoted
/// punctuation is literal. `StatementList` uses the grammar documented by
/// [`parse_source_file`], and `Type` uses the grammar documented by
/// [`parse_type`]. `Pattern` uses [`parse_pattern`]. The brace selection rule
/// below determines whether to apply `Record` or `Block`.
///
/// # Operators
///
/// Precedence, from strongest to weakest:
///
/// 1. Projection and call
/// 2. Exponentiation `^`
/// 3. Unary negation `-`
/// 4. Multiplication `*`, division `/`, and remainder `%`
/// 5. Addition `+` and subtraction `-`
/// 6. Comparison `<`, `<=`, `>`, `>=`
/// 7. Equality `==`, `!=`
/// 8. Boolean AND `&&`
/// 9. Boolean OR `||`
///
/// `a^b^c` groups as `a^(b^c)`. All other binary operators associate left:
/// `a-b-c` groups as `(a-b)-c`. Power binds more tightly than unary minus
/// (`-2^2` groups as `-(2^2)`), but accepts a negated exponent (`2^-3`).
/// Postfix operations bind more tightly than either: `-x.y` negates `x.y`;
/// use `(-x).y` to project from the negation.
///
/// `1/2` and `1 / 2` both parse as division. Trivia can separate an operator
/// from its operands; the [lexical rules](crate::lex) still apply to comment
/// openers and multi-character operators.
///
/// # Primary forms
///
/// A name can be a bare identifier such as `local` or a static path such as
/// `math::ops::add`. Every segment, including a lone name, can supply type
/// arguments: `math[A]::add[B, C]` and `add[B]` are both valid. Lists must be
/// nonempty and may end in one trailing comma. The parser does not resolve
/// names or check whether a segment accepts type arguments.
///
/// Grouping `(x)` retains a [`CstKind::ParenthesizedExpression`]; `(x,)` is a
/// one-element [`CstKind::TupleExpression`], and `()` is an empty tuple.
/// Tuple elements use the full expression rule. One trailing
/// comma after an element is allowed; comma-only and repeated-comma lists are errors.
///
/// # Function expressions
///
/// At the start of a primary, a bare identifier or parenthesis group followed
/// by `->` introduces a function. Without the arrow, a name or parentheses
/// retain their usual meaning. A bare parameter is an unannotated name or `_`.
/// Inside a parameter list, each parameter is a [pattern](parse_pattern) with
/// an optional [type annotation](parse_type_annotation) on the whole pattern.
/// `() -> 0` has no parameters, and `(f: T -> U, x: T,) -> f(x)` has two.
/// `((x, y),) -> x + y` has one parameter that destructures a tuple, unlike
/// `(x, y) -> x + y`, which has two name parameters.
/// `({ x: value, .. }) -> value` has one record parameter that allows extra fields.
///
/// The body is a full expression up to the enclosing boundary. For example,
/// `x -> y -> x + y` has a function as its body, and `apply(x -> x + 1, 42)`
/// has two call arguments. Write `(x -> x)(42)` to call the function itself:
/// in `x -> x(42)` the call is part of the body. Parentheses already attached
/// as a call cannot introduce a function; in a statement list, `f; (x) -> x`
/// separates the two expressions. Braces in a function body use the normal
/// record and block rules.
///
/// Both `let` and `def` accept function expressions as initializers. The parser
/// does not bind parameters, resolve captures, or check whether parameter
/// annotations agree with the binding annotation.
///
/// # Records and blocks
///
/// In value positions, `{}` is an empty record and `{;}` is an empty block.
/// Ignoring whitespace and comments, an identifier followed by `:` at the
/// start of a brace group selects a record. All other nonempty brace groups
/// select blocks. The parser does not look inside nested groups or retry a
/// malformed record as a block: `{{x: 1}}` is a block containing a record,
/// but `{x: 1;}` is a malformed record. Type positions have their own
/// [record grammar](crate::parse_type).
///
/// Records use identifier names and full expression values: `{}`, `{x: 1}`, and
/// `{point: {x: 1, y: 2}, result: compute(x).value,}`. One trailing comma is
/// allowed. Duplicate fields remain in source order; their validity and meaning
/// belong to later stages.
/// Shorthand, quoted/computed names, spreading, and the record-type openness
/// marker `..` are not supported.
/// A [`CstKind::RecordExpression`] retains its original brace group, containing
/// [`CstKind::RecordField`] nodes with identifier tokens, colons, and value
/// expressions. Commas belong to the brace group, not to individual fields.
///
/// A block holds the same items as a [source file](parse_source_file), each
/// with one optional `;`. Without it, an expression or initializer continues as far as
/// its grammar permits: `{f (x)}` is one call, but `{f; (x)}` is two statements.
/// Newlines do not split calls or operator expressions. A semicolon
/// alone does not make a statement; the lone `;` in `{;}` is an empty-block marker.
///
/// Semicolons terminate statements and standalone value constructs, not
/// expressions inside an argument, tuple element, record field, or grouping.
/// `f(x;)` is invalid, while `f({x;})` is valid because the semicolon belongs
/// to the inner block.
///
/// # Postfix operations
///
/// Projections and calls apply left to right to any primary or previous
/// operation's result: `foo.bar(x)(i).next`. Spaces, comments, and newlines do not
/// prevent suffix attachment. A projection takes an identifier and may supply
/// type arguments using the same rules as a path segment. Both `obj.field[T]`
/// and `obj.field[T](x)` are valid; the brackets belong to `.field`, not the
/// call. `::` qualifies a name before any projection or call: `foo()::bar`
/// and `foo.bar::baz` are not valid.
///
/// Calls accept zero or more full expressions, including one trailing comma
/// after an argument. `foo(a, b)` has two arguments, while
/// `foo((a, b))` has one tuple argument. `foo()` has no arguments; `foo(())`
/// has one empty-tuple argument.
///
/// The parser does not check whether a value supports projection or calling,
/// whether a field accepts type arguments, or whether argument counts are valid.
/// Even `42()` is valid syntax.
///
/// # Tree structure and source preservation
///
/// [`CstKind::UnaryExpression`] and [`CstKind::BinaryExpression`] retain each
/// operator as a direct token child. Operands are form nodes rather than extra
/// `Expression` wrappers. Parenthesized operands retain their grouping nodes.
///
/// Inside a [`CstKind::Block`]'s original brace group, a
/// [`CstKind::StatementList`] owns the statements and their terminators.
/// The lone semicolon in `{;}` belongs directly to the group, without a list.
/// A standalone expression's terminator belongs to the root.
///
/// A bare identifier uses [`CstKind::IdentifierExpression`]. A name with `::`
/// or type arguments uses [`CstKind::NamePathExpression`], with flat
/// [`CstKind::NameSegment`] children and real `::` tokens between them. Each
/// [`CstKind::GenericArguments`] node wraps its original bracket group.
///
/// [`CstKind::PostfixExpression`] stores one primary followed by
/// [`CstKind::ProjectionSuffix`] or [`CstKind::CallSuffix`]
/// nodes in source order, with trivia. Each suffix operates on the accumulated
/// value to its left, rather than containing a receiver child. With no suffix,
/// the primary appears without a chain node, possibly as an operator operand.
/// A projection's explicit type arguments are a direct
/// [`CstKind::GenericArguments`] child of its `ProjectionSuffix`.
///
/// [`CstKind::Expression`] wraps one recognized form and consumed leading trivia.
/// Group-based forms retain their original delimiter group. Trivia preceding
/// the group stays outside the form with its enclosing node.
/// For calls, inspect the suffix's sole group child for arguments,
/// commas, trivia, and real delimiters. Delimiter accessors on the suffix itself
/// return `None`. Trailing trivia stays under the root unless recovery includes it
/// in skipped source. Token variants, IDs, spans, and spelling remain unchanged.
/// Value group interiors and function bodies share [`MAX_EXPRESSION_NESTING`]. Type argument lists
/// use [`MAX_TYPE_NESTING`] instead. Paths, postfix chains, and operator chains
/// do not themselves add recursive depth.
///
/// These nodes describe values, distinct from the type nodes produced by
/// [`parse_type`], including [`CstKind::StringLiteralType`] and
/// [`CstKind::NumericLiteralType`] for the same spellings in type positions.
///
/// # Limits
///
/// Strings, integers, and decimals use the spellings documented by [`crate::lex`].
/// Unary `+`, logical `!`, and bitwise operators are not supported.
/// Square brackets do not introduce collection literals or index
/// expressions.
///
/// Comparison and equality chains such as `a < b < c` and `a == b == c`
/// are accepted and nest left. Unlike `(a < b) < c`, the former comparison
/// chain contains no explicit grouping. Deciding whether such chains are valid
/// and diagnosing them are responsibilities of later stages. The parser does
/// not check operand types or zero divisors, decode literals, or evaluate
/// operators. Division and remainder semantics and short-circuit evaluation
/// are outside the syntax API.
///
/// [`parse_definition`] and [`parse_let_binding`] use the same expression grammar
/// for initializers. Use [`parse_source_file`] to parse a list of items.
/// The parser does not hoist declarations or evaluate statements, and does not
/// use semicolons to decide a block's value.
///
/// # Errors
///
/// Empty or trivia-only input produces an `expected expression` diagnostic with
/// a zero-width span at EOF and no expression node. The source and any existing
/// diagnostics remain available, including errors in trivia such as an
/// unterminated block comment.
///
/// If the expression cannot start, recovery reports `expected expression`,
/// retains skipped source under [`CstKind::Error`], and can resume at a later
/// start outside skipped groups or angle-delimited text. Grouping,
/// tuple, record, block, and call interiors recover within their own
/// delimiter scope, as do type argument lists. Missing path segments and
/// projection names produce an identifier expectation, preserving binary
/// operators, later suffixes, and enclosing list separators where possible.
/// Primary parentheses without an arrow retain tuple shape if empty or if
/// they contain a direct comma; other such parentheses retain grouping shape.
/// Call parentheses are not classified as grouping or tuple values.
/// Unsupported or depth-rejected groups stay intact under error nodes.
///
/// A real function arrow retains the function even when its body is missing.
/// Recovery can skip unexpected input under `Error` and resume at a body
/// expression. It leaves enclosing punctuation and later fields or statements
/// unconsumed. No body node is inserted if no expression can be recovered.
///
/// When an operator lacks an operand, the parser reports `expected expression`.
/// It keeps unexpected tokens under [`CstKind::Error`] inside the operator node
/// and can resume at the next operand. For example, `a < < b` retains the second
/// `<` as skipped input and `b` as the right operand. At a comma, closing
/// delimiter, or record-field boundary, recovery leaves the boundary unconsumed.
/// If there is no operand to recover, the operator node is incomplete. Neither
/// operands nor operator tokens are synthesized.
///
/// Extra significant input after the expression and its optional terminator
/// produces an end-of-input error, not a second root expression or declaration.
///
/// In a brace group already recognized as a record, recovery may omit a field's
/// name, colon, or value. A bare `:` there retains a nameless field. A `name:` at the same
/// brace scope starts a later field rather than supplying a missing value,
/// operand, path segment, or projection name. For example, `{bad: a:: good: 2}`
/// retains both fields. Nested groups use their own recovery rules.
///
/// Expression recovery in a statement list follows the item boundaries
/// documented by [`parse_source_file`].
///
/// [`Cst::diagnostics`] also retains lexical and grouping errors. Malformed
/// strings keep their literal-expression shape and lexical diagnostics without
/// repeating spelling checks or synthesizing missing quotes.
///
/// # Examples
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_expression};
///
/// for (source, expected) in [
///     ("name", CstKind::IdentifierExpression),
///     ("(name)", CstKind::ParenthesizedExpression),
///     ("(name,)", CstKind::TupleExpression),
///     ("()", CstKind::TupleExpression),
///     ("(1, name, (\"foo\",))", CstKind::TupleExpression),
///     ("{point: {x: 1, y: 2},}", CstKind::RecordExpression),
///     ("x -> x", CstKind::FunctionExpression),
///     ("(f: T -> U, x: T,) -> f(x)", CstKind::FunctionExpression),
/// ] {
///     let cst = parse_expression(lex(source));
///     assert!(cst.diagnostics().is_empty());
///     let expression = cst.node(cst.root()).unwrap().children()[0];
///     let form = cst.node(expression).unwrap().children()[0];
///     assert_eq!(cst.node(form).unwrap().kind(), expected);
/// }
/// ```
///
/// Inspect the statements and terminators of a block after a malformed annotation:
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_expression, token::Token};
///
/// let cst = parse_expression(lex("{ let x: Box[A,,] = 1; let y = 2; y }"));
/// assert!(!cst.diagnostics().is_empty());
/// let root = cst.node(cst.root()).unwrap();
/// let expression = cst.node(root.children()[0]).unwrap();
/// let block = cst.node(expression.children()[0]).unwrap();
/// assert_eq!(block.kind(), CstKind::Block);
/// let group = cst.node(block.children()[0]).unwrap();
/// let list = group.children().iter().filter_map(|id| cst.node(*id))
///     .find(|node| node.kind() == CstKind::StatementList).unwrap();
/// let statements: Vec<_> = list.children().iter()
///     .filter_map(|id| cst.node(*id))
///     .map(|node| node.kind())
///     .collect();
/// assert_eq!(statements, [CstKind::LetBinding, CstKind::LetBinding, CstKind::Expression]);
/// let semicolons = list.children().iter()
///     .filter(|id| cst.token(**id) == Some(&Token::Semicolon))
///     .count();
/// assert_eq!(semicolons, 2);
///
/// assert!(parse_expression(lex("f({value;})")).diagnostics().is_empty());
/// assert!(!parse_expression(lex("f(value;)")).diagnostics().is_empty());
/// ```
///
/// Inspect fields inside the original brace group. Duplicate names remain
/// distinct, and recovery can leave a field without a value:
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_expression};
/// use phay_syntax::token::{Delimiter, Token};
///
/// let cst = parse_expression(lex("{x: 1, x: f()(i), missing: next: 2}"));
/// assert_eq!(cst.diagnostics().len(), 1); // `missing` needs a value.
/// let expression = cst.node(cst.root()).unwrap().children()[0];
/// let record = cst.node(cst.node(expression).unwrap().children()[0]).unwrap();
/// assert_eq!(record.kind(), CstKind::RecordExpression);
/// assert_eq!(record.opening_delimiter(), None);
/// let group = cst.node(record.children()[0]).unwrap();
/// assert_eq!(group.kind(), CstKind::Group(Delimiter::Brace));
/// assert!(group.closing_delimiter().is_some());
/// let fields: Vec<_> = group.children().iter()
///     .filter_map(|id| cst.node(*id))
///     .filter(|node| node.kind() == CstKind::RecordField)
///     .map(|field| {
///         let name = field.children().iter().find_map(|id| match cst.token(*id) {
///             Some(Token::Identifier(name)) => Some(name.as_str()),
///             _ => None,
///         });
///         let value = field.children().iter().find_map(|id| {
///             cst.node(*id).filter(|node| node.kind() == CstKind::Expression)
///                 .map(|_| cst.source().slice(*id).unwrap().trim())
///         });
///         (name, value)
///     }).collect();
/// assert_eq!(fields, [
///     (Some("x"), Some("1")), (Some("x"), Some("f()(i)")),
///     (Some("missing"), None), (Some("next"), Some("2")),
/// ]);
/// ```
///
/// Inspect the flat operation order of a postfix chain on a qualified name:
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_expression};
///
/// let cst = parse_expression(lex("pkg[A]::foo[B].bar[C](i, j)()"));
/// assert!(cst.diagnostics().is_empty());
/// let expression = cst.node(cst.root()).unwrap().children()[0];
/// let chain = cst.node(cst.node(expression).unwrap().children()[0]).unwrap();
/// assert_eq!(chain.kind(), CstKind::PostfixExpression);
/// let forms: Vec<_> = chain.children().iter()
///     .filter_map(|id| cst.node(*id).map(|node| node.kind())).collect();
/// assert_eq!(forms, [
///     CstKind::NamePathExpression, CstKind::ProjectionSuffix,
///     CstKind::CallSuffix, CstKind::CallSuffix,
/// ]);
///
/// let projection = cst.node(chain.children()[1]).unwrap();
/// let type_args = *projection.children().last().unwrap();
/// assert_eq!(cst.node(type_args).unwrap().kind(), CstKind::GenericArguments);
/// assert_eq!(cst.source().slice(type_args), Some("[C]"));
///
/// // Arguments live inside each suffix's original parenthesis group.
/// let argument_counts: Vec<_> = chain.children().iter()
///     .filter_map(|id| cst.node(*id))
///     .filter(|node| node.kind() == CstKind::CallSuffix)
///     .map(|suffix| {
///         assert_eq!(suffix.opening_delimiter(), None);
///         let group = cst.node(suffix.children()[0]).unwrap();
///         assert!(group.closing_delimiter().is_some());
///         group.children().iter().filter(|id|
///             cst.node(**id).is_some_and(|node| node.kind() == CstKind::Expression)
///         ).count()
///     }).collect();
/// assert_eq!(argument_counts, [2, 0]); // `(i, j)`, then `()`.
/// ```
///
/// Inspect the operator tokens and their operands in `-2^-3`:
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_expression, token::Token};
///
/// let cst = parse_expression(lex("-2^-3"));
/// assert!(cst.diagnostics().is_empty());
/// let expression = cst.node(cst.root()).unwrap().children()[0];
/// let negation = cst.node(cst.node(expression).unwrap().children()[0]).unwrap();
/// assert_eq!(negation.kind(), CstKind::UnaryExpression);
/// assert_eq!(cst.token(negation.children()[0]), Some(&Token::Minus));
///
/// // Power is the operand of the outer minus.
/// let power = cst.node(negation.children()[1]).unwrap();
/// assert_eq!(power.kind(), CstKind::BinaryExpression);
/// let [base, operator, exponent] = power.children() else { panic!("expected a power") };
/// assert_eq!(cst.source().slice(*base), Some("2"));
/// assert_eq!(cst.token(*operator), Some(&Token::Caret));
/// assert_eq!(cst.node(*exponent).unwrap().kind(), CstKind::UnaryExpression);
/// assert_eq!(cst.source().slice(*exponent), Some("-3"));
/// ```
///
/// Trivia is retained even when no expression node can be produced:
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_expression, source::Span};
///
/// let source = " /*no expression*/ ";
/// let cst = parse_expression(lex(source));
/// assert_eq!(cst.diagnostics().len(), 1);
/// assert_eq!(cst.diagnostics()[0].to_string(), "expected expression");
/// assert_eq!(cst.diagnostics()[0].span, Span { start: source.len(), end: source.len() });
/// assert!(!cst.node(cst.root()).unwrap().children().iter().any(|id|
///     cst.node(*id).is_some_and(|node| node.kind() == CstKind::Expression)));
/// assert_eq!(cst.source().text(), source);
/// ```
///
/// A literal node can be present even when diagnostics report errors:
///
/// ```
/// use phay_syntax::{cst::CstKind, diagnostic::DiagnosticKind, lex, parse_expression};
///
/// let cst = parse_expression(lex("| 42"));
/// assert_eq!(cst.diagnostics().len(), 1); // A pipe cannot start an expression.
/// let children = cst.node(cst.root()).unwrap().children();
/// assert_eq!(cst.node(children[0]).unwrap().kind(), CstKind::Error);
/// assert_eq!(cst.source().slice(children[0]), Some("|"));
/// assert_eq!(cst.node(children[1]).unwrap().kind(), CstKind::Expression);
/// assert_eq!(cst.source().slice(children[1]), Some(" 42")); // Recovered literal.
///
/// let cst = parse_expression(lex(r#""bad\q""#));
/// assert_eq!(cst.diagnostics().len(), 1);
/// assert_eq!(cst.diagnostics()[0].kind,
///     DiagnosticKind::UnsupportedEscape { character: 'q' });
/// let expression = cst.node(cst.root()).unwrap().children()[0];
/// let literal = cst.node(expression).unwrap().children()[0];
/// assert_eq!(cst.node(literal).unwrap().kind(), CstKind::StringLiteralExpression);
/// assert_eq!(cst.source().slice(literal), Some(r#""bad\q""#));
/// ```
pub fn parse_expression(lexed: crate::Lexed) -> Cst {
    parse_value_complete(lexed, values::parse_expression, values::starts_expression)
}

/// Parses one `let` binding with an expression initializer into a lossless CST.
///
/// Consumes lexical output and groups fixed delimiters before recognizing:
///
/// ```text
/// LetBinding = "let" Pattern [ ":" TypeAnnotation ] "=" Expression
/// ```
///
/// Brackets above mean optional syntax. [`CstKind::LetBinding`] describes the
/// child shape; [`Cst`] describes source preservation. All original tokens,
/// groups, IDs, spans, and lexical/grouping diagnostics remain available.
/// [`parse_definition`] uses identical syntax except for `def` and its distinct
/// CST kind. Both accept [patterns](parse_pattern) such as `(x, _)` as the
/// binding. Neither accepts parentheses around a whole declaration.
/// Both standalone entry points also accept one trailing `;`, which stays in
/// the root outside the declaration node.
///
/// # Annotations and initializer boundaries
///
/// Annotations use [`parse_type_annotation`]'s full type grammar and optional
/// identifier-only parameter prefix. The declaration's `:` stays outside the
/// annotation. Headers add no recursive type depth; annotations use the shared
/// [`MAX_TYPE_NESTING`] budget.
///
/// The initializer's `=` can immediately follow a closing `]`, as in
/// `let value: Box[Int]= 42`.
///
/// The initializer uses the expression grammar described by [`parse_expression`],
/// including blocks but excluding the standalone terminator. For valid input,
/// it includes consumed leading trivia but leaves trailing trivia outside the
/// binding. Recovery may include trailing trivia in skipped source. Extra
/// significant input is an error, including apparent later declarations.
/// Newlines do not separate declarations. Binding patterns and initializer
/// groups use [`MAX_EXPRESSION_NESTING`], independently of the annotation's
/// type budget.
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_let_binding};
///
/// let cst = parse_let_binding(lex("let value: Int = 42 //tail\n"));
/// assert!(cst.diagnostics().is_empty());
/// let binding = cst.node(cst.root()).unwrap().children()[0];
/// assert_eq!(cst.node(binding).unwrap().kind(), CstKind::LetBinding);
/// let initializer = cst.node(binding).unwrap().children().iter().find(|id|
///     cst.node(**id).is_some_and(|node| node.kind() == CstKind::Expression)).unwrap();
/// assert_eq!(cst.source().slice(*initializer), Some(" 42"));
/// assert!(parse_let_binding(lex("let value: Box[Int] = -2^3")).diagnostics().is_empty());
/// assert!(parse_let_binding(lex("let value: Box[Int]= -2^3")).diagnostics().is_empty());
/// assert!(!parse_let_binding(lex("let x = 42\nlet y = 43")).diagnostics().is_empty());
/// ```
///
/// # Type-definition annotations
///
/// Type definitions keep [`parse_type_definition`]'s greedy body rule inside
/// annotations. In `let x: type Alias = value`, the annotation consumes
/// `type Alias = value`, leaving no declaration `=` or initializer.
/// Group the definition itself to make the boundary explicit:
/// `let x: (type Alias) = 42` or `let x: (type Alias = A) = 42`.
/// Grouping only the definition's body does not end the definition.
/// An ungrouped definition can also precede a separate initializer marker:
/// `let x: type Alias = A = 42`. The same rules apply to `def`.
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_let_binding};
///
/// let cst = parse_let_binding(lex("let x: type Alias = value"));
/// assert!(!cst.diagnostics().is_empty());
/// let binding = cst.node(cst.root()).unwrap().children()[0];
/// let children = cst.node(binding).unwrap().children();
/// let annotation = children.iter().find(|id|
///     cst.node(**id).is_some_and(|node| node.kind() == CstKind::TypeAnnotation)).unwrap();
/// assert_eq!(cst.source().slice(*annotation), Some(" type Alias = value"));
/// assert!(!children.iter().any(|id|
///     cst.node(*id).is_some_and(|node| node.kind() == CstKind::Expression)));
///
/// assert!(parse_let_binding(lex("let x: (type Alias) = 42")).diagnostics().is_empty());
/// assert!(parse_let_binding(lex("let x: (type Alias = A) = 42")).diagnostics().is_empty());
/// ```
///
/// # Errors and recovery
///
/// [`Cst::diagnostics`] includes lexical, grouping, and grammar errors.
/// Missing patterns, annotations after `:`, punctuation, and initializers produce
/// diagnostics, not synthetic tokens or empty placeholder nodes. Repeated
/// expectations at one failure position can be suppressed; recovered nodes can
/// omit required fields.
///
/// Pattern recovery preserves visible `:` and `=` markers. Before an annotation
/// starts, recovery preserves `=` for the initializer. Once a type starts,
/// ordinary type-local recovery applies and can absorb that marker; for example,
/// `let x: A | = value` can consume `= value` while recovering a missing operand.
/// Do not assume every malformed annotation leaves an initializer.
///
/// A missing `=` is diagnosed without discarding a possible initializer. A
/// supported initializer can still be recognized. Unsupported input is skipped
/// under [`CstKind::Error`], resuming at a later expression start if possible;
/// an empty or trivia-only remainder produces no expression node.
/// Recovery leaves a direct `;` for the enclosing root or statement list.
/// In a statement list it also respects the item boundaries documented by
/// [`parse_source_file`].
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_let_binding, token::Token};
///
/// let cst = parse_let_binding(lex("let x 42 //tail\n"));
/// assert_eq!(cst.diagnostics().len(), 1);
/// assert_eq!(cst.diagnostics()[0].to_string(), "expected `=`");
/// let binding = cst.node(cst.root()).unwrap().children()[0];
/// let children = cst.node(binding).unwrap().children();
/// assert!(!children.iter().any(|id| cst.token(*id) == Some(&Token::Equals)));
/// let initializer = children.iter().find(|id|
///     cst.node(**id).is_some_and(|node| node.kind() == CstKind::Expression)).unwrap();
/// assert_eq!(cst.source().slice(*initializer), Some(" 42"));
/// assert!(!parse_let_binding(lex("let x = /*missing*/")).diagnostics().is_empty());
/// ```
///
/// # Semantic limits
///
/// Binding, name resolution, lexical visibility, recursion, and polymorphism
/// restrictions belong to later stages. Polymorphic `let` annotations remain
/// accepted, and the initializer's type is not checked against its annotation:
///
/// ```
/// use phay_syntax::{lex, parse_let_binding};
///
/// assert!(parse_let_binding(lex("let f: [T] (T) -> T = 0")).diagnostics().is_empty());
/// assert!(parse_let_binding(lex(r#"let x: Int = "hello""#)).diagnostics().is_empty());
/// ```
pub fn parse_let_binding(lexed: crate::Lexed) -> Cst {
    parse_value_complete(
        lexed,
        |cursor, events, recovery| values::parse_declaration(cursor, events, recovery, &Token::Let),
        |cursor| cursor.at(&Token::Let),
    )
}

/// Parses one `def` declaration with an expression initializer into a lossless CST.
///
/// Syntax is `"def" Pattern [ ":" TypeAnnotation ] "=" Expression`.
/// Returns a [`CstKind::Definition`] rather than a [`CstKind::LetBinding`];
/// pattern and annotation grammar, recovery, losslessness, and initializer
/// behavior are otherwise identical to [`parse_let_binding`]. Initializers use
/// [`parse_expression`]'s supported grammar. Use [`parse_source_file`] to parse
/// a list of declarations and expressions.
///
/// Static resolution, binding, recursion, and mutual recursion are not checked.
/// For type definitions inside annotations, see [`parse_let_binding`]'s grouping
/// rules: `def x: (type Alias = A) = 42` leaves the final `=` for the initializer.
/// This entry point recognizes `def`, not `type`; use [`parse_type_definition`]
/// for type declarations.
///
/// # Examples
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_definition};
///
/// let cst = parse_definition(lex("def (left, right): (Int, Int) = (1, 2)"));
/// assert!(cst.diagnostics().is_empty());
/// let id = cst.node(cst.root()).unwrap().children()[0];
/// let definition = cst.node(id).unwrap();
/// assert_eq!(definition.kind(), CstKind::Definition);
/// assert!(definition.children().iter().any(|id|
///     cst.node(*id).is_some_and(|node| node.kind() == CstKind::TuplePattern)));
/// assert!(parse_definition(lex("def answer = 42")).diagnostics().is_empty());
/// assert!(!parse_definition(lex("def answer =")).diagnostics().is_empty());
/// ```
pub fn parse_definition(lexed: crate::Lexed) -> Cst {
    parse_value_complete(
        lexed,
        |cursor, events, recovery| values::parse_declaration(cursor, events, recovery, &Token::Def),
        |cursor| cursor.at(&Token::Def),
    )
}

/// Recognizes an optional real terminator after the standalone value construct.
/// Keeping it outside the inner rule leaves it in the root, not the expression
/// or declaration node, and keeps it out of nested expression slots.
fn parse_value_complete(
    lexed: crate::Lexed,
    parse: impl Fn(
        &mut Cursor<'_>,
        &mut Vec<grammar::Event>,
        &mut grammar::Recovery,
    ) -> Result<(), ParseError>,
    starts: impl Fn(&Cursor<'_>) -> bool,
) -> Cst {
    parse_complete(
        lexed,
        |cursor, events, recovery| {
            parse(cursor, events, recovery)?;
            cursor.eat(&Token::Semicolon);
            Ok(())
        },
        starts,
    )
}

/// Common single-construct pipeline. Initial failure resumes only at an item
/// selected by that grammar's start predicate. Extra input is retained, not
/// parsed as a second root construct; recognition completes before node allocation.
fn parse_complete(
    lexed: crate::Lexed,
    parse: impl Fn(
        &mut Cursor<'_>,
        &mut Vec<grammar::Event>,
        &mut grammar::Recovery,
    ) -> Result<(), ParseError>,
    starts: impl Fn(&Cursor<'_>) -> bool,
) -> Cst {
    parse_root(lexed, |cursor, events, recovery| {
        parse_scope(cursor, events, recovery, parse, starts);
    })
}

/// Groups the input, runs a grammar over the immutable root, then applies the
/// resulting events and diagnostics.
fn parse_root(
    lexed: crate::Lexed,
    parse: impl FnOnce(&mut Cursor<'_>, &mut Vec<grammar::Event>, &mut grammar::Recovery),
) -> Cst {
    let mut cst = crate::group(lexed);
    let mut events = Vec::new();
    let mut recovery = grammar::Recovery::default();
    {
        let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
        parse(&mut cursor, &mut events, &mut recovery);
    }
    build::apply(&mut cst, &events, recovery.diagnostics);
    cst
}

/// Recognizes one complete construct in a root or parsed group interior. Recovery
/// cannot consume the enclosing group's own closer, which is outside the cursor.
fn parse_scope(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<grammar::Event>,
    recovery: &mut grammar::Recovery,
    parse: impl Fn(
        &mut Cursor<'_>,
        &mut Vec<grammar::Event>,
        &mut grammar::Recovery,
    ) -> Result<(), ParseError>,
    starts: impl Fn(&Cursor<'_>) -> bool,
) {
    if let Err(error) = parse(cursor, events, recovery) {
        recovery.report(error);
        grammar::skip_to(cursor, events, starts, |_| false);
        if cursor.peek().is_some() {
            parse(cursor, events, recovery).unwrap();
        }
    }
    if cursor.peek().is_some() {
        recovery.report_once(cursor.error(Expected::EndOfInput));
        grammar::skip_unexpected(cursor, events, |_| false);
    }
}

/// A focused recognition failure from a rule or strict helper. Ranges are UTF-8
/// bytes and allocate no CST identity. Recovery converts this into a public
/// diagnostic; strict helpers themselves do not rewind or synchronize input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ParseError {
    /// The single token or item category needed at this point.
    expected: Expected,
    /// The next token's span, a nested group's opener, or an empty boundary span.
    span: Span,
}

impl From<ParseError> for Diagnostic {
    fn from(error: ParseError) -> Self {
        Self {
            kind: DiagnosticKind::ExpectedSyntax {
                expected: error.expected,
            },
            span: error.span,
        }
    }
}

/// Reads a root or group interior without flattening nested groups. Position is
/// a raw child index, not a count of significant items. Token helpers advance
/// after consuming an item; recovery can also consume trailing trivia at a scope
/// boundary. Position stays monotone; lookahead and failed expectations do not move it.
struct Cursor<'a> {
    /// The immutable delimiter tree that owns all child IDs and source spans.
    cst: &'a Cst,
    /// Root children, or group children excluding its real delimiter tokens.
    children: &'a [CstId],
    /// First unconsumed raw child; never beyond `children.len()`.
    position: usize,
    /// Source position immediately before a real group closer, at an incomplete
    /// group's recovery boundary, or at EOF for the root.
    boundary: usize,
}

impl<'a> Cursor<'a> {
    /// Creates a cursor for a root or fixed group from `cst`. Returns `None` for
    /// tokens, grammar nodes, and out-of-range IDs; valid foreign indices cannot
    /// be detected.
    fn new(cst: &'a Cst, parent: CstId) -> Option<Self> {
        let node = cst.node(parent)?;
        let span = cst.source().span(parent).unwrap();
        let (children, boundary) = match node.kind() {
            CstKind::Root => (node.children(), span.end),
            CstKind::Group(_) => {
                let closing = node.closing_delimiter();
                let end = node.children().len() - usize::from(closing.is_some());
                let boundary = closing
                    .map(|id| cst.source().span(id).unwrap().start)
                    .unwrap_or(span.end);
                (&node.children()[1..end], boundary)
            }
            _ => return None,
        };
        Some(Self {
            cst,
            children,
            position: 0,
            boundary,
        })
    }

    /// Runs a rule up to (but excluding) an optional direct-child boundary.
    /// Keeping the same start of `children` lets events use the original raw
    /// offsets. The rule sees a zero-width end before the marker.
    fn parse_to<T>(&mut self, end: Option<usize>, parse: impl FnOnce(&mut Self) -> T) -> T {
        let Some(end) = end else {
            return parse(self);
        };
        debug_assert!((self.position..self.children.len()).contains(&end));
        let mut prefix = Self {
            cst: self.cst,
            children: &self.children[..end],
            position: self.position,
            boundary: self.cst.source().span(self.children[end]).unwrap().start,
        };
        let result = parse(&mut prefix);
        self.position = prefix.position;
        result
    }

    /// Returns the next non-trivia child's raw index, without descending into
    /// groups or advancing the cursor. Only real trivia tokens are skipped.
    fn significant_index(&self) -> Option<usize> {
        self.children[self.position..]
            .iter()
            .position(|id| !matches!(self.cst.token(*id), Some(Token::Trivia(_))))
            .map(|offset| self.position + offset)
    }

    /// Returns the next significant token or group ID without consuming trivia.
    fn peek(&self) -> Option<CstId> {
        self.significant_index().map(|index| self.children[index])
    }

    /// Returns the next token, or `None` at a nested group or input boundary.
    /// Use `peek` to distinguish those cases.
    fn peek_token(&self) -> Option<&'a Token> {
        self.cst.token(self.peek()?)
    }

    /// Tests the next token without treating nested groups as their opener.
    fn at(&self, token: &Token) -> bool {
        self.peek_token() == Some(token)
    }

    /// Advances through preceding trivia and one significant child. At a boundary
    /// returns `None` without advancing past any trailing trivia.
    fn bump(&mut self) -> Option<CstId> {
        let index = self.significant_index()?;
        self.position = index + 1;
        Some(self.children[index])
    }

    /// Consumes a matching token and its preceding trivia, or leaves the cursor
    /// unchanged. This never enters a nested group.
    fn eat(&mut self, token: &Token) -> Option<CstId> {
        if self.at(token) { self.bump() } else { None }
    }

    /// Requires one fixed token. Failure points to the next significant token or
    /// group opener, or to the scope's insertion boundary, and consumes nothing.
    fn expect(&mut self, token: &'static Token) -> Result<CstId, ParseError> {
        self.eat(token)
            .ok_or_else(|| self.error(Expected::Token(token)))
    }

    /// Builds an error at the current significant item. Group errors highlight
    /// only the opener, not the whole group; boundary errors have an empty span.
    fn error(&self, expected: Expected) -> ParseError {
        let span = match self.peek() {
            Some(id) => {
                let focus = self
                    .cst
                    .node(id)
                    .and_then(|node| node.opening_delimiter())
                    .unwrap_or(id);
                self.cst.source().span(focus).unwrap()
            }
            None => Span {
                start: self.boundary,
                end: self.boundary,
            },
        };
        ParseError { expected, span }
    }

    /// Records a raw child position for subsequent `consumed_from` calls.
    fn position(&self) -> usize {
        self.position
    }

    /// Returns all raw children consumed since `start`, including trivia skipped
    /// by token consumption. `start` must be an earlier position from this cursor;
    /// a reversed or out-of-range start panics as an internal caller error.
    fn consumed_from(&self, start: usize) -> &'a [CstId] {
        &self.children[start..self.position]
    }

    /// Returns remaining raw children, including trailing trivia at a boundary.
    fn remaining(&self) -> &'a [CstId] {
        &self.children[self.position..]
    }
}

#[cfg(test)]
mod tests;
