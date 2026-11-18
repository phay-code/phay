//! Internal grammar parsing over a grouped CST.
//!
//! A cursor reads one root or group's direct children, treating nested groups as
//! single items. Lookahead ignores trivia; consumption records raw child positions
//! so callers can retain skipped trivia when constructing grammar nodes. Helpers
//! borrow the tree without allocating syntax IDs or changing existing diagnostics.
//!
//! Nonempty lists with grammar-controlled token delimiters use
//! `delimited_nonempty`; parameter lists have their own possibly empty rule.
//! Fixed delimiter groups instead get their own cursor;
//! their real opener and closer are outside that cursor's input range.
//!
//! Public entry points group lexical input before invoking `types`, type
//! `definitions`, `annotations`, `expressions`, or value `declarations`.
//! Type definitions and annotations share identifier-only lists in `parameters`.
//! Events and recovery support live in `grammar`;
//! `build` appends grammar nodes only after immutable recognition cursors drop.
//! `expressions` recognizes primary values and iterative postfix chains, entering
//! value groups under a separate budget without decoding values or resolving names.

use crate::cst::{Cst, CstKind};
use crate::diagnostic::{Diagnostic, DiagnosticKind, ExpectedSyntax as Expected};
use crate::source::{CstId, Span};
use crate::token::Token;

mod annotations;
mod blocks;
mod build;
mod declarations;
mod definitions;
mod expressions;
mod functions;
mod grammar;
mod parameters;
mod record_expressions;
mod records;
mod types;

/// Maximum simultaneously active recursive type constructs accepted by the parsers.
///
/// Deeper input is preserved in an error node and skipped iteratively, rather
/// than descending further on the call stack. Generic argument lists,
/// tuple/collection/record interiors, definition bodies, and function return types
/// share this budget. Flat unions and intersections, paths, and parameter
/// declarations do not consume it.
pub const MAX_TYPE_NESTING: usize = 64;

/// Maximum simultaneously active recursive expression groups accepted by the parsers.
///
/// Grouping, tuple, collection, record, block, call-argument, and index interiors share
/// this budget, independently of [`MAX_TYPE_NESTING`]. Literals, identifiers, and
/// successive postfix operations and operator chains do not themselves consume it.
/// The parser retains a rejected group under an error node without entering its
/// interior. The budget is restored for following elements and suffixes. It
/// bounds group entry, not CST depth: operator nodes can nest more deeply.
pub const MAX_EXPRESSION_NESTING: usize = 64;

/// Parses one complete type into a lossless CST, recovering from malformed input.
///
/// Consumes lexical output and groups fixed delimiters before recognizing type
/// syntax. [`Cst`] describes source preservation and [`CstKind`] describes node
/// shapes. The supported forms are references, unions, intersections, tuples,
/// collections, functions, records, string and numeric singleton types, and type
/// definitions. Value declarations use separate entry points; function-expression
/// grammar is not implemented.
///
/// # References and type arguments
///
/// A reference is a `::`-separated path of identifiers. Each segment can supply
/// generic arguments, which are full types separated by commas inside `<` and `>`.
/// Argument lists must be nonempty: `Box<A,>` is valid, but `Box<>` is not.
///
/// The entire path may end in one tuple suffix, as in `module::Foo<A>(B, type C)`.
/// The suffix belongs to the whole reference, not an individual segment; no
/// further `::` or type arguments may follow it. Trivia does not prevent
/// attachment: `Foo (Bar)` also has a suffix. Names, generic argument counts, and
/// the meaning and arity of tuple suffixes are not checked.
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_type};
///
/// let source = "module::Outer<A, B<C>>::Inner<D>(E, type F)";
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
/// `(Foo, type Bar<A>, Baz | Qux)`. One-element tuples `(Foo)` and `(Foo,)` denote
/// the same type as `Foo`, but retain their [`CstKind::Tuple`] nodes.
/// Every comma-separated list allows one trailing comma after an element.
/// Comma-only lists such as `(,)` and `Box<,>`, repeated commas, and missing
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
/// # Collections
///
/// Collections are bracket-delimited lists of full types: `[]`, `[A]`, or
/// `[A | B, (C) -> D, [E, F], type Alias = G | H,]`. Empty collections and one
/// trailing comma are allowed. A singleton `[A]` retains its collection structure,
/// rather than grouping its element as `(A)` does. Element order and duplicates
/// are preserved without assigning list/set, uniqueness, or length semantics.
///
/// Elements use the same precedence, complete function returns, and greedy
/// definition bodies as other type positions. The collection's commas and closing
/// bracket bound its elements; punctuation inside nested groups stays local.
/// Annotation-only parameter prefixes are not element types. Collections are
/// neither reference suffixes (`A[]`) nor function parameter lists:
/// use `([A]) -> B`, not `[A] -> B`.
///
/// Inspect elements inside the original bracket group, not directly under
/// [`CstKind::Collection`]:
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_type, token::Delimiter};
///
/// let source = "[A | B, (C) -> D, [E, F], type Alias = G | H, A | B,]";
/// let cst = parse_type(lex(source));
/// assert!(cst.diagnostics().is_empty());
/// let ty = cst.node(cst.root()).unwrap().children()[0];
/// let collection = cst.node(cst.node(ty).unwrap().children()[0]).unwrap();
/// assert_eq!(collection.kind(), CstKind::Collection);
/// let group = cst.node(collection.children()[0]).unwrap();
/// assert_eq!(group.kind(), CstKind::Group(Delimiter::Bracket));
/// let elements: Vec<_> = group.children().iter().filter_map(|id|
///     cst.node(*id).filter(|node| node.kind() == CstKind::Type)
///         .map(|_| cst.source().slice(*id).unwrap().trim())).collect();
/// // Nested commas stay in their element, duplicates remain, and the trailing
/// // comma adds no element.
/// assert_eq!(elements, ["A | B", "(C) -> D", "[E, F]", "type Alias = G | H", "A | B"]);
/// assert!(parse_type(lex("([A]) -> B")).diagnostics().is_empty());
/// assert!(!parse_type(lex("[A] -> B")).diagnostics().is_empty());
/// ```
///
/// # Function types
///
/// Function types use a parameter tuple and a complete return type: `() -> R`,
/// `(A) -> B`, or `(A, B,) -> C`. Arrows associate to the right, and returns
/// include following unions/intersections: `(A) -> (B) -> C | D` means
/// `(A) -> ((B) -> (C | D))`. Group the entire function to put it in a larger
/// union: `((A) -> B) | C`.
///
/// Parameters must be parenthesized; `A -> B` is invalid. Reference and
/// definition-header suffixes remain ordinary tuples, so `Foo(A) -> B` and
/// `type Foo(A) -> B` are also invalid. Parameter elements use full types, not
/// named parameters. Use [`parse_type_annotation`] for an optional generic
/// parameter prefix; it is not part of the general type grammar.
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
/// assert!(!parse_type(lex("A -> B")).diagnostics().is_empty());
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
/// position, for example `Box<type Tag>`. [`parse_type_definition`] documents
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
/// an incomplete [`CstKind::NumericLiteralType`]. For example, `Box<1/, 2>`
/// retains two arguments and reports the missing denominator at the comma.
/// Additional significant input after the type is an error, not a second type.
///
/// Leading trivia attaches to the construct consuming it. An argument list
/// begins at its `<`, leaving preceding trivia with the segment. Trailing trivia
/// stays under the root or enclosing parsed group unless consumed during recovery.
/// Recursive recognition is bounded by [`MAX_TYPE_NESTING`]; rejected source
/// remains in the tree without further recursive recognition.
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_type};
///
/// let source = "Outer<A,, B>";
/// let cst = parse_type(lex(source));
/// assert_eq!(cst.diagnostics().len(), 1);
/// let ty = cst.node(cst.root()).unwrap().children()[0];
/// let reference = cst.node(cst.node(ty).unwrap().children()[0]).unwrap();
/// let segment = cst.node(reference.children()[0]).unwrap();
/// let arguments = segment.children().iter().find_map(|id|
///     cst.node(*id).filter(|node| node.kind() == CstKind::GenericArguments)).unwrap();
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
/// grammar. Use this entry point rather than [`parse_type`] for `<T> (T) -> T`;
/// prefixes cannot appear wherever an ordinary nested type is expected.
///
/// Type definitions retain their greedy body rule inside annotations. When
/// used in a value declaration, group the definition itself to leave a later `=`
/// for the initializer, for example `<T> (type Alias)`. See
/// [`parse_definition`] and [`parse_let_binding`] for complete declarations.
/// This standalone entry point rejects extra significant input, including `=`
/// and any initializer; it does not parse a declaration header.
///
/// # Errors and recovery
///
/// All original tokens, groups, spans, and trivia remain available in the CST,
/// with lexical, grouping, and grammar errors in [`Cst::diagnostics`].
/// A missing type produces a diagnostic, not an empty placeholder node. When a
/// parameter list lacks `>`, recovery preserves non-identifier type starts such
/// as tuples, collections, records, literals, and `type` for the following type.
/// Identifiers remain ambiguous with additional parameter names and are recovered
/// list-locally.
///
/// # Examples
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_type_annotation};
///
/// let cst = parse_type_annotation(lex("<A, B> (List<A>, (A) -> B) -> List<B>"));
/// assert!(cst.diagnostics().is_empty());
/// let annotation = cst.node(cst.root()).unwrap().children()[0];
/// assert_eq!(cst.node(annotation).unwrap().kind(), CstKind::TypeAnnotation);
/// assert!(parse_type_annotation(lex("Int")).diagnostics().is_empty());
/// assert!(parse_type_annotation(lex("<> () -> -1/2")).diagnostics().is_empty());
/// assert!(parse_type_annotation(lex("<T,> (T) -> T")).diagnostics().is_empty());
///
/// let incomplete = parse_type_annotation(lex("<T>"));
/// assert_eq!(incomplete.diagnostics().len(), 1);
/// let annotation = incomplete.node(incomplete.root()).unwrap().children()[0];
/// assert!(!incomplete.node(annotation).unwrap().children().iter().any(|id|
///     incomplete.node(*id).is_some_and(|node| node.kind() == CstKind::Type)));
/// ```
pub fn parse_type_annotation(lexed: crate::Lexed) -> Cst {
    parse_complete(
        lexed,
        annotations::parse_annotation,
        annotations::starts_annotation,
    )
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
/// TypeParameters = "<" [ Identifier { "," Identifier } [ "," ] ] ">"
/// ```
///
/// Braces above mean repetition. Lists may be absent, explicitly empty (`<>`),
/// or contain comma-separated names with one optional trailing comma after a name.
/// An explicitly empty list remains distinct from absence in the CST. Parameters
/// declare names, not types: `T` is valid, but `module::T`, `Box<T>`, and constraints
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
/// `type Foo<A, B>(Bar, type Baz)`. It may be empty and is independent of the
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
/// Header recovery preserves a tuple suffix or `=` so a missing `>` does not
/// discard the suffix or body.
///
/// # Examples
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_type_definition};
///
/// let cst = parse_type_definition(lex("type Pair<A, B> = Tuple<A, B>"));
/// assert!(cst.diagnostics().is_empty());
/// let definition = cst.node(cst.root()).unwrap().children()[0];
/// assert_eq!(cst.node(definition).unwrap().kind(), CstKind::TypeDefinition);
/// assert_eq!(cst.source().slice(definition), Some("type Pair<A, B> = Tuple<A, B>"));
/// assert!(parse_type_definition(lex("type Unit<> = Core::Unit")).diagnostics().is_empty());
/// assert!(parse_type_definition(lex("(type Box<T,> = T,)")).diagnostics().is_empty());
/// assert!(parse_type_definition(lex("type Foo<A, B,>(Bar, type Baz,)")).diagnostics().is_empty());
/// assert!(parse_type_definition(lex("type boolean = type true | type false")).diagnostics().is_empty());
/// assert!(!parse_type_definition(lex("type Box<T,,> = T")).diagnostics().is_empty());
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
    parse_complete(
        lexed,
        definitions::parse_definition,
        definitions::starts_definition,
    )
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
/// Postfix        = Primary { Projection | Call | Index }
/// Primary        = StringLiteral | NumericLiteral | Identifier
///                | Grouping | Tuple | Collection | Record | Block
/// Projection     = "." Identifier
/// Call           = "(" [ ExpressionList ] ")"
/// Index          = "[" [ ExpressionList ] "]"
/// Grouping       = "(" Expression ")"
/// Tuple          = "(" ")" | "(" Expression "," [ ExpressionList ] ")"
/// Collection     = "[" [ ExpressionList ] "]"
/// Record         = "{" [ RecordField { "," RecordField } [ "," ] ] "}"
/// RecordField    = Identifier ":" Expression
/// Block          = "{" ( ";" | Statement { Statement } ) "}"
/// Statement      = ( Definition | LetBinding | Expression ) [ ";" ]
/// ExpressionList = Expression { "," Expression } [ "," ]
/// ```
///
/// Brackets above mean optional syntax, braces mean repetition, and quoted
/// punctuation is literal. `Definition` and `LetBinding` use the declaration
/// rules described by [`parse_definition`] and [`parse_let_binding`], without
/// their standalone terminators. The brace selection rule below determines
/// whether to apply `Record` or `Block`.
///
/// # Operators
///
/// Precedence, from strongest to weakest:
///
/// 1. Projection, call, and index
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
/// Identifiers are bare names, without name resolution.
/// Grouping `(x)` retains a [`CstKind::ParenthesizedExpression`]; `(x,)` is a
/// one-element [`CstKind::TupleExpression`], and `()` is an empty tuple.
/// Collections may be empty or singleton, and retain order and duplicates without
/// list/set interpretation. Elements use the full expression rule. One trailing
/// comma after an element is allowed; comma-only and repeated-comma lists are errors.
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
/// `{point: {x: 1, y: 2}, result: compute(x)[i].value,}`. One trailing comma is
/// allowed. Duplicate fields remain in source order; their validity and meaning
/// belong to later stages.
/// Shorthand, quoted/computed names, spreading, and the record-type openness
/// marker `..` are not supported.
/// A [`CstKind::RecordExpression`] retains its original brace group, containing
/// [`CstKind::RecordField`] nodes with identifier tokens, colons, and value
/// expressions. Commas belong to the brace group, not to individual fields.
///
/// A block holds `def`, `let`, and expression statements. Each statement may end
/// with one `;`. Without it, the expression or initializer continues as far as
/// its grammar permits: `{f (x)}` is one call, but `{f; (x)}` is two statements.
/// Newlines do not split calls, indices, or operator expressions. A semicolon
/// alone does not make a statement; the lone `;` in `{;}` is an empty-block marker.
///
/// Semicolons terminate statements and standalone value constructs, not
/// expressions inside an argument, index, element, record field, or grouping.
/// `f(x;)` is invalid, while `f({x;})` is valid because the semicolon belongs
/// to the inner block.
///
/// # Postfix operations
///
/// Projections, calls, and indices apply left to right to any primary or previous
/// operation's result: `foo.bar(x)[i].next`. Spaces, comments, and newlines do not
/// prevent suffix attachment. Projection names must be identifiers, not numbers
/// or keywords. Calls and indices accept zero or more full expressions, including
/// one trailing comma after an argument. `foo[]` is retained without an arity check.
/// `foo[a, b]`, `foo[(a, b)]`, and `foo[[a, b]]` are distinct: two indices, one
/// tuple-valued index, and one collection-valued index. Likewise `foo(a, b)` has
/// two arguments, while `foo((a, b))` has one tuple argument. `foo[a][b]` performs
/// two successive index operations. `foo()` has no arguments; `foo(())` has one
/// empty-tuple argument.
///
/// The parser does not check whether a value supports projection, calling, or
/// indexing, or whether argument/index counts are valid. Even `42()` is valid syntax.
///
/// # Tree structure and source preservation
///
/// [`CstKind::UnaryExpression`] and [`CstKind::BinaryExpression`] retain each
/// operator as a direct token child. Operands are form nodes rather than extra
/// `Expression` wrappers. Parenthesized operands retain their grouping nodes.
///
/// Inside a [`CstKind::BlockExpression`]'s original brace group, statements are
/// direct [`CstKind::Definition`], [`CstKind::LetBinding`], or
/// [`CstKind::Expression`] children. Semicolons are separate token children of
/// that group (or of the root for a standalone construct).
///
/// [`CstKind::PostfixExpression`] stores one primary followed by
/// [`CstKind::ProjectionSuffix`], [`CstKind::CallSuffix`], or [`CstKind::IndexSuffix`]
/// nodes in source order, with trivia. Each suffix operates on the accumulated
/// value to its left, rather than containing a receiver child. With no suffix,
/// the primary appears without a chain node, possibly as an operator operand.
///
/// [`CstKind::Expression`] wraps one recognized form and consumed leading trivia.
/// Group-based forms retain their original delimiter group. Trivia preceding
/// the group stays outside the form with its enclosing node.
/// For calls and indices, inspect the suffix's sole group child for arguments,
/// commas, trivia, and real delimiters. Delimiter accessors on the suffix itself
/// return `None`. Trailing trivia stays under the root unless recovery includes it
/// in skipped source. Token variants, IDs, spans, and spelling remain unchanged.
/// Group interiors share [`MAX_EXPRESSION_NESTING`], independently of
/// [`MAX_TYPE_NESTING`]. Postfix and operator chains do not add recursive depth.
///
/// These nodes describe values, distinct from the type nodes produced by
/// [`parse_type`], including [`CstKind::StringLiteralType`] and
/// [`CstKind::NumericLiteralType`] for the same spellings in type positions.
///
/// # Limits
///
/// Strings, integers, and decimals use the spellings documented by [`crate::lex`].
/// Unary `+`, logical `!`, bitwise operators, names qualified with `::`, and
/// function expressions are not supported.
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
/// for initializers. These entry points parse individual constructs, not programs.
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
/// tuple, collection, record, block, call, and index interiors recover within their own
/// delimiter scope. Missing projection names produce an identifier expectation,
/// preserving binary operators, later suffixes, and enclosing list separators
/// where possible.
/// Primary parentheses with empty significant interiors or real direct commas
/// retain tuple shape even during recovery; other primary parentheses retain
/// grouping shape. Call parentheses are not classified as grouping or tuple values.
/// Unsupported or depth-rejected groups stay intact under error nodes.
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
/// operand, or projection name. For example, `{bad: a + good: 2}` retains both
/// fields. Nested groups use their own recovery rules.
///
/// In a block, recovery cannot consume the next `;`, `def`, or `let` at the
/// block's own brace level, even with unmatched `<` tokens in an annotation.
/// A statement may be incomplete, but later statements remain available.
/// Markers inside a nested group do not end the outer statement.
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
///     ("[1, name, (\"foo\",)]", CstKind::CollectionExpression),
///     ("{point: {x: 1, y: 2},}", CstKind::RecordExpression),
/// ] {
///     let cst = parse_expression(lex(source));
///     assert!(cst.diagnostics().is_empty());
///     let expression = cst.node(cst.root()).unwrap().children()[0];
///     let form = cst.node(expression).unwrap().children()[0];
///     assert_eq!(cst.node(form).unwrap().kind(), expected);
/// }
/// ```
///
/// Inspect the statements and terminators of a block after a missing `>`:
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_expression, token::Token};
///
/// let cst = parse_expression(lex("{ let x: Box<A; let y = 2; y }"));
/// assert!(!cst.diagnostics().is_empty());
/// let root = cst.node(cst.root()).unwrap();
/// let expression = cst.node(root.children()[0]).unwrap();
/// let block = cst.node(expression.children()[0]).unwrap();
/// assert_eq!(block.kind(), CstKind::BlockExpression);
/// let group = cst.node(block.children()[0]).unwrap();
/// let statements: Vec<_> = group.children().iter()
///     .filter_map(|id| cst.node(*id))
///     .map(|node| node.kind())
///     .collect();
/// assert_eq!(statements, [CstKind::LetBinding, CstKind::LetBinding, CstKind::Expression]);
/// let semicolons = group.children().iter()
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
/// let cst = parse_expression(lex("{x: 1, x: f()[i], missing: next: 2}"));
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
///     (Some("x"), Some("1")), (Some("x"), Some("f()[i]")),
///     (Some("missing"), None), (Some("next"), Some("2")),
/// ]);
/// ```
///
/// Inspect the flat operation order of a postfix chain:
///
/// ```
/// use phay_syntax::{cst::CstKind, lex, parse_expression};
///
/// let cst = parse_expression(lex("foo.bar(x)[i, j][]"));
/// assert!(cst.diagnostics().is_empty());
/// let expression = cst.node(cst.root()).unwrap().children()[0];
/// let chain = cst.node(cst.node(expression).unwrap().children()[0]).unwrap();
/// assert_eq!(chain.kind(), CstKind::PostfixExpression);
/// let forms: Vec<_> = chain.children().iter()
///     .filter_map(|id| cst.node(*id).map(|node| node.kind())).collect();
/// assert_eq!(forms, [
///     CstKind::IdentifierExpression, CstKind::ProjectionSuffix,
///     CstKind::CallSuffix, CstKind::IndexSuffix, CstKind::IndexSuffix,
/// ]);
///
/// // Index expressions live inside each suffix's original bracket group.
/// let index_counts: Vec<_> = chain.children().iter()
///     .filter_map(|id| cst.node(*id))
///     .filter(|node| node.kind() == CstKind::IndexSuffix)
///     .map(|suffix| {
///         assert_eq!(suffix.opening_delimiter(), None);
///         let group = cst.node(suffix.children()[0]).unwrap();
///         assert!(group.closing_delimiter().is_some());
///         group.children().iter().filter(|id|
///             cst.node(**id).is_some_and(|node| node.kind() == CstKind::Expression)
///         ).count()
///     }).collect();
/// assert_eq!(index_counts, [2, 0]); // `[i, j]`, then `[]`.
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
    parse_value_complete(
        lexed,
        expressions::parse_expression,
        expressions::starts_expression,
    )
}

/// Parses one `let` binding with an expression initializer into a lossless CST.
///
/// Consumes lexical output and groups fixed delimiters before recognizing:
///
/// ```text
/// LetBinding = "let" Identifier [ ":" TypeAnnotation ] "=" Expression
/// ```
///
/// Brackets above mean optional syntax. [`CstKind::LetBinding`] describes the
/// child shape; [`Cst`] describes source preservation. All original tokens,
/// groups, IDs, spans, and lexical/grouping diagnostics remain available.
/// [`parse_definition`] uses identical syntax except for `def` and its distinct
/// CST kind. Neither entry point accepts parentheses around a whole declaration.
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
/// Separate a closing `>` from the initializer's `=` so the lexer does not
/// combine them into `>=`: write `let value: Box<Int> = 42`.
///
/// The initializer uses the expression grammar described by [`parse_expression`],
/// including blocks but excluding the standalone terminator. For valid input,
/// it includes consumed leading trivia but leaves trailing trivia outside the
/// binding. Recovery may include trailing trivia in skipped source. Extra
/// significant input is an error, including apparent later declarations.
/// Newlines do not separate declarations. Initializer groups use [`MAX_EXPRESSION_NESTING`],
/// independently of the annotation's type budget.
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
/// assert!(parse_let_binding(lex("let value: Box<Int> = -2^3")).diagnostics().is_empty());
/// assert!(!parse_let_binding(lex("let value: Box<Int>= -2^3")).diagnostics().is_empty());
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
/// Missing names, annotations after `:`, punctuation, and initializers produce
/// diagnostics, not synthetic tokens or empty placeholder nodes. Repeated
/// expectations at one failure position can be suppressed; recovered nodes can
/// omit required fields.
///
/// Name recovery preserves visible `:` and `=` markers. Before an annotation
/// starts, recovery preserves `=` for the initializer. Once a type starts,
/// ordinary type-local recovery applies and can absorb that marker; for example,
/// `let x: A | = value` can consume `= value` while recovering a missing operand.
/// Do not assume every malformed annotation leaves an initializer.
///
/// A missing `=` is diagnosed without discarding a possible initializer. A
/// supported initializer can still be recognized. Unsupported input is skipped
/// under [`CstKind::Error`], resuming at a later expression start if possible;
/// an empty or trivia-only remainder produces no expression node.
/// Recovery leaves a direct `;` for the enclosing root or block. Inside a block
/// it also leaves the next direct `def` or `let` for the statement loop.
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
/// assert!(parse_let_binding(lex("let f: <T> (T) -> T = 0")).diagnostics().is_empty());
/// assert!(parse_let_binding(lex(r#"let x: Int = "hello""#)).diagnostics().is_empty());
/// ```
pub fn parse_let_binding(lexed: crate::Lexed) -> Cst {
    parse_value_complete(
        lexed,
        |cursor, events, recovery| {
            declarations::parse_declaration(cursor, events, recovery, &Token::Let)
        },
        |cursor| cursor.at(&Token::Let),
    )
}

/// Parses one `def` declaration with an expression initializer into a lossless CST.
///
/// Syntax is `"def" Identifier [ ":" TypeAnnotation ] "=" Expression`.
/// Returns a [`CstKind::Definition`] rather than a [`CstKind::LetBinding`];
/// annotation grammar, recovery, losslessness, and initializer behavior are
/// otherwise identical to [`parse_let_binding`]. Initializers use
/// [`parse_expression`]'s supported grammar. These entry points do not parse
/// programs.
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
/// let cst = parse_definition(lex(r#"def greeting: String = "hello""#));
/// assert!(cst.diagnostics().is_empty());
/// let definition = cst.node(cst.root()).unwrap().children()[0];
/// assert_eq!(cst.node(definition).unwrap().kind(), CstKind::Definition);
/// assert!(parse_definition(lex("def answer = 42")).diagnostics().is_empty());
/// assert!(!parse_definition(lex("def answer =")).diagnostics().is_empty());
/// ```
pub fn parse_definition(lexed: crate::Lexed) -> Cst {
    parse_value_complete(
        lexed,
        |cursor, events, recovery| {
            declarations::parse_declaration(cursor, events, recovery, &Token::Def)
        },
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
    let mut cst = crate::group(lexed);
    let mut events = Vec::new();
    let mut recovery = grammar::Recovery::default();
    {
        let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
        parse_scope(&mut cursor, &mut events, &mut recovery, parse, starts);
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

/// A parsed token-delimited list. Punctuation IDs refer only to real tokens;
/// trivia and separators remain available through the cursor's consumed range.
#[derive(Debug, PartialEq, Eq)]
struct Delimited<T> {
    /// The consumed opening token.
    opening: CstId,
    /// One or more successfully parsed items, in source order.
    items: Vec<T>,
    /// The consumed closing token; successful lists never synthesize one.
    closing: CstId,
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

    /// Runs a rule with a temporary end before the next matching direct token.
    /// Nested groups remain atomic. Keeping the same start of `children` lets
    /// events use the original raw offsets, so only the consumed position needs
    /// to transfer back. The rule sees a zero-width end before the marker.
    fn parse_before<T>(
        &mut self,
        stop: impl Fn(&Token) -> bool,
        parse: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let Some(offset) = self
            .remaining()
            .iter()
            .position(|id| self.cst.token(*id).is_some_and(&stop))
        else {
            return parse(self);
        };
        let end = self.position + offset;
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

    /// Parses a nonempty list with token delimiters and a fixed separator.
    /// Intended for ungrouped delimiters such as angle brackets, not fixed groups.
    /// The callback must consume at least one significant child on success; a
    /// non-advancing success panics rather than permitting a stalled parser loop.
    ///
    /// Empty lists require an item. One trailing separator is allowed after an
    /// item, but repeated separators are errors. EOF or a scope boundary after
    /// an item or its separator requires the closer; another item without a
    /// separator requires the separator. Callback failures propagate unchanged.
    /// There is no rollback or recovery: already consumed input stays consumed.
    /// Helper errors leave the unexpected token unconsumed; callback errors and
    /// cursor state propagate exactly as returned by the callback.
    fn delimited_nonempty<T>(
        &mut self,
        opening: &'static Token,
        separator: &'static Token,
        closing: &'static Token,
        item_label: &'static str,
        mut parse_item: impl FnMut(&mut Self) -> Result<T, ParseError>,
    ) -> Result<Delimited<T>, ParseError> {
        let opening = self.expect(opening)?;
        let mut items = Vec::new();
        loop {
            if self.peek().is_none() || self.at(closing) {
                return Err(self.error(Expected::Item(item_label)));
            }
            let before = self.position;
            let item = parse_item(self)?;
            assert!(
                self.position > before,
                "list item parser must consume input on success"
            );
            items.push(item);

            if let Some(closing) = self.eat(closing) {
                return Ok(Delimited {
                    opening,
                    items,
                    closing,
                });
            }
            if self.peek().is_none() {
                return Err(self.error(Expected::Token(closing)));
            }
            self.expect(separator)?;
            if let Some(closing) = self.eat(closing) {
                return Ok(Delimited {
                    opening,
                    items,
                    closing,
                });
            }
            if self.peek().is_none() {
                return Err(self.error(Expected::Token(closing)));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Cursor, Delimited, Expected, ParseError};
    use crate::cst::CstKind;
    use crate::diagnostic::DiagnosticKind;
    use crate::source::{CstId, Source, Span};
    use crate::token::Token;
    use crate::{Cst, group, lex};
    use proptest::prelude::*;

    /// Checks the public parser against lexical output and independent structural
    /// invariants, without depending on event construction or recovery internals.
    fn assert_parse(source: &str) -> Cst {
        assert_parse_with(source, super::parse_type)
    }

    /// Shared end-to-end invariants for single-construct parser entry points.
    pub(super) fn assert_parse_with(source: &str, parse: fn(crate::Lexed) -> Cst) -> Cst {
        let lexed = lex(source);
        let tokens = lexed.tokens().to_vec();
        let spans: Vec<_> = (0..tokens.len())
            .map(|index| lexed.source().span(lexed.token_id(index).unwrap()).unwrap())
            .collect();
        let grouped = group(lex(source));
        let cst = parse(lexed);
        assert_eq!(cst.tokens(), tokens);
        assert_eq!(cst.source().text(), source);
        for (index, span) in spans.iter().enumerate() {
            assert_eq!(cst.source().span(cst.token_id(index).unwrap()), Some(*span));
        }
        // Previously allocated group/root IDs and spans remain source-local and
        // valid even though the root receives new edges to grammar nodes.
        for index in tokens.len()..grouped.source().span_count() {
            let id = grouped.source().id(index).unwrap();
            assert_eq!(cst.source().span(id), grouped.source().span(id));
            assert_eq!(
                cst.node(id).unwrap().kind(),
                grouped.node(id).unwrap().kind()
            );
        }
        let mut seen = vec![false; cst.source().span_count()];
        let mut stack = vec![cst.root()];
        let mut leaves = Vec::new();
        let mut roots = 0;
        while let Some(id) = stack.pop() {
            assert!(!seen[id.index()], "repeated source occurrence or cycle");
            seen[id.index()] = true;
            let span = cst.source().span(id).unwrap();
            assert!(source.get(span.range()).is_some());
            if let Some(node) = cst.node(id) {
                let mut end = span.start;
                for child in node.children() {
                    let span = cst.source().span(*child).unwrap();
                    assert_eq!(span.start, end, "child ranges must be contiguous");
                    end = span.end;
                }
                assert_eq!(end, span.end);
                if node.kind() == CstKind::Root {
                    roots += 1;
                    assert_eq!(id, cst.root());
                    assert_eq!(
                        span,
                        Span {
                            start: 0,
                            end: source.len()
                        }
                    );
                } else {
                    assert!(!node.children().is_empty());
                    assert!(span.start < span.end);
                }
                match node.kind() {
                    CstKind::Group(delimiter) => {
                        assert_eq!(
                            cst.token(node.opening_delimiter().unwrap()),
                            Some(delimiter.opening_token())
                        );
                        if let Some(closing) = node.closing_delimiter() {
                            assert_eq!(cst.token(closing), Some(delimiter.closing_token()));
                            assert_eq!(node.children().last(), Some(&closing));
                        }
                    }
                    CstKind::GenericArguments | CstKind::TypeParameters => {
                        assert_eq!(
                            cst.token(node.opening_delimiter().unwrap()),
                            Some(&Token::LessThan)
                        );
                        if let Some(closing) = node.closing_delimiter() {
                            assert_eq!(cst.token(closing), Some(&Token::GreaterThan));
                            assert_eq!(node.children().last(), Some(&closing));
                        }
                    }
                    _ => {
                        assert_eq!(node.opening_delimiter(), None);
                        assert_eq!(node.closing_delimiter(), None);
                    }
                }
                if node.kind() == CstKind::Type {
                    let constructs: Vec<_> = node
                        .children()
                        .iter()
                        .filter_map(|id| {
                            if let Some(node) = cst.node(*id) {
                                Some(node.kind())
                            } else {
                                assert!(matches!(cst.token(*id), Some(Token::Trivia(_))));
                                None
                            }
                        })
                        .collect();
                    assert_eq!(constructs.len(), 1);
                    assert!(matches!(
                        constructs[0],
                        CstKind::TypeRef
                            | CstKind::StringLiteralType
                            | CstKind::NumericLiteralType
                            | CstKind::Union
                            | CstKind::Intersection
                            | CstKind::TypeDefinition
                            | CstKind::Tuple
                            | CstKind::Collection
                            | CstKind::FunctionType
                            | CstKind::Record
                            | CstKind::Error
                    ));
                }
                if node.kind() == CstKind::TypeAnnotation {
                    let mut parameters = 0;
                    let mut types = 0;
                    for child in node.children() {
                        match cst.node(*child).map(|node| node.kind()) {
                            Some(CstKind::TypeParameters) => {
                                assert_eq!(types, 0);
                                parameters += 1;
                            }
                            Some(CstKind::Type) => types += 1,
                            Some(CstKind::Error) => {}
                            None => assert!(matches!(cst.token(*child), Some(Token::Trivia(_)))),
                            kind => panic!("unexpected annotation child: {kind:?}"),
                        }
                    }
                    assert!(parameters <= 1 && types <= 1);
                    assert!(parameters + types > 0);
                }
                if matches!(node.kind(), CstKind::Definition | CstKind::LetBinding) {
                    let mut annotation = false;
                    let mut expression = false;
                    let mut tokens = Vec::new();
                    for child in node.children() {
                        match cst.node(*child).map(|node| node.kind()) {
                            Some(CstKind::TypeAnnotation) => {
                                assert!(!annotation && !expression);
                                annotation = true;
                            }
                            Some(CstKind::Expression) => {
                                assert!(!expression);
                                expression = true;
                            }
                            Some(CstKind::Error) => assert!(!expression),
                            None => {
                                assert!(!expression);
                                if !matches!(cst.token(*child), Some(Token::Trivia(_))) {
                                    tokens.push(cst.token(*child).unwrap());
                                }
                            }
                            other => panic!("unexpected declaration child: {other:?}"),
                        }
                    }
                    assert_eq!(
                        tokens[0],
                        if node.kind() == CstKind::Definition {
                            &Token::Def
                        } else {
                            &Token::Let
                        }
                    );
                    let mut rest = tokens[1..].iter().copied().peekable();
                    if matches!(rest.peek(), Some(Token::Identifier(_))) {
                        rest.next();
                    }
                    if rest.peek() == Some(&&Token::Colon) {
                        rest.next();
                    }
                    if rest.peek() == Some(&&Token::Equals) {
                        rest.next();
                    }
                    assert!(rest.next().is_none());
                }
                if node.kind() == CstKind::RecordField {
                    let mut name = false;
                    let mut colon = false;
                    let mut value = false;
                    for child in node.children() {
                        match cst.node(*child).map(|node| node.kind()) {
                            Some(CstKind::Expression) => {
                                assert!(!value);
                                value = true;
                            }
                            Some(CstKind::Error) => assert!(!value),
                            None => match cst.token(*child).unwrap() {
                                Token::Trivia(_) => {}
                                Token::Identifier(_) => {
                                    assert!(!name && !colon && !value);
                                    name = true;
                                }
                                Token::Colon => {
                                    assert!(!colon && !value);
                                    colon = true;
                                }
                                token => panic!("unexpected record-field token: {token:?}"),
                            },
                            kind => panic!("unexpected record-field child: {kind:?}"),
                        }
                    }
                    assert!(name || colon);
                }
                if node.kind() == CstKind::Expression {
                    let forms: Vec<_> = node
                        .children()
                        .iter()
                        .filter_map(|id| {
                            if let Some(node) = cst.node(*id) {
                                Some(node.kind())
                            } else {
                                assert!(matches!(cst.token(*id), Some(Token::Trivia(_))));
                                None
                            }
                        })
                        .collect();
                    assert_eq!(forms.len(), 1);
                    assert!(matches!(
                        forms[0],
                        CstKind::StringLiteralExpression
                            | CstKind::NumericLiteralExpression
                            | CstKind::IdentifierExpression
                            | CstKind::ParenthesizedExpression
                            | CstKind::TupleExpression
                            | CstKind::CollectionExpression
                            | CstKind::RecordExpression
                            | CstKind::BlockExpression
                            | CstKind::PostfixExpression
                            | CstKind::UnaryExpression
                            | CstKind::BinaryExpression
                            | CstKind::Error
                    ));
                }
                if matches!(
                    node.kind(),
                    CstKind::StringLiteralType
                        | CstKind::StringLiteralExpression
                        | CstKind::NumericLiteralExpression
                        | CstKind::IdentifierExpression
                ) {
                    let significant: Vec<_> = node
                        .children()
                        .iter()
                        .filter(|id| !matches!(cst.token(**id), Some(Token::Trivia(_))))
                        .collect();
                    assert_eq!(significant.len(), 1);
                    assert!(matches!(
                        (node.kind(), cst.token(*significant[0])),
                        (
                            CstKind::StringLiteralType | CstKind::StringLiteralExpression,
                            Some(Token::StringLiteral(_))
                        ) | (
                            CstKind::NumericLiteralExpression,
                            Some(Token::NumericLiteral(_))
                        ) | (CstKind::IdentifierExpression, Some(Token::Identifier(_)))
                    ));
                }
                if node.kind() == CstKind::NumericLiteralType {
                    let tokens: Vec<_> = node
                        .children()
                        .iter()
                        .map(|id| {
                            cst.token(*id)
                                .expect("numeric singleton children are tokens")
                        })
                        .filter(|token| !matches!(token, Token::Trivia(_)))
                        .collect();
                    let unsigned = if tokens.first() == Some(&&Token::Minus) {
                        &tokens[1..]
                    } else {
                        assert!(!tokens.is_empty());
                        &tokens[..]
                    };
                    assert!(matches!(
                        unsigned,
                        [] | [Token::NumericLiteral(_)]
                            | [
                                Token::NumericLiteral(crate::token::NumericLiteral::Integer(_)),
                                Token::Slash
                            ]
                            | [
                                Token::NumericLiteral(crate::token::NumericLiteral::Integer(_)),
                                Token::Slash,
                                Token::NumericLiteral(crate::token::NumericLiteral::Integer(_))
                            ]
                    ));
                }
                if node.kind() == CstKind::PostfixExpression {
                    let forms: Vec<_> = node
                        .children()
                        .iter()
                        .filter_map(|id| {
                            if let Some(node) = cst.node(*id) {
                                Some(node.kind())
                            } else {
                                assert!(matches!(cst.token(*id), Some(Token::Trivia(_))));
                                None
                            }
                        })
                        .collect();
                    assert!(forms.len() >= 2);
                    assert!(matches!(
                        forms[0],
                        CstKind::StringLiteralExpression
                            | CstKind::NumericLiteralExpression
                            | CstKind::IdentifierExpression
                            | CstKind::ParenthesizedExpression
                            | CstKind::TupleExpression
                            | CstKind::CollectionExpression
                            | CstKind::RecordExpression
                            | CstKind::BlockExpression
                            | CstKind::Error
                    ));
                    assert!(forms[1..].iter().all(|kind| matches!(
                        kind,
                        CstKind::ProjectionSuffix
                            | CstKind::CallSuffix
                            | CstKind::IndexSuffix
                            | CstKind::Error
                    )));
                }
                if matches!(
                    node.kind(),
                    CstKind::Tuple
                        | CstKind::Collection
                        | CstKind::Record
                        | CstKind::ParenthesizedExpression
                        | CstKind::TupleExpression
                        | CstKind::CollectionExpression
                        | CstKind::RecordExpression
                        | CstKind::BlockExpression
                        | CstKind::CallSuffix
                        | CstKind::IndexSuffix
                ) {
                    assert_eq!(node.children().len(), 1);
                    let group = node.children()[0];
                    assert_eq!(
                        cst.node(group).unwrap().kind(),
                        CstKind::Group(match node.kind() {
                            CstKind::Tuple
                            | CstKind::ParenthesizedExpression
                            | CstKind::TupleExpression
                            | CstKind::CallSuffix => crate::token::Delimiter::Parenthesis,
                            CstKind::Collection
                            | CstKind::CollectionExpression
                            | CstKind::IndexSuffix => crate::token::Delimiter::Bracket,
                            CstKind::Record
                            | CstKind::RecordExpression
                            | CstKind::BlockExpression => crate::token::Delimiter::Brace,
                            _ => unreachable!(),
                        })
                    );
                    assert_eq!(cst.source().span(group), Some(span));
                }
                if node.kind() == CstKind::FunctionType {
                    let mut significant = node
                        .children()
                        .iter()
                        .copied()
                        .filter(|id| !matches!(cst.token(*id), Some(Token::Trivia(_))));
                    let parameters = significant.next().unwrap();
                    assert!(matches!(
                        cst.node(parameters).unwrap().kind(),
                        CstKind::Tuple | CstKind::Error
                    ));
                    assert_eq!(cst.token(significant.next().unwrap()), Some(&Token::Arrow));
                    for returned in significant {
                        assert!(matches!(
                            cst.node(returned).unwrap().kind(),
                            CstKind::Type | CstKind::Error
                        ));
                    }
                }
                stack.extend(node.children().iter().rev().copied());
            } else {
                assert!(cst.token(id).is_some());
                leaves.push(id);
            }
        }
        assert_eq!(roots, 1);
        assert!(
            seen.into_iter().all(|seen| seen),
            "no detached arena entries"
        );
        let expected: Vec<_> = (0..tokens.len())
            .map(|index| cst.token_id(index).unwrap())
            .collect();
        assert_eq!(leaves, expected);
        assert_eq!(
            cst.leaves(cst.root()).unwrap().collect::<Vec<_>>(),
            expected
        );
        let reconstructed: String = leaves
            .iter()
            .map(|id| cst.source().slice(*id).unwrap())
            .collect();
        assert_eq!(reconstructed, source);
        assert!(
            cst.diagnostics()
                .windows(2)
                .all(|pair| pair[0].span.start <= pair[1].span.start)
        );
        for diagnostic in cst.diagnostics() {
            assert!(source.get(diagnostic.span.range()).is_some());
            assert!(diagnostic.to_string().chars().all(|ch| !ch.is_control()));
        }
        let retained: Vec<_> = cst
            .diagnostics()
            .iter()
            .filter(|diagnostic| {
                !matches!(
                    diagnostic.kind,
                    DiagnosticKind::ExpectedSyntax { .. }
                        | DiagnosticKind::TypeNestingLimitExceeded { .. }
                        | DiagnosticKind::ExpressionNestingLimitExceeded { .. }
                )
            })
            .copied()
            .collect();
        assert_eq!(retained, grouped.diagnostics());
        cst
    }

    /// Selects grammar nodes in source preorder, independently of arena order.
    fn grammar_nodes(cst: &Cst) -> Vec<CstId> {
        let mut result = Vec::new();
        let mut stack = vec![cst.root()];
        while let Some(id) = stack.pop() {
            if let Some(node) = cst.node(id) {
                if !matches!(node.kind(), CstKind::Root | CstKind::Group(_)) {
                    result.push(id);
                }
                stack.extend(node.children().iter().rev().copied());
            }
        }
        result
    }

    #[test]
    fn public_type_parsing_builds_flat_paths_and_real_generic_delimiters() {
        let cst = assert_parse(" /*é*/ module::Outer<A, B<C>>::Inner<D> //tail");
        assert!(cst.diagnostics().is_empty());
        let root = cst.node(cst.root()).unwrap();
        assert_eq!(root.children().len(), 3); // Type, whitespace, line comment.
        let reference = cst
            .node(cst.node(root.children()[0]).unwrap().children()[0])
            .unwrap();
        let segments: Vec<_> = reference
            .children()
            .iter()
            .filter_map(|id| {
                (cst.node(*id)
                    .is_some_and(|node| node.kind() == CstKind::TypeSegment))
                .then_some(cst.source().slice(*id).unwrap())
            })
            .collect();
        assert_eq!(segments, [" /*é*/ module", "Outer<A, B<C>>", "Inner<D>"]);
        let dump = cst.tree(cst.root()).unwrap().to_string();
        assert!(dump.contains("GenericArguments"));
        assert!(!dump.contains("missing closer"));
    }

    #[test]
    fn argument_recovery_retains_later_items_without_cascading() {
        for (source, expected, item_names) in [
            ("A<>", Expected::Item("type"), vec![]),
            ("A<B,,>", Expected::Item("type"), vec!["B"]),
            ("A<B,,C,D>", Expected::Item("type"), vec!["B", "C", "D"]),
            (
                "A<B C,D>",
                Expected::Token(&Token::Comma),
                vec!["B", " C", "D"],
            ),
            (
                "A<B [C, D], E>",
                Expected::Token(&Token::Comma),
                vec!["B", " [C, D]", " E"],
            ),
            (
                "A<B = <X,Y>, C>",
                Expected::Token(&Token::Comma),
                vec!["B", " C"],
            ),
            ("A<::B,C>", Expected::Item("type"), vec!["B", "C"]),
            (
                "A<,[\"x,y>\"],B>",
                Expected::Item("type"),
                vec!["[\"x,y>\"]", "B"],
            ),
        ] {
            let cst = assert_parse(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert_eq!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::ExpectedSyntax { expected }
            );
            let list = grammar_nodes(&cst)
                .into_iter()
                .find(|id| cst.node(*id).unwrap().kind() == CstKind::GenericArguments)
                .unwrap();
            let arguments: Vec<_> = cst
                .node(list)
                .unwrap()
                .children()
                .iter()
                .filter_map(|id| {
                    (cst.node(*id)
                        .is_some_and(|node| node.kind() == CstKind::Type))
                    .then_some(cst.source().slice(*id).unwrap())
                })
                .collect();
            assert_eq!(arguments, item_names, "{source:?}");
            assert!(cst.node(list).unwrap().closing_delimiter().is_some());
        }
    }

    #[test]
    fn path_recovery_and_extra_input_do_not_parse_a_second_root_type() {
        for source in [
            "A::",
            "A::::B",
            "A::, B",
            "A B<C>",
            "@ A::B",
            "A<B<C,,>,D>",
            "A<B /*tail*/",
            "",
            " /*é*/ ",
        ] {
            let cst = assert_parse(source);
            assert!(!cst.diagnostics().is_empty(), "{source:?}");
        }
        let cst = assert_parse("A B<C>");
        assert_eq!(cst.diagnostics().len(), 1);
        assert_eq!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::ExpectedSyntax {
                expected: Expected::EndOfInput
            }
        );
        let root = cst.node(cst.root()).unwrap();
        assert_eq!(cst.node(root.children()[1]).unwrap().kind(), CstKind::Error);
        assert_eq!(cst.source().slice(root.children()[1]), Some(" B<C>"));
        let cst = assert_parse("A::, B");
        assert_eq!(cst.diagnostics().len(), 1); // Missing segment already explains the comma.
        let cst = assert_parse("A<B /*tail*/");
        assert!(
            cst.tree(cst.root())
                .unwrap()
                .to_string()
                .contains("GenericArguments (missing closer)")
        );
    }

    #[test]
    fn earlier_stage_diagnostics_win_ties_without_losing_duplicates() {
        let cst = assert_parse("A<@>");
        assert!(matches!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::UnrecognizedCharacter { .. }
        ));
        assert!(matches!(
            cst.diagnostics()[1].kind,
            DiagnosticKind::ExpectedSyntax { .. }
        ));
        assert_eq!(cst.diagnostics()[0].span, cst.diagnostics()[1].span);
        let cst = assert_parse("]");
        assert!(matches!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::UnexpectedClosingDelimiter { .. }
        ));
        assert!(matches!(
            cst.diagnostics()[1].kind,
            DiagnosticKind::ExpectedSyntax { .. }
        ));
        let cst = assert_parse("A<B<C");
        assert_eq!(cst.diagnostics().len(), 2);
        assert_eq!(cst.diagnostics()[0], cst.diagnostics()[1]);
        let cst = assert_parse("A<B<( /*");
        let at_eof: Vec<_> = cst
            .diagnostics()
            .iter()
            .filter(|diagnostic| diagnostic.span.start == cst.source().text().len())
            .collect();
        assert_eq!(at_eof.len(), 4);
        assert!(matches!(
            at_eof[0].kind,
            DiagnosticKind::UnterminatedBlockComment { .. }
        ));
        assert!(matches!(
            at_eof[1].kind,
            DiagnosticKind::MissingClosingDelimiter { .. }
        ));
        assert!(matches!(
            at_eof[2].kind,
            DiagnosticKind::ExpectedSyntax { .. }
        ));
        assert!(
            at_eof[2..]
                .iter()
                .all(|diagnostic| matches!(diagnostic.kind, DiagnosticKind::ExpectedSyntax { .. }))
        );
    }

    #[test]
    fn the_nesting_guard_skips_rejected_lists_and_restores_its_budget() {
        for nesting in [
            super::MAX_TYPE_NESTING - 1,
            super::MAX_TYPE_NESTING,
            super::MAX_TYPE_NESTING + 1,
            4096,
        ] {
            let source = format!("{}X{}", "A<".repeat(nesting), ">".repeat(nesting));
            let cst = assert_parse(&source);
            if nesting <= super::MAX_TYPE_NESTING {
                assert!(cst.diagnostics().is_empty());
            } else {
                assert_eq!(cst.diagnostics().len(), 1);
                assert_eq!(
                    cst.diagnostics()[0].kind,
                    DiagnosticKind::TypeNestingLimitExceeded {
                        limit: super::MAX_TYPE_NESTING
                    }
                );
            }
        }
        let chain = format!(
            "{}X{}",
            "A<".repeat(super::MAX_TYPE_NESTING),
            ">".repeat(super::MAX_TYPE_NESTING)
        );
        let cst = assert_parse(&format!("Root<{chain}, {chain}>"));
        assert_eq!(cst.diagnostics().len(), 2);
        assert!(cst.diagnostics().iter().all(|diagnostic| matches!(
            diagnostic.kind,
            DiagnosticKind::TypeNestingLimitExceeded { .. }
        )));
        let rejected = 2 * (super::MAX_TYPE_NESTING - 1) + 1;
        assert_eq!(cst.diagnostics()[0].span.start, "Root<".len() + rejected);
        assert_eq!(
            cst.diagnostics()[1].span.start,
            "Root<".len() + chain.len() + 2 + rejected
        );
        let incomplete = assert_parse(&format!("{}X", "A<".repeat(4096)));
        assert_eq!(incomplete.diagnostics().len(), super::MAX_TYPE_NESTING + 1);
        assert!(matches!(
            incomplete.diagnostics()[0].kind,
            DiagnosticKind::TypeNestingLimitExceeded { .. }
        ));
    }

    #[test]
    fn wide_paths_and_argument_lists_materialize_without_recursive_ownership() {
        let path = std::iter::repeat_n("A", 4096)
            .collect::<Vec<_>>()
            .join("::");
        let arguments = std::iter::repeat_n("A", 4096).collect::<Vec<_>>().join(",");
        for source in [path, format!("Outer<{arguments}>")] {
            let cst = assert_parse(&source);
            assert!(cst.diagnostics().is_empty());
            drop(cst);
        }
    }

    #[test]
    fn every_utf8_truncation_of_representative_inputs_stays_lossless() {
        for source in [
            " /*é🦀*/ Outer<A::B<C>, D>::Tail //end\r\n",
            "A<B,,[C), D<@>>::E /*unterminated",
            "@ \"broken\\q\" A<B<C>>::D extra",
            ":: :: (",
            "type Name< = ( = Body<T>",
        ] {
            for end in 0..=source.len() {
                if source.is_char_boundary(end) {
                    assert_parse(&source[..end]);
                }
            }
        }
    }

    /// Bounded independent recognizer for an alphabet of identifiers and type
    /// punctuation. It has no recovery and accepts only a complete input sequence.
    fn reference_type(tokens: &[&str], position: &mut usize) -> bool {
        loop {
            if tokens.get(*position) != Some(&"A") {
                return false;
            }
            *position += 1;
            if tokens.get(*position) == Some(&"<") {
                *position += 1;
                if !reference_type(tokens, position) {
                    return false;
                }
                while tokens.get(*position) == Some(&",") {
                    *position += 1;
                    if tokens.get(*position) == Some(&">") {
                        break;
                    }
                    if !reference_type(tokens, position) {
                        return false;
                    }
                }
                if tokens.get(*position) != Some(&">") {
                    return false;
                }
                *position += 1;
            }
            if tokens.get(*position) != Some(&"::") {
                return true;
            }
            *position += 1;
        }
    }

    #[test]
    fn all_short_punctuation_sequences_agree_with_an_independent_recognizer() {
        let alphabet = ["A", "::", "<", ">", ","];
        for length in 0..=5 {
            for mut code in 0..5usize.pow(length) {
                let tokens: Vec<_> = (0..length)
                    .map(|_| {
                        let token = alphabet[code % 5];
                        code /= 5;
                        token
                    })
                    .collect();
                let mut position = 0;
                let valid = reference_type(&tokens, &mut position) && position == tokens.len();
                let source = tokens.join(" ");
                let cst = assert_parse(&source);
                assert_eq!(cst.diagnostics().is_empty(), valid, "{source:?}");
            }
        }
    }

    /// A bounded test recipe supplies expected grammar independently of parsing.
    #[derive(Clone, Debug)]
    struct TypeRecipe(Vec<(String, Option<Vec<TypeRecipe>>)>);

    impl TypeRecipe {
        fn source(&self) -> String {
            self.0
                .iter()
                .map(|(name, arguments)| match arguments {
                    Some(arguments) => format!(
                        "{name} /*é*/ < {} >",
                        arguments
                            .iter()
                            .map(Self::source)
                            .collect::<Vec<_>>()
                            .join(" , ")
                    ),
                    None => name.clone(),
                })
                .collect::<Vec<_>>()
                .join(" :: ")
        }

        fn outline(&self, output: &mut Vec<(CstKind, Option<String>)>) {
            output.push((CstKind::Type, None));
            output.push((CstKind::TypeRef, None));
            for (name, arguments) in &self.0 {
                output.push((CstKind::TypeSegment, Some(name.clone())));
                if let Some(arguments) = arguments {
                    output.push((CstKind::GenericArguments, None));
                    for argument in arguments {
                        argument.outline(output);
                    }
                }
            }
        }
    }

    fn type_recipes() -> BoxedStrategy<TypeRecipe> {
        let name =
            prop::sample::select(vec!["A", "B", "_X", "module", "Type"]).prop_map(str::to_owned);
        prop::collection::vec(name.clone().prop_map(|name| (name, None)), 1..4)
            .prop_map(TypeRecipe)
            .prop_recursive(3, 48, 6, move |inner| {
                prop::collection::vec(
                    (
                        name.clone(),
                        prop::option::of(prop::collection::vec(inner, 1..4)),
                    ),
                    1..4,
                )
                .prop_map(TypeRecipe)
            })
            .boxed()
    }

    proptest! {
        #[test]
        fn generated_type_recipes_preserve_their_grammar(recipe in type_recipes()) {
            let source = recipe.source();
            let cst = assert_parse(&source);
            prop_assert!(cst.diagnostics().is_empty());
            let mut expected = Vec::new();
            recipe.outline(&mut expected);
            let actual: Vec<_> = grammar_nodes(&cst).into_iter().map(|id| {
                let node = cst.node(id).unwrap();
                let name = if node.kind() == CstKind::TypeSegment {
                    node.children().iter().find_map(|id| match cst.token(*id) {
                        Some(Token::Identifier(name)) => Some(name.clone()), _ => None,
                    })
                } else { None };
                (node.kind(), name)
            }).collect();
            prop_assert_eq!(actual, expected);
        }

        #[test]
        fn arbitrary_utf8_parsing_preserves_every_source_occurrence(chars in prop::collection::vec(any::<char>(), 0..128)) {
            assert_parse(&chars.into_iter().collect::<String>());
        }

        #[test]
        fn malformed_fragment_streams_recover_without_losing_text(parts in prop::collection::vec(
            prop::sample::select(vec!["A", "::", "<", ">", ",", "(", ")", "[", "]", "{", "}", "/*é*/", "\n", "@", "\"x\"", "type"]), 0..80)) {
            assert_parse(&parts.join(" "));
        }
    }

    /// Recognizes identifiers only, isolating list-helper tests from type grammar.
    fn identifier(cursor: &mut Cursor<'_>) -> Result<CstId, ParseError> {
        if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
            Ok(cursor.bump().unwrap())
        } else {
            Err(cursor.error(Expected::Item("identifier")))
        }
    }

    /// Exercises the list helper without implementing any language-level types.
    fn identifiers(cursor: &mut Cursor<'_>) -> Result<Delimited<CstId>, ParseError> {
        cursor.delimited_nonempty(
            &Token::LessThan,
            &Token::Comma,
            &Token::GreaterThan,
            "identifier",
            identifier,
        )
    }

    /// Reconstructs raw child ranges without flattening or dropping trivia.
    fn text(tree: &Cst, ids: &[CstId]) -> String {
        ids.iter()
            .map(|id| tree.source().slice(*id).unwrap())
            .collect()
    }

    #[test]
    fn lookahead_is_non_consuming_and_consumed_ranges_retain_trivia() {
        let source = " /* lead */ name \n :: /* trail */ ";
        let tree = group(lex(source));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let start = cursor.position();
        let name = cursor.peek().unwrap();
        assert_eq!(cursor.peek_token(), Some(&Token::Identifier("name".into())));
        assert_eq!(cursor.peek(), Some(name));
        assert_eq!(cursor.position(), start);
        assert_eq!(cursor.eat(&Token::Comma), None);
        assert_eq!(cursor.position(), start);
        assert_eq!(cursor.bump(), Some(name));
        assert_eq!(text(&tree, cursor.consumed_from(start)), " /* lead */ name");
        assert!(cursor.at(&Token::ColonColon));
        assert!(cursor.expect(&Token::ColonColon).is_ok());
        let end = cursor.position();
        assert_eq!(cursor.peek(), None);
        assert_eq!(cursor.bump(), None);
        assert_eq!(cursor.position(), end);
        assert_eq!(text(&tree, cursor.remaining()), " /* trail */ ");
        assert_eq!(
            text(&tree, cursor.consumed_from(start)) + &text(&tree, cursor.remaining()),
            source,
        );
    }

    #[test]
    fn nested_groups_are_single_items_and_errors_focus_on_their_openers() {
        let tree = group(lex(" /*é*/ (A, B) tail"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let group_id = cursor.peek().unwrap();
        assert!(tree.node(group_id).is_some());
        assert_eq!(cursor.peek_token(), None);
        assert!(!cursor.at(&Token::OpenParen));
        let start = cursor.position();
        assert_eq!(
            cursor.expect(&Token::LessThan),
            Err(ParseError {
                expected: Expected::Token(&Token::LessThan),
                span: Span { start: 8, end: 9 },
            })
        );
        assert_eq!(cursor.position(), start);
        assert_eq!(cursor.bump(), Some(group_id));
        assert_eq!(cursor.peek_token(), Some(&Token::Identifier("tail".into())));
    }

    #[test]
    fn complete_group_cursors_exclude_delimiters_and_stop_before_the_closer() {
        let tree = group(lex("( A /* tail */ ) next"));
        let group_id = tree.node(tree.root()).unwrap().children()[0];
        let mut cursor = Cursor::new(&tree, group_id).unwrap();
        let name = identifier(&mut cursor).unwrap();
        assert_eq!(tree.source().slice(name), Some("A"));
        assert_eq!(cursor.peek(), None);
        assert_eq!(text(&tree, cursor.remaining()), " /* tail */ ");
        assert_eq!(
            cursor.error(Expected::Item("type")),
            ParseError {
                expected: Expected::Item("type"),
                span: Span { start: 15, end: 15 },
            }
        );
        assert_eq!(cursor.bump(), None);
    }

    #[test]
    fn incomplete_group_boundaries_use_recovery_or_eof_positions() {
        for (source, expected) in [("([ A ) next", 5), ("([ A ", 5)] {
            let tree = group(lex(source));
            let parens = tree.node(tree.root()).unwrap().children()[0];
            let brackets = tree.node(parens).unwrap().children()[1];
            let mut cursor = Cursor::new(&tree, brackets).unwrap();
            identifier(&mut cursor).unwrap();
            assert_eq!(cursor.peek(), None);
            assert_eq!(
                cursor.error(Expected::Token(&Token::GreaterThan)).span,
                Span {
                    start: expected,
                    end: expected
                }
            );
            assert_eq!(text(&tree, cursor.remaining()), " ");
        }
    }

    #[test]
    fn empty_and_trivia_only_scopes_have_precise_insertion_boundaries() {
        for source in ["", " /*é*/\r\n"] {
            let tree = group(lex(source));
            let cursor = Cursor::new(&tree, tree.root()).unwrap();
            assert_eq!(cursor.peek(), None);
            assert_eq!(
                cursor.error(Expected::Item("type")).span,
                Span {
                    start: source.len(),
                    end: source.len()
                }
            );
            assert_eq!(text(&tree, cursor.remaining()), source);
        }
        let tree = group(lex("()"));
        let group_id = tree.node(tree.root()).unwrap().children()[0];
        let cursor = Cursor::new(&tree, group_id).unwrap();
        assert_eq!(cursor.peek(), None);
        assert_eq!(
            cursor.error(Expected::Item("type")).span,
            Span { start: 1, end: 1 }
        );
    }

    #[test]
    fn cursor_start_requires_a_node_from_the_delimiter_tree() {
        let tree = group(lex("x"));
        assert!(Cursor::new(&tree, tree.token_id(0).unwrap()).is_none());
        let mut other = Source::new("");
        for _ in 0..=tree.source().span_count() {
            other.alloc_span(Span { start: 0, end: 0 }).unwrap();
        }
        let out_of_range = other.id(tree.source().span_count()).unwrap();
        assert!(Cursor::new(&tree, out_of_range).is_none());
    }

    #[test]
    fn nonempty_lists_keep_real_punctuation_item_ids_and_consumed_trivia() {
        let source = " /* lead */ < A /* x */, B > tail";
        let tree = group(lex(source));
        let diagnostics = tree.diagnostics().to_vec();
        let span_count = tree.source().span_count();
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let start = cursor.position();
        let parsed = identifiers(&mut cursor).unwrap();
        assert_eq!(tree.token(parsed.opening), Some(&Token::LessThan));
        assert_eq!(tree.token(parsed.closing), Some(&Token::GreaterThan));
        assert_eq!(
            parsed
                .items
                .iter()
                .map(|id| tree.source().slice(*id).unwrap())
                .collect::<Vec<_>>(),
            ["A", "B"]
        );
        assert_eq!(
            text(&tree, cursor.consumed_from(start)),
            " /* lead */ < A /* x */, B >"
        );
        assert_eq!(text(&tree, cursor.remaining()), " tail");
        assert_eq!(tree.source().span_count(), span_count);
        assert_eq!(tree.diagnostics(), diagnostics);
    }

    /// Test-only recursive lists exercise delimiter ownership without defining
    /// type references or accepting this grammar as phay syntax.
    #[derive(Debug)]
    enum Item {
        Identifier(CstId),
        List(Delimited<Item>),
    }

    /// Parses the test grammar: an identifier or a recursively nested list.
    fn item(cursor: &mut Cursor<'_>) -> Result<Item, ParseError> {
        if cursor.at(&Token::LessThan) {
            cursor
                .delimited_nonempty(
                    &Token::LessThan,
                    &Token::Comma,
                    &Token::GreaterThan,
                    "item",
                    item,
                )
                .map(Item::List)
        } else {
            identifier(cursor).map(Item::Identifier)
        }
    }

    #[test]
    fn recursive_item_parsers_consume_only_their_own_list_closers() {
        let tree = group(lex("<A, <B, C>, D>> tail"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let Item::List(parsed) = item(&mut cursor).unwrap() else {
            panic!("expected list")
        };
        assert_eq!(parsed.items.len(), 3);
        let Item::List(inner) = &parsed.items[1] else {
            panic!("expected inner list")
        };
        assert_eq!(inner.items.len(), 2);
        let Item::Identifier(name) = inner.items[1] else {
            panic!("expected identifier")
        };
        assert_eq!(tree.source().slice(name), Some("C"));
        assert_ne!(inner.closing, parsed.closing);
        assert!(cursor.at(&Token::GreaterThan));
        assert_eq!(text(&tree, cursor.remaining()), "> tail");
    }

    #[test]
    fn one_trailing_separator_consumes_the_closer_without_calling_the_item_parser_again() {
        let tree = group(lex("<A, B, /*é*/ >> tail"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let mut calls = 0;
        let parsed = cursor
            .delimited_nonempty(
                &Token::LessThan,
                &Token::Comma,
                &Token::GreaterThan,
                "identifier",
                |cursor| {
                    calls += 1;
                    identifier(cursor)
                },
            )
            .unwrap();
        assert_eq!(calls, 2);
        assert_eq!(parsed.items.len(), 2);
        assert_eq!(tree.token(parsed.closing), Some(&Token::GreaterThan));
        assert_eq!(text(&tree, cursor.remaining()), "> tail");
    }

    #[test]
    fn a_nested_fixed_group_is_one_list_item_even_when_it_contains_commas() {
        let tree = group(lex("<(A, B), C>"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let parsed = cursor
            .delimited_nonempty(
                &Token::LessThan,
                &Token::Comma,
                &Token::GreaterThan,
                "item",
                |cursor| {
                    if cursor.peek().is_some_and(|id| tree.node(id).is_some()) {
                        Ok(cursor.bump().unwrap())
                    } else {
                        identifier(cursor)
                    }
                },
            )
            .unwrap();
        assert_eq!(parsed.items.len(), 2);
        assert_eq!(tree.source().slice(parsed.items[0]), Some("(A, B)"));
        assert_eq!(tree.source().slice(parsed.items[1]), Some("C"));
        assert_eq!(cursor.peek(), None);
    }

    #[test]
    fn helper_failures_leave_lexical_and_grouping_diagnostics_unchanged() {
        let source = "([<@ /* unterminated";
        let tree = group(lex(source));
        let diagnostics = tree.diagnostics().to_vec();
        let spans = tree.source().span_count();
        assert_eq!(diagnostics.len(), 4);
        let parens = tree.node(tree.root()).unwrap().children()[0];
        let brackets = tree.node(parens).unwrap().children()[1];
        let mut cursor = Cursor::new(&tree, brackets).unwrap();
        assert_eq!(
            identifiers(&mut cursor),
            Err(ParseError {
                expected: Expected::Item("identifier"),
                span: Span { start: 3, end: 4 },
            })
        );
        assert_eq!(text(&tree, cursor.remaining()), "@ /* unterminated");
        assert_eq!(tree.diagnostics(), diagnostics);
        assert_eq!(tree.source().span_count(), spans);
        assert_eq!(tree.source().text(), source);
    }

    #[test]
    fn malformed_lists_return_one_local_error_without_consuming_the_failure_token() {
        for (source, expected, span, remaining) in [
            (
                "name>",
                Expected::Token(&Token::LessThan),
                Span { start: 0, end: 4 },
                "name>",
            ),
            (
                "<>",
                Expected::Item("identifier"),
                Span { start: 1, end: 2 },
                ">",
            ),
            (
                "<,>",
                Expected::Item("identifier"),
                Span { start: 1, end: 2 },
                ",>",
            ),
            (
                "<A,,B>",
                Expected::Item("identifier"),
                Span { start: 3, end: 4 },
                ",B>",
            ),
            (
                "<A B>",
                Expected::Token(&Token::Comma),
                Span { start: 3, end: 4 },
                " B>",
            ),
            (
                "<",
                Expected::Item("identifier"),
                Span { start: 1, end: 1 },
                "",
            ),
            (
                "<A",
                Expected::Token(&Token::GreaterThan),
                Span { start: 2, end: 2 },
                "",
            ),
            (
                "<A,",
                Expected::Token(&Token::GreaterThan),
                Span { start: 3, end: 3 },
                "",
            ),
            (
                "<A /*é*/",
                Expected::Token(&Token::GreaterThan),
                Span { start: 9, end: 9 },
                " /*é*/",
            ),
        ] {
            let tree = group(lex(source));
            let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
            assert_eq!(identifiers(&mut cursor), Err(ParseError { expected, span }));
            assert_eq!(text(&tree, cursor.remaining()), remaining);
        }
    }

    #[test]
    fn missing_list_closer_does_not_escape_a_fixed_group_boundary() {
        let tree = group(lex("(<A) next"));
        let group_id = tree.node(tree.root()).unwrap().children()[0];
        let mut cursor = Cursor::new(&tree, group_id).unwrap();
        assert_eq!(
            identifiers(&mut cursor),
            Err(ParseError {
                expected: Expected::Token(&Token::GreaterThan),
                span: Span { start: 3, end: 3 },
            })
        );
        assert_eq!(cursor.peek(), None);
    }

    #[test]
    fn callback_errors_propagate_without_rewinding_or_replacing_the_expectation() {
        let tree = group(lex("<A B>"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let result: Result<Delimited<()>, _> = cursor.delimited_nonempty(
            &Token::LessThan,
            &Token::Comma,
            &Token::GreaterThan,
            "item",
            |cursor| {
                cursor.bump();
                Err(cursor.error(Expected::Item("custom item suffix")))
            },
        );
        assert_eq!(
            result,
            Err(ParseError {
                expected: Expected::Item("custom item suffix"),
                span: Span { start: 3, end: 4 },
            })
        );
        assert_eq!(text(&tree, cursor.remaining()), " B>");
    }

    #[test]
    #[should_panic(expected = "list item parser must consume input on success")]
    fn list_item_success_must_advance_the_cursor() {
        let tree = group(lex("<A>"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let _ = cursor.delimited_nonempty(
            &Token::LessThan,
            &Token::Comma,
            &Token::GreaterThan,
            "item",
            |_| Ok(()),
        );
    }
}
