# phay-syntax

Lossless tokenization, delimiter grouping, and type/declaration parsing for phay.
Use `lex` to obtain tokens, source locations, and lexical errors, then `group` to
organize parentheses, brackets, and braces into a concrete syntax tree (CST).
Tokens are the tree's leaves; groups contain those leaves and any nested groups.

The representation is lossless: it preserves every source byte, including
whitespace, comments, and malformed input. Errors are reported separately,
without discarding tokens. Use `parse_type`, `parse_type_definition`, or
`parse_type_annotation` instead of `group` to recognize one complete type,
type declaration, or annotation. Grouping alone does not validate grammar; these
parsers do not handle complete programs. `parse_definition` and
`parse_let_binding` recognize `def` and `let` headers with opaque initializers.
`parse_expression` retains input under an opaque expression node, checking only
that something other than trivia is present. It does not validate expression grammar.

This crate does not resolve names, check types, or perform semantic validation.
It is independent of `phay-typing` and uses no lexer/parser library.

## Example

Tokenize and group a type definition, inspect its name token without resolving
it, and reconstruct the source from the tree's leaves:

```rust
use phay_syntax::{group, lex, token::Token};

let source = "type Count = Int // values\n";
let lexed = lex(source);
assert_eq!(lexed.tokens()[0], Token::Type);
let name = lexed.token_id(2).unwrap();
assert_eq!(lexed.source().slice(name), Some("Count"));

let tree = group(lexed);
assert_eq!(tree.source().slice(name), Some("Count")); // Token IDs survive grouping.
assert!(tree.diagnostics().is_empty());
let reconstructed: String = tree.leaves(tree.root()).unwrap()
    .map(|id| tree.source().slice(id).unwrap())
    .collect();
assert_eq!(reconstructed, source); // Includes the comment and line ending.
```

## Lexical rules

The fixed vocabulary is:

- Keywords: `def`, `let`, `type`. Longer names such as `define`, `let_value`,
  and `type_name` remain identifiers. Keyword matching is case-sensitive.
- Symbols: `::`, `:`, `..`, `->`, `/`, `!`, `&`, `|`, `,`, `(`, `)`, `{`, `}`,
  `[`, `]`, `=`, `<`, `>`.

`->` is one atomic `Arrow` token.

`::` is one token, preferred over `:` when the colons are adjacent. `..` is also
one token; a lone `.` remains unrecognized input. Recognizing these symbols does
not validate path or record grammar.

Identifiers use `[A-Za-z_][A-Za-z0-9_]*`. Integers contain ASCII digits;
decimals require digits on both sides of the dot. Rationals use `[0-9]+/[0-9]+`,
with no whitespace around the slash; `123 / 456` remains separate tokens.
Each numeric form may have one adjacent leading `-`, as in `-42`, `-1.5`, or
`-123/456`. The sign is retained without interpreting its value. A standalone
`-` or one separated from the digits by whitespace or a comment remains invalid.
Zero denominators are accepted without value validation. Plus signs, exponents,
digit separators, suffixes, and base prefixes are not part of a numeric literal.
For example, `12e3` becomes an integer and an identifier, not a lexical error.

Numeric tokens use `Token::NumericLiteral` with a `NumericLiteral` payload that
distinguishes integer, decimal, and rational spellings:

```rust
use phay_syntax::{lex, token::{NumericLiteral, Token}};

let lexed = lex("007 -001.0200 -123/456");
assert_eq!(lexed.tokens()[0],
    Token::NumericLiteral(NumericLiteral::Integer("007".into())));
assert_eq!(lexed.tokens()[2],
    Token::NumericLiteral(NumericLiteral::Decimal("-001.0200".into())));
assert_eq!(lexed.tokens()[4],
    Token::NumericLiteral(NumericLiteral::Rational("-123/456".into())));
```

Strings and comments accept UTF-8 text, and block comments nest. Literal values
are not decoded or converted to numbers. Strings retain their quotes and escape
spellings. Supported escapes are `\"`, `\\`, `\n`, `\r`, `\t`, and `\0`; Unicode
escape syntax is not supported. Strings stop before physical CR/LF line endings,
including after a backslash; line-continuation syntax is unsupported.

Whitespace and comments are retained as *trivia* tokens. Each comment is a
separate token; whitespace forms runs of space, tab, CR, LF, vertical tab, and
form feed. A `//` comment does not include its terminating line ending.

The lexer leaves delimiters unmatched in the flat token stream. Delimiter text
inside strings and comments stays inside those tokens. Grouping is a separate
operation; `<` and `>` remain operators because their role depends on grammar.

## Source locations

`Lexed` owns the original source and exposes tokens in source order. Each token
has a `CstId` for looking up its source text and span. A span is a half-open UTF-8
byte range: it includes its start offset but excludes its end offset. Keep IDs
with their owning result: IDs from different sources are not
interchangeable, and reparsing does not preserve their meaning.

Tokens and original source text are read-only. Empty input has no tokens, and
no end-of-source (EOF) token is emitted. `Lexed::into_parts` transfers the source,
tokens, and diagnostics to later processing without cloning them.

`Cst` retains the source, tokens, and errors after grouping or grammar parsing.
`Cst::node(id)` and `Cst::token(id)` distinguish nodes from token leaves. Use
`Cst::source()` to look up text or spans for either kind of ID.

## Delimiter grouping

`group(lexed)` always returns a `Cst`. Each group includes its real delimiters
and all intervening tokens. The root covers the whole source, including leading
and trailing trivia and empty input. Building and dropping trees do not use
recursive calls through their nesting.

Unbalanced input also produces a tree:

- A closer matching an outer group finishes intervening groups as incomplete
  before closing the matching group. For example, `([)` contains an incomplete
  `[` group inside a complete parenthesis group.
- A closer with no matching open group stays a leaf in the current group or root.
  In `([)]`, the final `]` is a stray root leaf.
- EOF finishes any remaining groups as incomplete, including trailing trivia.

Incomplete groups have no closing token; recovery synthesizes no source text.
Their spans end just before an ancestor's closer, or at EOF. Recovery uses only
delimiter nesting, not indentation or guesses about intent.

## Tree traversal

`Cst::leaves(id)` follows the tree and yields original token IDs in source order.
Pass the root ID for the whole source, any node ID for its subtree, or a token ID
to yield that token once. Delimiters, trivia, and invalid input remain leaves;
missing closers contribute nothing. An empty root has no leaves. Out-of-range
starting IDs return `None`; as with other lookups, foreign IDs with valid indices
are not detected.

```rust
use phay_syntax::{group, lex};

let tree = group(lex(" (Int | [Bool]) tail"));
// The leading space is child 0; the parenthesis group is child 1.
let parens = tree.node(tree.root()).unwrap().children()[1];
let text: String = tree.leaves(parens).unwrap()
    .map(|id| tree.source().slice(id).unwrap())
    .collect();
assert_eq!(text, "(Int | [Bool])");
```

Unlike the whole-source `Cst::tokens()` slice, traversal can select one subtree.
It visits leaves as requested rather than collecting them up front. Traversal
does not use recursive calls, and its extra memory depends on nesting depth,
not the number of siblings.

## Type expressions

`parse_type(lexed)` groups fixed delimiters and parses one type, returning a `Cst`
even when input is malformed. A type reference is a flat `::`-separated path;
each segment is an identifier with optional generic arguments. The entire path
may end in one tuple suffix: `Corge(Quxx, Foo)` or `module::Foo<A>(B, type C)`.
The suffix is not attached to individual path segments. Trivia is allowed before
it, so `Foo (Bar)` also has a suffix. Generic arguments are themselves types,
separated by commas inside `<` and `>`. Argument lists must be nonempty
and may end with a trailing comma. Types can be combined with union `|` and
intersection `&` operators, or collected in parenthesized, comma-separated tuples:
`(Foo, type Bar<A>, Baz | Qux)`. Tuple elements are full types, including
definitions, unions, and intersections. One-element tuples `(Foo)` and `(Foo,)` denote the
same type as `Foo`, so it also makes grouping explicit.
The empty tuple `()` is valid. All lists allow one trailing comma after an
element, but comma-only lists such as `(,)` and `Foo<,>` are errors. Brace-delimited
records, string literals, and numeric literals are also types. Brackets are not
type forms yet.

Function types use a parameter tuple and a return type: `() -> R`, `(A) -> B`,
or `(A, B,) -> C`. Each return is a complete type, so `(A) -> B | C` returns
`B | C`, and `(A) -> (B) -> C` associates to the right. Group the whole function
when it is an operand of a larger union: `((A) -> B) | C`.
Parameters must be parenthesized; `A -> B` is invalid. Reference and definition
header suffixes remain ordinary tuples, so `Foo(A) -> B` is also invalid.

A string or numeric literal used as a type denotes exactly that value, a
*singleton type*. For example, `"open" | "closed"` describes either of two string
values, while `42 | -1.5 | -1/2` describes any of three numbers. Literal types can
occur anywhere a type is expected, including generic arguments (`Box<"tag", 42>`),
tuples, definition bodies, and record values (`{ kind: "circle", scale: -1/2 }`).
Record property names remain identifiers. The parser preserves the lexer token's
variant and spelling without decoding escapes, converting numbers, normalizing
values, or checking singleton-type semantics. Even `1/0` remains valid syntax;
denominator checks belong to a later stage.

As in TypeScript, `&` binds more tightly than `|`: `A | B & C` means
`A | (B & C)`. A singleton tuple overrides precedence: `(A | B) & C`.

```rust
use phay_syntax::{cst::CstKind, lex, parse_type};

let source = "module::Outer<A, B<C>>::Inner<D>";
let cst = parse_type(lex(source));
assert!(cst.diagnostics().is_empty());
let ty = cst.node(cst.root()).unwrap().children()[0];
assert_eq!(cst.node(ty).unwrap().kind(), CstKind::Type);
assert_eq!(cst.source().slice(ty), Some(source));
let reconstructed: String = cst.leaves(cst.root()).unwrap()
    .map(|id| cst.source().slice(id).unwrap()).collect();
assert_eq!(reconstructed, source);

let broken = parse_type(lex("Outer<A,, B>"));
assert_eq!(broken.diagnostics().len(), 1);
assert_eq!(broken.diagnostics()[0].to_string(), "expected type");
assert_eq!(broken.source().text(), "Outer<A,, B>");

let tuple = parse_type(lex("(Foo, type Bar<A>, Baz | Qux)"));
assert!(tuple.diagnostics().is_empty());
let ty = tuple.node(tuple.root()).unwrap().children()[0];
let tuple_node = tuple.node(ty).unwrap().children()[0];
assert_eq!(tuple.node(tuple_node).unwrap().kind(), CstKind::Tuple);
assert!(parse_type(lex("(Foo)")).diagnostics().is_empty());
assert!(parse_type(lex("()")).diagnostics().is_empty());
assert!(parse_type(lex("Corge(Quxx, Foo)")).diagnostics().is_empty());
assert!(parse_type(lex("(Foo,)")).diagnostics().is_empty());
assert!(parse_type(lex("Box<Foo,>")).diagnostics().is_empty());
assert!(!parse_type(lex("(,)")).diagnostics().is_empty());

let status = parse_type(lex(r#"type Status = "open" | "closed""#));
assert!(status.diagnostics().is_empty());
assert!(parse_type(lex(r#"Box<"tag">"#)).diagnostics().is_empty());
let numeric = parse_type(lex("-001/000"));
assert!(numeric.diagnostics().is_empty());
let ty = numeric.node(numeric.root()).unwrap().children()[0];
let literal = numeric.node(ty).unwrap().children()[0];
assert_eq!(numeric.node(literal).unwrap().kind(), CstKind::NumericLiteralType);
assert_eq!(numeric.source().slice(literal), Some("-001/000"));
assert!(parse_type(lex("type Code = 42 | -1.5 | -1/2")).diagnostics().is_empty());
let function = parse_type(lex("(A, B) -> C | D"));
assert!(function.diagnostics().is_empty());
let ty = function.node(function.root()).unwrap().children()[0];
let signature = function.node(ty).unwrap().children()[0];
assert_eq!(function.node(signature).unwrap().kind(), CstKind::FunctionType);
assert!(parse_type(lex("Box<(A) -> B, () -> C>")).diagnostics().is_empty());

let mixed = parse_type(lex("A | B & C"));
assert!(mixed.diagnostics().is_empty());
let ty = mixed.node(mixed.root()).unwrap().children()[0];
let union = mixed.node(mixed.node(ty).unwrap().children()[0]).unwrap();
assert_eq!(union.kind(), CstKind::Union);
assert!(union.children().iter().any(|id|
    mixed.node(*id).is_some_and(|node| node.kind() == CstKind::Intersection)));
```

Grammar nodes have kinds `Type`, `TypeRef`, `TypeSegment`, and `GenericArguments`.
Union operands form one flat `Union` node; intersection operands form a flat
`Intersection` node. Each is emitted only when its operator occurs, so single
operands get no redundant infix node. Every tuple, including an empty or singleton
tuple, has a `Tuple` node whose sole child is the original `Group(Parenthesis)`. The group
retains its real delimiters and contains the parsed elements, commas, and trivia.
Use the group's delimiter accessors to inspect its opener and closer.
A reference's suffix is a direct `Tuple` child of `TypeRef`, after its segments.
Absent and empty suffixes remain distinct: `Foo` has no tuple, while `Foo()` does.
Each literal type has a `StringLiteralType` or `NumericLiteralType` node containing
the original `StringLiteral` or `NumericLiteral` token and any leading trivia.
Numeric tokens retain their `Integer`, `Decimal`, or `Rational` variant.
Malformed strings keep their literal-type shape and lexical diagnostics.
A `FunctionType` contains the parameter `Tuple`, real `Arrow` token, and return
`Type`, with trivia retained between them. Missing return types produce diagnostics,
not empty placeholder nodes.
Skipped malformed input appears under `Error` nodes without losing tokens.
Recovered nodes can be incomplete or contain invalid grammar; their kinds do not
guarantee validity. Argument lists expose real opening and closing tokens through
the delimiter accessors; a missing closer returns `None`. Recovery preserves
later arguments where possible. Additional significant input after a type is an
error, not a second parsed type. Leading trivia attaches to the construct
consuming it; trivia before `<` stays with the segment, and trailing trivia
usually stays at the root or enclosing parsed group. No missing tokens or
empty placeholder nodes are synthesized.

Recursive nesting is limited to `MAX_TYPE_NESTING` (64 active constructs).
Generic argument lists, tuple/record interiors, definition bodies, and function
returns share the budget; flat unions, intersections, and paths do not consume it. Deeper input
receives an error and is retained without further recursive recognition. Names
and generic argument counts are not resolved or semantically checked.

## Record types

Records contain comma-separated `name: Type` properties and `..` markers.
`{}` is an empty closed record, and `{ .. }` requests an open record. Property
names are identifiers; values use the full type grammar, including declarations
and nested records. A trailing comma is allowed after any item, including `..`.

```rust
use phay_syntax::{cst::CstKind, lex, parse_type};

let cst = parse_type(lex("{ foo: SomeType, bar: type OtherType, .., }"));
assert!(cst.diagnostics().is_empty());
let ty = cst.node(cst.root()).unwrap().children()[0];
let record = cst.node(ty).unwrap().children()[0];
assert_eq!(cst.node(record).unwrap().kind(), CstKind::Record);
assert!(parse_type(lex("{ foo: A, .., bar: B, .. }")).diagnostics().is_empty());
```

Each `Record` wraps the original `Group(Brace)`. Its interior retains
`RecordProperty` nodes, `..` tokens, commas, and trivia in source order.
The syntax parser does not enforce marker placement or multiplicity, or reject
duplicate property names; those restrictions belong to later semantic analysis.

## Declarations inside types

Definitions, including bodyless `type Name`, are accepted wherever a type can
occur, not only in unions. This permits enum-like syntax without making the
syntax parser enforce where declarations are meaningful:

```rust
use phay_syntax::{lex, parse_type, parse_type_definition};

let cst = parse_type_definition(lex("type boolean = type true | type false"));
assert!(cst.diagnostics().is_empty());
assert!(parse_type(lex("Box<type bar>")).diagnostics().is_empty());
assert!(parse_type(lex("A | (type B = C) | D")).diagnostics().is_empty());
```

An explicit definition body consumes the whole following type, so
`A | type B = C | D` means `A | (type B = (C | D))`. Parenthesizing the definition
itself gives a different grouping: `A | (type B = C) | D` has three outer union
operands. Parentheses around only the body do not end the surrounding definition.
In a tuple, a comma also ends an explicit body: `(type B = C | D, E)` has two
elements, a definition with body `C | D`, followed by `E`.
The same body rule applies inside intersections: `A & type B = C | D` means
`A & (type B = (C | D))`, not `(A & (type B = C)) | D`.
Enum variant scoping and rejection of declarations in inappropriate contexts
belong to later compiler stages; this parser preserves their syntax for those
checks. Function-expression grammar is not implemented. Value declarations use
separate entry points and are not type atoms.

## Type annotations

`parse_type_annotation(lexed)` parses `[ TypeParameters ] Type`, without a leading
declaration `:`. The type can use any supported form, including functions, unions,
records, literals, and type definitions. For example:

```rust
use phay_syntax::{cst::CstKind, lex, parse_type_annotation};

let cst = parse_type_annotation(lex("<A, B> (List<A>, (A) -> B) -> List<B>"));
assert!(cst.diagnostics().is_empty());
let annotation = cst.node(cst.root()).unwrap().children()[0];
assert_eq!(cst.node(annotation).unwrap().kind(), CstKind::TypeAnnotation);
assert!(parse_type_annotation(lex("Int")).diagnostics().is_empty());
assert!(parse_type_annotation(lex("<> () -> Int")).diagnostics().is_empty());
assert!(parse_type_annotation(lex("<T,> (T) -> T")).diagnostics().is_empty());
assert!(!parse_type_annotation(lex("<T>")).diagnostics().is_empty());
```

Parameters use the same identifier-only lists as type definitions: empty lists
and trailing commas are valid; constraints are not supported. Duplicate names,
parameter binding, and polymorphism restrictions are deferred. The CST retains
an optional `TypeParameters` child followed by a full `Type`; recovery can omit
the type without synthesizing an empty node.

The parameter prefix belongs only to annotations, not the general type grammar.
Use this entry point, not `parse_type`, for `<T> (T) -> T`. Type-definition bodies
still consume complete types; to leave a subsequent `=` outside a definition
annotation, group the definition itself: `<T> (type Alias)`.

## Type definitions

`parse_type_definition(lexed)` parses `type Name [<Parameters>] [Tuple] [= Type]`,
optionally surrounded by parentheses. The body is optional, including for a standalone
definition. If `=` is present, a body is required. The parameter
list may be absent, empty (`<>`), or contain comma-separated identifier names.
Parameters are declarations, not types: `T` is allowed, but `module::T` and
`Box<T>` are not. A trailing comma after a name is allowed. The body uses the type
grammar described above, including unions, intersections, declarations, and its
shared depth limit.

The optional header tuple follows the parameters and precedes `=`. Its elements
are full types, not identifier-only declarations, and it may be empty. For
example, `type Foo<A, B>(Bar, type Baz)` has two generic parameters and a tuple
containing a reference and a declaration; `type Baz(Qux) = Corge` also has a body.
The parser records these forms without deciding the tuple suffix's meaning.

```rust
use phay_syntax::{cst::CstKind, lex, parse_type_definition};

let source = "type Pair<A, B> = Tuple<A, B>";
let cst = parse_type_definition(lex(source));
assert!(cst.diagnostics().is_empty());
let definition = cst.node(cst.root()).unwrap().children()[0];
assert_eq!(cst.node(definition).unwrap().kind(), CstKind::TypeDefinition);
assert_eq!(cst.source().slice(definition), Some(source));

assert!(parse_type_definition(lex("type Count = Int")).diagnostics().is_empty());
assert!(parse_type_definition(lex("type Unit<> = Core::Unit")).diagnostics().is_empty());
assert!(parse_type_definition(lex("(type tag)")).diagnostics().is_empty());
assert!(parse_type_definition(lex("(type tag,)")).diagnostics().is_empty());
assert!(parse_type_definition(lex("type Foo<A, B,>(Bar, type Baz,)")).diagnostics().is_empty());
assert!(parse_type_definition(lex("type Baz(Qux) = Corge")).diagnostics().is_empty());
let broken = parse_type_definition(lex("type Box<T,,> = T"));
assert_eq!(broken.diagnostics()[0].to_string(), "expected identifier");
```

Definitions have kind `TypeDefinition`, with an optional `TypeParameters` node
containing identifier tokens, an optional direct `Tuple` child for the header
suffix, and an optional `Type` node for the body. Parameter lists expose their real
delimiters through the same accessors as argument lists.
Malformed input remains in the CST, with local recovery and no synthetic tokens.
An incomplete parameter list can stop at a tuple or `=` so the suffix and body
are still parsed.
Extra significant input, including a second definition, is an error.
Use `parse_type` for a union or intersection of definitions or a multi-element
tuple. These are type expressions, not single definitions. Singleton wrappers
around definitions use the same `Tuple` nodes as all other tuples.

These are the definition's generic type parameters (the intended "forall"
parameters). The syntax parser does not bind references to them, reject
duplicates, or perform other semantic checks. An explicit empty list is preserved
rather than normalized to absence.

## Value declarations

`parse_definition(lexed)` and `parse_let_binding(lexed)` recognize identical
headers except for their keywords:

```text
Definition = "def" Identifier [ ":" TypeAnnotation ] "=" Expression
LetBinding = "let" Identifier [ ":" TypeAnnotation ] "=" Expression
```

They produce distinct `Definition` and `LetBinding` nodes. The keyword, name,
optional `TypeAnnotation`, real punctuation, and `Expression` are direct children,
with trivia retained in source order. Initializers use the opaque expression
stub described below: they require significant input, but consume the entire
remainder without validating expression grammar or separating later declarations.

```rust
use phay_syntax::{cst::CstKind, lex, parse_definition, parse_let_binding};

let cst = parse_definition(lex("def map: <A, B> (List<A>, (A) -> B) -> List<B> = implementation"));
assert!(cst.diagnostics().is_empty());
let definition = cst.node(cst.root()).unwrap().children()[0];
assert_eq!(cst.node(definition).unwrap().kind(), CstKind::Definition);
assert!(parse_let_binding(lex("let value = make(x)")).diagnostics().is_empty());
// Polymorphism restrictions belong to semantic analysis, not syntax parsing.
assert!(parse_let_binding(lex("let f: <T> (T) -> T = identity")).diagnostics().is_empty());
assert!(!parse_definition(lex("def value = /*missing*/")).diagnostics().is_empty());
assert!(parse_definition(lex("def x: (type Alias = A) = value")).diagnostics().is_empty());
assert!(!parse_definition(lex("def x: type Alias = value")).diagnostics().is_empty());
```

Annotations use full types. A type definition still consumes its own optional
`= Type` body, so `def x: type Alias = value` has an annotation but lacks the
declaration's `=` and initializer. Group the definition itself to make the
boundary explicit: `def x: (type Alias) = value`, or
`def x: (type Alias = A) = value`. The same rule applies to `let`.

Missing names, annotations, punctuation, and initializers produce diagnostics,
not synthetic tokens or empty nodes. Name recovery preserves `:` and `=`.
If `=` is missing, a nonempty remainder is retained as the initializer.
Tokens, original groups, spans, and lexical/grouping diagnostics remain available.
Neither parser performs binding, static resolution, lexical-visibility checks,
recursion checks, or polymorphism checks. Use `parse_type_definition`, not
`parse_definition`, for `type` declarations.

## Opaque expressions

`parse_expression(lexed)` groups input and wraps the whole source in one
`Expression` node, including leading and trailing trivia. Tokens, fixed groups,
source locations, and lexical/grouping diagnostics remain unchanged.
Empty or trivia-only input produces an `expected expression` diagnostic at EOF
without an expression node. Invalid tokens and incomplete groups count as
significant input and retain their existing diagnostics.

```rust
use phay_syntax::{cst::CstKind, lex, parse_expression};

let source = " /*lead*/ f(x, [y]) //tail\n";
let cst = parse_expression(lex(source));
let expression = cst.node(cst.root()).unwrap().children()[0];
assert_eq!(cst.node(expression).unwrap().kind(), CstKind::Expression);
assert_eq!(cst.source().slice(expression), Some(source));
assert!(!parse_expression(lex(" /*only trivia*/ ")).diagnostics().is_empty());
// These are retained without expression-grammar checks or declaration separation.
assert!(parse_expression(lex("| = ->")).diagnostics().is_empty());
assert!(parse_expression(lex("def a = x\nlet b = y")).diagnostics().is_empty());
```

This is a storage stub, not an expression grammar parser. An empty diagnostic list
does not establish expression validity. It does not interpret names, operators,
calls, or literals, and does not stop at newlines or apparent declarations.

## Inspecting a tree

Use `Cst::tree(id)` with `{}` formatting to inspect nesting and token text:

```rust
use phay_syntax::{group, lex};

let cst = group(lex("(A, B)"));
println!("{}", cst.tree(cst.root()).unwrap());
```

```text
Root
  Group(Parenthesis)
    OpenParen "("
    Identifier "A"
    Comma ","
    Trivia " "
    Identifier "B"
    CloseParen ")"
```

Pass a node or token ID to inspect only that part, with indentation starting at
zero. Token text is quoted and escaped, including line endings in trivia.
Incomplete groups, argument lists, and parameter lists are marked
`(missing closer)`; invalid input and stray closing tokens remain visible.
The view does not print IDs,
spans, or diagnostics. Formatting traverses iteratively and streams output;
`.to_string()` collects it when needed. Ordinary `Debug` output remains compact
and does not expand the tree.

## Diagnostics and recovery

`Lexed::diagnostics()` reports lexical errors; `Cst::diagnostics()` includes
those errors and any delimiter or grammar errors from its construction stages.
Each diagnostic has a structured kind and a *primary span*: the main location to
highlight. Missing lexical terminators and fixed-group closers use an empty span
at recovery or EOF and also identify their opener. Grammar expectations highlight
the next token, a group's opener, or a zero-width insertion position at a boundary.

CST diagnostics are ordered by the start of that primary span, not the opener.
For `) @`, the unexpected `)` comes before the unrecognized `@`, even though
different stages detect them. At a shared position, lexical errors come first,
then grouping errors, then grammar errors. Each stage retains its emission order;
missing-closer errors follow from innermost construct outward. No errors are
removed when combining stages.

Invalid characters do not stop scanning. Unsupported escapes remain inside
their string token. An unterminated string stops before the line ending so the
following line can still be tokenized. A dangling backslash produces only the
unterminated-string error, rather than a second error for the same omission.
Unterminated block comments consume through EOF and produce one error even
when nested. All malformed text remains available in tokens and the original
source.

Displaying a diagnostic produces a short message. Source excerpts, line/column
conversion, and terminal or editor rendering are not provided.

## Further reading

- [DETAILS.md](DETAILS.md): component boundaries and design direction.
- [Implementation notes](../../IMPLEMENTATION.md): unfinished work.
- API documentation: run `cargo doc -p phay-syntax --open` from the workspace root.

## License

Licensed under either the [MIT License](../../LICENSE-MIT) or the
[Apache License, Version 2.0](../../LICENSE-APACHE), at your option.
