# phay-syntax

Lossless tokenization, delimiter grouping, and type/declaration parsing for phay.
Use `lex` to obtain tokens, source locations, and lexical errors, then `group` to
organize parentheses, brackets, and braces into a concrete syntax tree (CST).
Tokens are the tree's leaves; groups contain those leaves and any nested groups.

The representation is lossless: it preserves every source byte, including
whitespace and comments (trivia) as well as malformed input. Errors are reported
separately, without discarding tokens. Use `parse_type`, `parse_type_definition`, or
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

## Further reading

- [DETAILS.md](DETAILS.md): component boundaries and design direction.
- [Implementation notes](../../IMPLEMENTATION.md): unfinished work.
- [`lex` Rustdoc](src/lexer.rs): lexical rules and recovery.
- [`token`](src/token.rs): token representations and fixed vocabulary.
- [`group` Rustdoc](src/cst/group.rs): delimiter grouping and recovery.
- [`parse_type`, `parse_type_definition`, and `parse_type_annotation` Rustdoc](src/parser/mod.rs):
  supported type forms, definition bodies and parameters, and annotation boundaries.
- [`Cst` Rustdoc](src/cst/mod.rs): tree structure, traversal, reconstruction, and rendering.
- [`source`](src/source.rs) and [`diagnostic`](src/diagnostic.rs): locations, identities, and errors.
- API documentation: run `cargo doc -p phay-syntax --open` from the workspace root.

## License

Licensed under either the [MIT License](../../LICENSE-MIT) or the
[Apache License, Version 2.0](../../LICENSE-APACHE), at your option.
