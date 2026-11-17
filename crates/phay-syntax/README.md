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

## Further reading

- [DETAILS.md](DETAILS.md): component boundaries and design direction.
- [Implementation notes](../../IMPLEMENTATION.md): unfinished work.
- [`lex` Rustdoc](src/lexer.rs): lexical rules and recovery.
- [`token`](src/token.rs): token representations and fixed vocabulary.
- [`group` Rustdoc](src/cst/group.rs): delimiter grouping and recovery.
- [`parse_type`, `parse_type_definition`, and `parse_type_annotation` Rustdoc](src/parser/mod.rs):
  supported type forms, definition bodies and parameters, and annotation boundaries.
- [`parse_expression`, `parse_definition`, and `parse_let_binding` Rustdoc](src/parser/mod.rs):
  opaque expression storage, value-declaration headers, initializer boundaries, and recovery.
- [`Cst` Rustdoc](src/cst/mod.rs): tree structure, traversal, reconstruction, and rendering.
- [`source`](src/source.rs) and [`diagnostic`](src/diagnostic.rs): locations, identities, and errors.
- API documentation: run `cargo doc -p phay-syntax --open` from the workspace root.

## License

Licensed under either the [MIT License](../../LICENSE-MIT) or the
[Apache License, Version 2.0](../../LICENSE-APACHE), at your option.
