# phay-syntax

Lossless syntax processing for phay compilers and language tools.

This crate turns UTF-8 source into tokens and concrete syntax trees (CSTs).
Trees preserve every source byte, including whitespace, comments, and malformed
input. Errors are reported separately so callers can inspect incomplete input.

## Capabilities

- **Tokenize and group:** use `lex` for a flat token stream, or pass its result
  to `group` to organize parentheses, brackets, and braces into a tree.
- **Parse source files:** use `parse_source_file` for lists of type definitions,
  `def`/`let` declarations, in-source modules, rulesets, keyword-only axiom
  items, and expressions. Blocks, module bodies, and ruleset bodies use the same
  list grammar.
- **Parse types:** recognize individual types, type definitions, and annotations.
  Type arguments and parameter lists use square brackets, as in `Box[Int]`
  and `type Box[T] = T`.
  Supported forms include type references, unions, intersections, tuples,
  record types, function types such as `T -> T`, and singleton types for
  strings and numbers.
- **Parse values:** recognize literals, names such as `pkg::make[T]`, grouping,
  tuples, records, blocks, function expressions such as `x -> x`,
  projection/call chains, unary negation, and binary operators.
  Parse standalone expressions and `def`/`let` declarations, each with an
  optional semicolon.
- **Parse patterns:** use names, wildcards, grouping, tuples, and records in
  declarations and function parameter lists, or parse them in isolation with
  `parse_pattern`.
- **Inspect source:** read tree structure, source locations, and structured
  diagnostics; reconstruct source from token leaves or format a tree view.

## Example

Parse a type definition and reconstruct its source, including the comment:

```rust
use phay_syntax::{lex, parse_type_definition};

let source = "type Count = Int // values\n";
let tree = parse_type_definition(lex(source));
assert!(tree.diagnostics().is_empty());
let reconstructed: String = tree.leaves(tree.root()).unwrap()
    .map(|id| tree.source().slice(id).unwrap())
    .collect();
assert_eq!(reconstructed, source); // Includes the comment and line ending.
```

## Limits

- Expressions, including value initializers, do not support unary `+`,
  logical `!`, or bitwise operators.
- The parser does not resolve names, validate semantics, or evaluate expressions.
  This crate is specific to phay syntax and independent of `phay-typing`.
- Recursive types have a separate limit from patterns and expressions,
  including function and block bodies;
  see `MAX_TYPE_NESTING` and `MAX_EXPRESSION_NESTING` for recovery behavior.
- Diagnostics provide source spans and short messages, not source excerpts,
  line/column conversion, or terminal/editor rendering.

## Further reading

- API reference: [`lex`](src/lexer/mod.rs), [`group`](src/cst/group/mod.rs),
  [parsing entry points](src/parser/mod.rs), and [`Cst`](src/cst/mod.rs)
  document supported syntax, recovery, and tree access. Run
  `cargo doc -p phay-syntax --open` from the workspace root for rendered Rustdoc.
- [DETAILS.md](DETAILS.md): architecture, representations, and algorithm choices.
- [Implementation notes](../../IMPLEMENTATION.md): unfinished work, limitations,
  and investigations.

## License

Licensed under either the [MIT License](../../LICENSE-MIT) or the
[Apache License, Version 2.0](../../LICENSE-APACHE), at your option.
