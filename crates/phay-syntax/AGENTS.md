# phay-syntax

The phay syntax front end. Lossless tokenization and source-span storage are
implemented; lexical diagnostics and grammar parsing are not.

## Module map

The token and source modules are public. `lex` and `Lexed` are re-exported from
the private lexer module; diagnostics remain a private placeholder.

| Module | Responsibility |
| --- | --- |
| `src/token.rs` | Token definitions and static keyword/operator tables. |
| `src/source.rs` | Immutable source text, UTF-8 byte spans, and append-only CST ID allocation. |
| `src/diagnostic.rs` | Structured diagnostics, independent of rendering. |
| `src/lexer.rs` | Hand-written scanning, source-preserving token boundaries, and `Lexed` storage. |

## Maintenance boundaries

- Keep this crate specific to phay syntax. Do not add name resolution, type
  checking, semantic validation, or a dependency on `phay-typing`.
- Keep vocabulary tables outside the scanning implementation.
- Add fixed token variants and spelling entries in `src/token.rs`. Keep
  operators longest-first and keywords alphabetical; preserve table invariant
  tests and update the exhaustive test category match for new variants.
- Preserve exact source text, including trivia and malformed input. Every scan
  must advance across complete characters and emit a nonempty token span.
- Recognize comments before `/`, retain line endings outside line comments and
  unterminated strings, and track block-comment nesting iteratively.
- Keep source text and allocated spans immutable. IDs are source-local indices,
  not stable identities across reparses; foreign IDs are not detected.
- Keep the first span-table entries aligned with the token vector. Future node
  allocations append after token spans; do not reorder tokens while IDs are used.
- Follow the workspace rules for inline unit tests and module directories.
- Keep implemented capabilities distinct from planned work in documentation.

## Documentation and verification

- [README.md](README.md): scope and current capabilities.
- [DETAILS.md](DETAILS.md): design rationale and component boundaries.
- [Implementation notes](../../IMPLEMENTATION.md): unfinished work.
- [Documentation guidelines](../../DOC-GUIDELINES.md): audience and style.

From the workspace root, run `cargo test`, `cargo fmt --check`, and
`cargo clippy --all-targets`. For documentation changes, also run
`RUSTDOCFLAGS='-D warnings' cargo doc --no-deps --document-private-items`.
