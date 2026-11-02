# phay-syntax

The phay syntax front end. The token enum and vocabulary tables are implemented;
tokenization and parsing are not.

## Module map

The token module is public; the other modules are private placeholders.

| Module | Responsibility |
| --- | --- |
| `src/token.rs` | Token definitions and static keyword/operator tables. |
| `src/source.rs` | Source spans, CST identities, and their allocation table. |
| `src/diagnostic.rs` | Structured diagnostics, independent of rendering. |
| `src/lexer.rs` | Hand-written scanning and lexical recovery. |

## Maintenance boundaries

- Keep this crate specific to phay syntax. Do not add name resolution, type
  checking, semantic validation, or a dependency on `phay-typing`.
- Keep vocabulary tables outside the scanning implementation.
- Add fixed token variants and spelling entries in `src/token.rs`. Keep
  operators longest-first and keywords alphabetical; preserve table invariant
  tests and update the exhaustive test category match for new variants.
- Preserve exact source text, including trivia and malformed input, when
  implementing tokens and recovery.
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
