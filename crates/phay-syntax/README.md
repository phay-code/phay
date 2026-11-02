# phay-syntax

The syntax front end for phay. The crate defines tokens, vocabulary tables,
source-location storage, and a tokenizer output container. Tokenization and
parsing are not implemented yet.

Tokens distinguish fixed symbols and keywords from identifiers, literals,
trivia, and invalid input. String payloads retain exact source spelling rather
than decoded or numeric values. Vocabulary tables live outside the lexer;
operators are ordered longest-first and keywords alphabetically, with unit tests
enforcing those conventions.

`phay_syntax::source::Source` owns immutable source text and an append-only table
of UTF-8 byte spans. Each allocation returns a `CstId` local to that source.
The `Lexed` container exposes source-ordered tokens and their locations without
allowing token reordering. It has no public constructor yet; the planned
tokenizer will populate it.

The planned front end uses a hand-written tokenizer and recursive descent
parsers. It will preserve all source text, including whitespace, comments, and
malformed input, in a concrete syntax tree (CST). A later compiler stage will
perform name resolution, type inference, and semantic validation.

This crate does not depend on `phay-typing` or a lexer/parser library.

## Further reading

- [DETAILS.md](DETAILS.md): component boundaries and design direction.
- [Implementation notes](../../IMPLEMENTATION.md): unfinished work.

## License

Licensed under either the [MIT License](../../LICENSE-MIT) or the
[Apache License, Version 2.0](../../LICENSE-APACHE), at your option.
