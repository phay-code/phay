# phay-syntax

Lossless tokenization for phay. The hand-written tokenizer recognizes symbols,
keywords, ASCII identifiers, string and numeric literals, whitespace, and
comments. Every source byte is preserved, including malformed input.

Lexical diagnostics, delimiter grouping, and grammar parsing are not implemented
yet. Tokenization alone does not establish that input is valid.

Tokens distinguish fixed symbols and keywords from identifiers, literals,
trivia, and invalid input. String payloads retain exact source spelling rather
than decoded or numeric values. Vocabulary tables live outside the lexer;
operators are ordered longest-first and keywords alphabetically, with unit tests
enforcing those conventions.

`phay_syntax::source::Source` owns immutable source text and an append-only table
of UTF-8 byte spans. Each allocation returns a `CstId` local to that source.
The `Lexed` container returned by `lex` exposes source-ordered tokens and their
locations without allowing token reordering.

## Example

Locate a type name in the original source without resolving it:

```rust
use phay_syntax::{lex, token::Token};

let lexed = lex("type Count = Int // values\n");
assert_eq!(lexed.tokens()[0], Token::Type);
let name = lexed.token_id(2).unwrap();
assert_eq!(lexed.source().slice(name), Some("Count"));
```

Strings and comments accept UTF-8 text, and block comments nest. Literal values
are not decoded. Strings stop before physical CR/LF line endings, including
after a backslash; line-continuation syntax is unsupported. Unsupported escape
spellings are retained but not yet diagnosed. Integers contain ASCII digits;
decimals require digits on both sides of the dot. Other numeric forms are not
recognized as single literals.

Planned recursive descent parsers will organize tokens in a concrete syntax
tree (CST), preserving source details during error recovery. A later compiler
stage will perform name resolution, type inference, and semantic validation.

This crate does not depend on `phay-typing` or a lexer/parser library.

## Further reading

- [DETAILS.md](DETAILS.md): component boundaries and design direction.
- [Implementation notes](../../IMPLEMENTATION.md): unfinished work.

## License

Licensed under either the [MIT License](../../LICENSE-MIT) or the
[Apache License, Version 2.0](../../LICENSE-APACHE), at your option.
