# phay-syntax

Lossless tokenization and recovering delimiter grouping for phay. Call
`phay_syntax::lex` with a source string to obtain tokens, source locations, and
lexical diagnostics, then `group` to build a concrete syntax tree (CST).
Every source byte is preserved, including whitespace, comments, and malformed
input. Both stages are hand-written and specific to phay.

Lexical and delimiter errors are reported without discarding tokens. Grammar
parsing is not implemented yet; grouping alone does not establish that a program
is valid.

This crate does not depend on `phay-typing` or a lexer/parser library.

## Example

Tokenize a type definition, locate its name without resolving it, and reconstruct
the source, including its comment and line ending:

```rust
use phay_syntax::{lex, token::Token};

let lexed = lex("type Count = Int // values\n");
assert_eq!(lexed.tokens()[0], Token::Type);
let name = lexed.token_id(2).unwrap();
assert_eq!(lexed.source().slice(name), Some("Count"));
assert!(lexed.diagnostics().is_empty());

let reconstructed: String = (0..lexed.tokens().len())
    .map(|index| lexed.source().slice(lexed.token_id(index).unwrap()).unwrap())
    .collect();
assert_eq!(reconstructed, "type Count = Int // values\n");
```

## Lexical rules

The initial fixed vocabulary is:

- Keyword: `type`. A longer identifier such as `type_name` is not a keyword.
- Symbols: `/`, `!`, `&`, `|`, `,`, `(`, `)`, `{`, `}`, `[`, `]`, `=`, `<`, `>`.

Identifiers use `[A-Za-z_][A-Za-z0-9_]*`. Integers contain ASCII digits;
decimals require digits on both sides of the dot. Signs, exponents, separators,
suffixes, and base prefixes are not recognized as part of a numeric literal.
For example, `12e3` becomes an integer and an identifier, not a lexical error.

Strings and comments accept UTF-8 text, and block comments nest. Literal values
are not decoded or converted to numbers. Strings retain their quotes and escape
spellings. Supported escapes are `\"`, `\\`, `\n`, `\r`, `\t`, and `\0`; Unicode
escape syntax is not supported. Strings stop before physical CR/LF line endings,
including after a backslash; line-continuation syntax is unsupported.

Trivia tokens retain individual `//` and `/* ... */` comments and runs of ASCII
whitespace: space, tab, CR, LF, vertical tab, and form feed. A line comment does
not include its terminating line ending.

Parentheses, braces, and brackets remain flat tokens even when unmatched or
mismatched. Delimiter text inside strings and comments is not emitted separately.
`token::Delimiter` and the fixed `token::DELIMITERS` table define these three
pairs for grouping. `<` and `>` remain operators, not automatic groups.

Vocabulary tables live outside the lexer. Operators are ordered longest-first
and keywords alphabetically; unit tests enforce those conventions.

## Source locations

`Lexed` owns the original source and exposes tokens in source order. Each token
has a `CstId` that locates its half-open UTF-8 byte span in a separate table.
Keep IDs with their owning result: IDs from different sources are not
interchangeable, and reparsing does not preserve their meaning.

Tokens and original source text are read-only. Empty input has no tokens, and
no EOF token is emitted. `Lexed::into_parts` transfers the source, tokens, and
diagnostics to later processing without cloning them.

The `cst` module provides read-only concrete syntax trees: a root, delimiter
groups, and source-ordered child IDs. `group` retains the original source, token
IDs, spans, and lexical diagnostics, appending new IDs for nodes.

## Delimiter grouping

`group(lexed)` always returns a `Cst`. Parentheses, brackets, and braces become
groups, including all intervening trivia and invalid tokens.
The root covers the whole source, even for empty input. Construction and tree
destruction do not recurse through nesting.

```rust
use phay_syntax::{cst::CstKind, group, lex, token::Delimiter};

let tree = group(lex("(Int | [Bool])"));
let parens = tree.node(tree.root()).unwrap().children()[0];
assert_eq!(tree.node(parens).unwrap().kind(), CstKind::Group(Delimiter::Parenthesis));
assert_eq!(tree.source().slice(parens), Some("(Int | [Bool])"));
```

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
Pass the root for the whole source, a group for its subtree, or a token to yield
that token once. Delimiters, trivia, and invalid input remain leaves; missing
closers contribute nothing. An empty root has no leaves. Out-of-range starting
IDs return `None`; as with other lookups, foreign IDs with valid indices are not
detected.

```rust
use phay_syntax::{group, lex};

let tree = group(lex(" (Int | [Bool]) tail"));
let parens = tree.node(tree.root()).unwrap().children()[1];
let text: String = tree.leaves(parens).unwrap()
    .map(|id| tree.source().slice(id).unwrap())
    .collect();
assert_eq!(text, "(Int | [Bool])");
```

Unlike the whole-source `Cst::tokens()` slice, traversal can select one subtree.
It is lazy and uses a stack rather than recursive calls, so auxiliary memory
depends on nesting depth, not the number of siblings.

## Diagnostics and recovery

`Lexed::diagnostics()` returns structured errors for unrecognized characters,
unsupported string escapes, unterminated strings, and unterminated block
comments. Each error has a primary byte span; unterminated constructs also
identify their opening delimiter. Displaying an error produces a short message.
Source excerpts, line/column conversion, and terminal or editor rendering are
not provided.

`Cst::diagnostics()` also includes unexpected-closing and missing-closing
delimiter errors from grouping. A stray closer's primary span covers its token.
A missing closer uses a zero-width primary span at recovery or EOF and refers
to its opener. Diagnostics are ordered by the starting byte of their primary
span, not their related opener. At the same position, lexical errors come first;
grouping errors retain recovery order, innermost first when groups finish
together. Lexical error data and relative order are preserved.

Invalid characters do not stop scanning. Unsupported escapes remain inside
their string token. An unterminated string stops before the line ending so the
following line can still be tokenized. A dangling backslash produces only the
unterminated-string error, rather than a second error for the same omission.
Unterminated block comments consume through EOF and produce one error even
when nested. All malformed text remains available in tokens and the original
source.

Planned recursive descent parsers will add grammar structure to the CST,
preserving source details during error recovery. A later compiler stage will
perform name resolution, type inference, and semantic validation.

## Further reading

- [DETAILS.md](DETAILS.md): component boundaries and design direction.
- [Implementation notes](../../IMPLEMENTATION.md): unfinished work.
- API documentation: run `cargo doc -p phay-syntax --open` from the workspace root.

## License

Licensed under either the [MIT License](../../LICENSE-MIT) or the
[Apache License, Version 2.0](../../LICENSE-APACHE), at your option.
