# phay-syntax

Tokenization and delimiter grouping with error recovery for phay. Use `lex` to
obtain tokens, source locations, and lexical errors, then `group` to organize
parentheses, brackets, and braces into a concrete syntax tree (CST). Tokens are
the tree's leaves; groups contain those leaves and any nested groups.

The representation is lossless: it preserves every source byte, including
whitespace, comments, and malformed input. Errors are reported separately,
without discarding tokens. Grammar parsing has no public entry point yet, so a
tree without errors does not establish that a program is valid.

This crate does not resolve names, check types, or perform semantic validation.
It is independent of `phay-typing` and uses no lexer/parser library.

## Example

Tokenize and group a type definition, inspect its name token without resolving
it, and reconstruct the source from the tree's leaves:

```rust
use phay_syntax::{group, lex, token::Token};

let source = "type Count = (Int | [Bool]) // values\n";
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

- Keyword: `type`. A longer identifier such as `type_name` is not a keyword.
- Symbols: `::`, `/`, `!`, `&`, `|`, `,`, `(`, `)`, `{`, `}`, `[`, `]`, `=`, `<`, `>`.

`::` is one token; a lone `:` is unrecognized input. Recognizing a separator
does not parse or validate a path.

Identifiers use `[A-Za-z_][A-Za-z0-9_]*`. Integers contain ASCII digits;
decimals require digits on both sides of the dot. Signs, exponents, separators,
suffixes, and base prefixes are not recognized as part of a numeric literal.
For example, `12e3` becomes an integer and an identifier, not a lexical error.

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

`Cst` retains the source, tokens, and errors after grouping. `Cst::node(id)` and
`Cst::token(id)` distinguish group/root nodes from token leaves. Use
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
Pass the root ID for the whole source, a group ID for its subtree, or a token ID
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

Pass a group or token ID to inspect only that part, with indentation starting at
zero. Token text is quoted and escaped, including line endings in trivia.
Incomplete groups are marked `(missing closer)`; invalid input and stray closing
tokens remain visible. The view does not print IDs, spans, or diagnostics.
Formatting traverses iteratively and streams output; `.to_string()` collects it
when needed. Ordinary `Debug` output remains compact and does not expand the tree.

## Diagnostics and recovery

`Lexed::diagnostics()` reports lexical errors; `Cst::diagnostics()` includes
those errors and any delimiter errors. Each diagnostic has a structured kind
and a *primary span*: the main location to highlight. Missing terminators use
an empty span at the recovery position or EOF and also identify their opener.

CST diagnostics are ordered by the start of that primary span, not the opener.
For `) @`, the unexpected `)` comes before the unrecognized `@`, even though
different stages detect them. At a shared position, lexical errors come first;
missing-closer errors follow from innermost group outward. No errors are removed
when combining the two stages.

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
