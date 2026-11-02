# Syntax front-end design

`phay-syntax` implements lossless token scanning, static vocabulary tables, and
source-span storage. Lexical diagnostics and parsing remain unimplemented. See the
[implementation notes](../../IMPLEMENTATION.md) for unfinished work.

## Boundaries

The front end will recognize source syntax without resolving names, checking
types, or performing semantic validation. It will remain independent of
`phay-typing`; a later compiler crate will consume both libraries.

The tokenizer is hand-written and specific to phay, rather than a configurable
parsing library. Planned recursive descent parsers will follow the same approach.

## Token vocabulary

`token::Token` represents a token without its source location. Fixed symbols
and keywords have dedicated variants. Identifiers, literals, trivia, and invalid
input carry their original spelling as strings. Construction does not validate
spelling: a recognizable malformed literal or comment keeps its category.
Planned diagnostics will report errors separately without discarding that text.

`token::OPERATORS` and `token::KEYWORDS` hold spelling-to-token entries outside
the scanning implementation. Adding a fixed token requires an enum variant and
a table entry, not a change to scanning control flow. The operator table is
longest-first so the scanner takes the first match without sorting at runtime.
Keyword lookup follows scanning of a complete identifier.
Unit tests enforce table ordering, unique spellings and variants, and separation
of operator and keyword categories.

## Scanning

`lex` owns a scan over an immutable UTF-8 source buffer. Its cursor always lies
on a character boundary. Each scan advances before emitting a token and
allocates exactly one span, keeping token indices aligned with their IDs.

Comment openers take priority over `/`. Line comments exclude the terminating
CR or LF, leaving line endings to whitespace scanning. Block comments track
nesting with an iterative depth counter, not recursive calls. Whitespace runs
and individual comments remain separate trivia tokens. Whitespace comprises
space, tab, CR, LF, vertical tab, and form feed.

Identifiers use ASCII letters and underscores, with ASCII digits allowed after
the first character. Numbers scan ASCII digits and optionally a dot followed by
at least one digit. Signs, exponents, separators, suffixes, and base prefixes
are not absorbed into a number. This is lexical classification, not validation
of a larger construct: `12e3` becomes an integer and an identifier.

Strings retain their quotes and escape spellings. A backslash consumes the next
character as string content, except for physical CR/LF line endings, preventing
escaped quotes from ending the token. A string ends at a closing quote, a line
ending, or EOF; line endings remain unconsumed even after a backslash. Escape
validation is not implemented yet. Unterminated block comments consume through
EOF. Other unrecognized input becomes one invalid token per Unicode scalar.
These boundaries preserve source and progress without claiming lexical validity;
structured diagnostics will be added separately.

## Source preservation

A lossless representation retains enough information to reconstruct the
original source exactly. Whitespace, comments, literal spellings, and malformed
input must therefore remain represented, even when diagnostics report errors.

`source::Source` owns immutable source text and an append-only span table.
`Span` describes a half-open UTF-8 byte range; allocation rejects reversed or
out-of-bounds ranges and endpoints inside a character. Empty spans are valid at
character boundaries, including EOF, for future missing-token locations.

Each allocation returns a dense, monotonically increasing `CstId`. Repeated or
overlapping spans get distinct IDs, allowing separate syntax nodes to cover
the same text. IDs are local to the owning source; foreign IDs are not detected,
and reparsing does not preserve identity. Keeping locations separate from tree
nodes supports compact tree representations and readable debug output.

`Lexed` owns a `Source` and a token vector. Its storage contract pairs token
index `i` with span-table ID `i`, with nonempty token spans covering all source
bytes contiguously. Empty input has no tokens, rather than a synthetic EOF
token. `lex` constructs the container without discarding malformed input.

Read-only access preserves token order. A future parser can consume `Lexed`
into its source and token vector, retain each token's ID in a CST leaf, and
allocate node spans after the token spans without renumbering anything.

Delimiter grouping will be separate from lexical recognition. Later grammar
parsers will use groups as recovery boundaries so malformed group contents do
not consume source outside the group.
