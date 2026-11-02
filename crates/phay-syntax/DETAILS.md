# Syntax front-end design

`phay-syntax` defines tokens, static vocabulary tables, source-span storage, and
the `Lexed` output container. Scanning, diagnostics, and parsing remain
unimplemented. See the
[implementation notes](../../IMPLEMENTATION.md) for unfinished work.

## Boundaries

The front end will recognize source syntax without resolving names, checking
types, or performing semantic validation. It will remain independent of
`phay-typing`; a later compiler crate will consume both libraries.

The tokenizer and recursive descent parsers will be hand-written and specific
to phay, rather than a configurable parsing library.

## Token vocabulary

`token::Token` represents a token without its source location. Fixed symbols
and keywords have dedicated variants. Identifiers, literals, trivia, and invalid
input carry their original spelling as strings. Construction does not validate
spelling: a recognizable malformed literal or comment can keep its category
while a separate diagnostic reports the error.

`token::OPERATORS` and `token::KEYWORDS` hold spelling-to-token entries outside
the scanning implementation. Adding a fixed token requires an enum variant and
a table entry, not a change to scanning control flow. The operator table is
longest-first so the planned scanner can take the first match without sorting
at runtime. Keyword lookup will follow scanning of a complete identifier.
Unit tests enforce table ordering, unique spellings and variants, and separation
of operator and keyword categories.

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
token. The container has no public constructor until scanning is implemented.
Tests assemble tokens and spans directly to check the representation, not lexer
behavior.

Read-only access preserves token order. A future parser can consume `Lexed`
into its source and token vector, retain each token's ID in a CST leaf, and
allocate node spans after the token spans without renumbering anything.

Delimiter grouping will be separate from lexical recognition. Later grammar
parsers will use groups as recovery boundaries so malformed group contents do
not consume source outside the group.
