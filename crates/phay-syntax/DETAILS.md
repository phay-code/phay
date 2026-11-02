# Syntax front-end design

`phay-syntax` defines tokens and static vocabulary tables. Scanning, source-span
storage, diagnostics, and parsing remain unimplemented. See the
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

Source spans will use UTF-8 byte ranges and live in a side table indexed by
identities local to one parse result. Keeping locations separate from tree
nodes supports compact tree representations and readable debug output.

Delimiter grouping will be separate from lexical recognition. Later grammar
parsers will use groups as recovery boundaries so malformed group contents do
not consume source outside the group.
