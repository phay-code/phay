# Syntax front-end design

`phay-syntax` currently contains only a crate and module scaffold. The design
below describes the intended boundaries, not implemented capabilities. See
the [implementation notes](../../IMPLEMENTATION.md) for unfinished work.

## Boundaries

The front end will recognize source syntax without resolving names, checking
types, or performing semantic validation. It will remain independent of
`phay-typing`; a later compiler crate will consume both libraries.

The tokenizer and recursive descent parsers will be hand-written and specific
to phay, rather than a configurable parsing library. Static keyword and
operator tables will live outside the scanning implementation so vocabulary
changes do not require changes to scanning control flow.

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
