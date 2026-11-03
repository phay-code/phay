# Syntax front-end design

`phay-syntax` implements lossless token scanning, static vocabulary tables,
source locations, structured diagnostics, and recovering delimiter grouping
into concrete syntax trees (CSTs). Start with the [README](README.md) for supported
syntax and usage examples. Rustdoc defines
precise API contracts; the [implementation notes](../../IMPLEMENTATION.md)
describe unfinished work.

## Boundaries

This crate recognizes source tokens without resolving names, checking types,
or performing semantic validation. It is independent of `phay-typing`; a later
compiler crate will consume both libraries. Grammar parsing remains planned work.

The tokenizer is hand-written and specific to phay, rather than a configurable
parsing library. Planned recursive descent parsers will follow the same approach.

## Token vocabulary

`token::Token` represents a token without its source location. Fixed symbols
and keywords have dedicated variants. Identifiers, literals, trivia, and invalid
input carry their original spelling as strings. Construction does not validate
spelling: a recognizable malformed literal or comment keeps its category.
Diagnostics report errors separately without discarding that text.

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
ending, or EOF; line endings remain unconsumed even after a backslash. Supported
escapes are `\"`, `\\`, `\n`, `\r`, `\t`, and `\0`; checking them does not decode
the literal. Unterminated block comments consume through EOF. Other unrecognized
input becomes one invalid token per Unicode scalar.

## Diagnostics and recovery

`diagnostic::Diagnostic` stores a structured kind and primary byte span.
Unrecognized-character spans cover one complete scalar, and unsupported-escape
spans cover the backslash and following scalar inside the string token. An
unterminated construct uses a zero-width primary span at the line ending or EOF
and carries its opening-delimiter span for a related label. A nested block
comment reports only once, referring to its outermost opener.

The scanner records errors in scan order and always retains malformed source.
Unsupported escapes do not end the string. A dangling backslash at a line ending
or EOF reports only the missing closing quote, avoiding a duplicate escape error
for the same omission. Earlier unsupported escapes remain independently useful
errors even if the string also lacks a closing quote.

Diagnostic spans are stored directly in the separate diagnostic vector, not
allocated in the syntax span table: they describe positions and subranges, not
syntax identities. Reporting errors therefore cannot disturb the correspondence
between token indices and IDs. `Lexed::into_parts` transfers diagnostics along
with source and tokens so a later parser can retain lexical errors.

`Display` supplies a short message and escapes control characters. It does not
render source snippets, line/column positions, or terminal/editor annotations.
Those presentation concerns are separate from scanning and recovery.

The grouper emits unexpected-closing and missing-closing delimiter errors. Both
carry the delimiter kind; a missing closer also records its opening-token span.
The primary span covers a stray closer or marks a zero-width insertion point for
a missing closer. Diagnostics are ordered by primary span start byte, not the
related opener. At a shared position, lexical errors come first, and grouping
errors retain recovery order, innermost first when groups finish together.
Lexical error data and relative order are preserved; no errors are deduplicated.

Scanning and grouping each emit errors at nondecreasing primary positions.
`merge_diagnostics` combines these streams with a stable linear merge rather
than sorting the result. Consuming both vectors keeps diagnostic data intact
without allocating syntax IDs. When either stream is empty, the other vector
is reused.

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

`Lexed` owns a `Source`, a token vector, and a separate diagnostic vector. Its
storage contract pairs token index `i` with span-table ID `i`, with nonempty
token spans covering all source bytes contiguously. Empty input has no tokens,
rather than a synthetic EOF token. `lex` constructs the container without
discarding malformed input.

Read-only access preserves token order. Grouping consumes `Lexed`
into its source, tokens, and lexical diagnostics. Original token IDs identify
CST leaves, and node spans are allocated after token spans without renumbering.

## CST storage

`cst::Cst` owns source, tokens, diagnostics, and a vector of nodes. This vector
is an arena: nodes refer to children by `CstId` instead of owning nested nodes.
Dropping a tree therefore does not recurse through its nesting. Tree debug output
shows the root ID and counts; node debug output shows kind and child IDs without
expanding descendants or spans.

`CstKind` distinguishes the root from a delimiter group. The root covers all
source text, including trivia and empty input. A group's opening delimiter is
its first child. A present closing delimiter is its last child and is also
referenced by completion metadata, not duplicated as a second leaf. An absent
closer is represented by `None` and contributes no synthetic token or text.

Token IDs keep their original positions. Node arena index `i` corresponds to
span-table ID `tokens.len() + i`, so each node allocation must append exactly one
span. Token and node lookup methods check their respective index ranges.
Node fields and arena writes are private: children must form one acyclic tree
with each original token and node reachable exactly once. Read-only access
prevents callers from reordering tokens or introducing invalid references.

`group` constructs trees even from unbalanced input. `Cst::leaves(id)` follows
child references to yield token IDs for a whole tree, group, or single token.
Concatenating their source slices reconstructs exactly that subtree's text,
including trivia and malformed input, without synthesizing missing closers.

## Group construction

`cst/group.rs` makes one iterative pass with a stack of open groups. Each frame
starts with its opener and accumulates token IDs and completed child-node IDs.
A matching closer completes the frame, appends one arena node and span, and
attaches its ID to its parent. The root is allocated last, even for empty input.
Complete group spans include both delimiters; the root spans the complete source.
Every node's direct child spans cover its range contiguously. Only an empty
root has no children and a zero-width span; even an incomplete group includes
its real opening token. Node ranges and diagnostic ranges use UTF-8 byte offsets.

A closer matching an ancestor first finishes intervening frames without closing
tokens. These incomplete groups end at the closer's start, leaving the closer
only in the matching group's children. A closer matching no open group remains
a leaf in the current frame or root. EOF finishes all remaining frames as
incomplete, retaining trailing trivia. Each incomplete frame reports one missing
closer; each stray closer reports one unexpected closer. No synthetic leaf is
needed, so every real token remains reachable exactly once.

`OpenGroups` tracks a separate stack of frame indices for each delimiter kind,
derived from `DELIMITERS`. Its last index identifies the nearest matching opener.
Without this index, repeated stray closers inside a deeply nested group could
repeatedly scan the entire open stack, causing quadratic work. The fixed number
of delimiter kinds makes index lookup bounded; each frame is pushed and popped
once, giving linear work and storage in the number of tokens and groups.

Recovery follows delimiter nesting only. It does not use indentation or infer
which opener the author intended to close. This keeps recovery deterministic
without depending on grammar or formatting conventions.

## Leaf traversal

`cst/leaves.rs` implements lazy, source-ordered traversal. `Leaves` borrows the
tree and keeps a stack of iterators over child-ID slices. Before descending into
a node, traversal advances its parent's iterator, then pushes an iterator over
the child's children. On return, the parent resumes at the next sibling.

Keeping one iterator per nesting level avoids copying all pending sibling IDs
onto a stack. A complete walk takes linear work in the visited nodes and tokens,
with auxiliary memory proportional to nesting depth. A token starting ID uses
a single pending leaf instead of a child stack. Invalid starting indices are
rejected before traversal; descendant references rely on the private tree
invariants. Source-local IDs still cannot detect foreign IDs with valid indices.

Traversal neither clones tokens nor allocates source spans. Once exhausted,
`Leaves` remains exhausted. Dropping a partially consumed iterator only drops
its stack, without visiting the remaining tree or recursively dropping nodes.
Debug output reports traversal depth and the pending singleton token, not source
text or recursively expanded tree contents.

## Delimiter boundary

The scanner emits distinct tokens for opening and closing parentheses, braces,
and brackets. It does not pair them, build groups, or report imbalance. Even
unmatched or mismatched delimiters remain in the flat stream. Delimiter text
inside a string or comment belongs to that token, not to the delimiter stream.
Lexical recovery preserves this distinction: a broken string retains delimiter
text up to the line ending, while subsequent delimiters are scanned normally;
an unterminated block comment retains all remaining text through EOF.

`token::Delimiter` classifies opening and closing tokens through the static
`token::DELIMITERS` table. Each kind has one pair with distinct endpoints
registered in `OPERATORS`; diagnostic spellings come from that vocabulary,
rather than a second list of strings. `<` and `>` are excluded because their
role depends on grammar context. These definitions do not perform matching.

Grouping is separate from lexical recognition and does not parse group contents.
Planned grammar parsers will use groups as recovery boundaries so malformed
contents do not consume source outside the group.
