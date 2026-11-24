# phay-lsp design

The stdio session owns one `DocumentSync`. The compiler stores the source text
and revisions. The adapter tracks only the latest LSP version and whether range
edits can still use the compiler text as their baseline. Document URIs become
opaque compiler source keys; the adapter does not resolve them to disk paths.

The adapter's `positions` module converts between LSP UTF-16 positions and
UTF-8 byte offsets. Changes in a notification are ordered: each range
addresses the text after the preceding change. A single range edit maps
directly to a compiler range replacement.
For a multi-edit notification the adapter prepares the new text in a temporary
buffer before committing it as one revision, so invalid changes cannot commit
part of a batch. The compiler remains the only persistent owner of the text.

The compiler parses synchronously in `add_source` on open and in `update_source`
once per accepted, nonempty change batch. The adapter reads the resulting CST
in the same handler and publishes diagnostics with the LSP document version.
It converts byte spans against that CST's text, scanning it once for the
diagnostic endpoints. Closing a document publishes an unversioned empty list.
The compiler does not know about LSP messages or document versions.

If a newer edit batch fails, later ranges may address client text the server
has not seen. The adapter rejects range edits until a newer full replacement
provides a new baseline or the document is reopened. Older or duplicate
versions are rejected without invalidating an otherwise valid baseline.

`phay/syntaxTree` reads the same CST used for diagnostics. It rejects requests
for documents without a synchronized baseline, so it cannot label an older
tree with a newer rejected version. The response uses a flat array of nodes
and tokens with child indices, keeping JSON nesting shallow even when the
parser recovers deeply nested input. Token text is taken from CST source
slices, and all positions are converted against that same snapshot.
