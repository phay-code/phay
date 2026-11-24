# phay-lsp

Phay's language server communicates with editor clients over stdin and stdout.
Build it with `cargo build -p phay-lsp`, then configure the client to launch the
resulting binary without arguments.

The server handles LSP initialization and shutdown. After initialization,
send `phay/compilerInfo` without `params` to get
`{"version":"<compiler version>"}` from `phay-compiler`. The version in the
standard `initialize` result's `serverInfo` identifies the language server
itself.

The server advertises incremental text sync using UTF-16 line and column
positions. It loads client-supplied text on `textDocument/didOpen`, accepts
full replacements or ordered range edits on `textDocument/didChange`, and
discards the in-memory source on `textDocument/didClose`. It does not read
files. An invalid edit batch leaves the last accepted source intact. To resume
after a rejected newer batch, send a newer change starting with a full-text
replacement, or close and reopen the document.

After an open or accepted nonempty change batch, the server sends syntax
errors through `textDocument/publishDiagnostics` with the editor's document
version. A clean parse or document close sends an empty list to clear old
errors. Rejected changes do not publish diagnostics.

## Inspect syntax

Send the custom `phay/syntaxTree` request with
`{"textDocument":{"uri":"<open document URI>"}}`. It returns the compiler's
current concrete syntax tree (CST), including unsaved edits, trivia, and
recovered syntax. It does not reparse or read a file.

The result contains `uri`, the editor's `version`, the `root` entry index,
and a flat `entries` array. Each entry has an `entryType` (`node` or `token`),
a display `kind`, and an LSP `range` with UTF-16 positions. Nodes have
source-ordered `children` (entry indices); tokens have their exact `text`.
Delimiter groups also have `delimiters` with `opening` and `closing` indices;
`closing` is `null` if the closer is missing. Indices are local to one
result and must not be reused across versions.

Malformed parameters return `InvalidParams`. A URI that is not open or
whose text sync was lost returns `RequestFailed` instead of a stale tree.

Run `cargo test -p phay-lsp` to exercise text sync, diagnostics, and tree
requests over stdio without an editor.
