# phay-lsp

Phay's language server communicates with editor clients over stdin and stdout.
Build it with `cargo build -p phay-lsp`, then configure the client to launch the
resulting binary without arguments.

The server handles LSP initialization and shutdown and exposes one custom
JSON-RPC request, `phay/compilerInfo`. Send it after initialization without
`params`. It returns `{"version":"<compiler version>"}` from `phay-compiler`.
The version in the standard `initialize` result's `serverInfo` identifies
the language server itself.

The server advertises incremental text sync using UTF-16 line and column
positions. It loads client-supplied text on `textDocument/didOpen`, accepts
full replacements or ordered range edits on `textDocument/didChange`, and
discards the in-memory source on `textDocument/didClose`. It does not read
files. An invalid edit batch leaves the last accepted source intact. To resume
after a rejected newer batch, send a newer change starting with a full-text
replacement, or close and reopen the document.

The compiler parses the synchronized text, but the server does not yet publish
diagnostics or provide hover.
Run `cargo test -p phay-lsp` to exercise the stdio session without an editor.
