# phay-lsp

Phay's language server communicates with editor clients over stdin and stdout.
Build it with `cargo build -p phay-lsp`, then configure the client to launch the
resulting binary without arguments.

The server handles LSP initialization and shutdown and exposes one custom
JSON-RPC request, `phay/compilerInfo`. Send it after initialization without
`params`. It returns `{"version":"<compiler version>"}` from `phay-compiler`.
The version in the standard `initialize` result's `serverInfo` identifies
the language server itself.

The server does not yet analyze documents or advertise diagnostic, hover, or
other language features. Run `cargo test -p phay-lsp` to exercise the stdio
session without an editor.
