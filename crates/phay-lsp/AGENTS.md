# phay-lsp

This binary adapts the `phay-compiler` library to LSP over stdio. Keep compiler
logic in the library. Reserve stdout for framed protocol messages and send
process errors to stderr. Advertise only capabilities the server implements.

`src/documents/` translates text sync notifications and publishes syntax
diagnostics. Convert diagnostic spans against the same source revision that
produced them. Keep LSP versions and position encoding out of the compiler
and do not retain a second text buffer.

`tests/stdio.rs` exercises the binary through its process interface.
