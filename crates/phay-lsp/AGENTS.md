# phay-lsp

This binary adapts the `phay-compiler` library to LSP over stdio. Keep compiler
logic in the library. Reserve stdout for framed protocol messages and send
process errors to stderr. Advertise only capabilities the server implements.

`tests/stdio.rs` exercises the binary through its process interface.
