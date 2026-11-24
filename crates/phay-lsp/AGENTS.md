# phay-lsp

This binary adapts the `phay-compiler` library to LSP over stdio. Keep compiler
logic in the library. Reserve stdout for framed protocol messages and send
process errors to stderr. Advertise only capabilities the server implements.

`src/documents/` translates text sync notifications, publishes syntax
diagnostics, and serializes CSTs on request. Reuse `src/positions/` for all
conversions between LSP positions and UTF-8 byte offsets. Convert positions
against the same text snapshot they refer to. Keep LSP versions and position
encoding out of the compiler and do not retain a second text buffer.

`tests/stdio.rs` exercises the binary through its process interface.
