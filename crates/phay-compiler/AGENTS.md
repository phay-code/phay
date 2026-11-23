# phay-compiler

`src/lib.rs` exposes Phay's compiler library interface. `src/sources/` manages
in-memory sources and their revisions, using `phay-syntax` to parse them.
See [DETAILS.md](DETAILS.md) for the source and CST lifecycle.

Keep filesystem access, command-line handling, and editor protocols outside
this crate. The compiler library accepts inputs supplied by its callers;
tools such as the language server adapt their own inputs and outputs.

Keep source storage private. Ranges use half-open UTF-8 byte offsets, and source
edits must validate against the base revision before replacing the source's
CST. Do not retain a second text buffer beside the CST.
