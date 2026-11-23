# phay-compiler

`src/lib.rs` exposes Phay's compiler library interface. `src/sources/` manages
in-memory source text and revisions. The crate has no external dependencies.

Keep filesystem access, command-line handling, and editor protocols outside
this crate. The compiler library accepts inputs supplied by its callers;
tools such as the language server adapt their own inputs and outputs.

Keep source storage private. Ranges use half-open UTF-8 byte offsets, and source
edits must validate against the base revision before changing text.
