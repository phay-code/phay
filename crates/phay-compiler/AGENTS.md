# phay-compiler

`src/lib.rs` exposes Phay's compiler library interface. It currently provides
only package version information and has no dependencies.

Keep filesystem access, command-line handling, and editor protocols outside
this crate. The compiler library accepts inputs supplied by its callers;
tools such as the language server adapt their own inputs and outputs.
