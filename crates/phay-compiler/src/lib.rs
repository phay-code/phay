//! Library interface for the Phay compiler and language analyzer.
//!
//! Use [`Compiler`] to store and edit in-memory sources. Each accepted revision
//! has a [concrete syntax tree](Source::cst) with syntax diagnostics. Callers
//! supply the text; the library does not open files or depend on an editor
//! protocol. Semantic analysis and compilation are not yet available.

mod sources;

pub use sources::{Compiler, Revision, Source, SourceEdit, SourceError, SourceKey};

/// Returns the compiler library's Cargo package version.
///
/// ```
/// println!("Phay compiler {}", phay_compiler::version());
/// ```
pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}
