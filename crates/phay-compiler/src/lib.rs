//! Library interface for the Phay compiler and language analyzer.
//!
//! Use [`Compiler`] to store and edit in-memory sources. Callers supply the
//! text; the library does not open files or depend on an editor protocol.
//! Parsing, analysis, and compilation are not yet connected to this interface.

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
