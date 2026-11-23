//! Library interface for the Phay compiler and language analyzer.
//!
//! This crate currently exposes only its version. It does not yet parse,
//! analyze, or compile source code, and it performs no filesystem I/O.

/// Returns the compiler library's Cargo package version.
///
/// ```
/// println!("Phay compiler {}", phay_compiler::version());
/// ```
pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}
