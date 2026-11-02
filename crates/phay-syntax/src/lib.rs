//! Syntax front end for the phay language.
//!
//! This crate currently contains only the module structure for a hand-written,
//! lossless tokenizer. It does not yet expose a tokenization or parsing API.
//!
//! Planned syntax processing preserves source text and reports malformed input
//! without performing name resolution, type checking, or semantic validation.

mod diagnostic;
mod lexer;
mod source;
mod token;
