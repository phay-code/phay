//! Syntax front end for the phay language.
//!
//! The [`token`] module defines tokens and static keyword and operator tables.
//! Tokenization and parsing are not implemented yet.
//!
//! Planned syntax processing preserves source text and reports malformed input
//! without performing name resolution, type checking, or semantic validation.

mod diagnostic;
mod lexer;
mod source;
pub mod token;
