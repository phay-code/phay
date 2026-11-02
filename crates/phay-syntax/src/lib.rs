//! Syntax front end for the phay language.
//!
//! The [`token`] module defines tokens and static keyword and operator tables.
//! [`source`] owns source text and stores locations separately from tokens and
//! future tree nodes. [`Lexed`] provides the tokenizer's output container.
//! Tokenization and parsing are not implemented yet.
//!
//! Planned syntax processing preserves source text and reports malformed input
//! without performing name resolution, type checking, or semantic validation.

mod diagnostic;
mod lexer;
pub mod source;
pub mod token;

pub use lexer::Lexed;
