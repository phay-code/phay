//! Lossless tokenization for the phay language.
//!
//! [`lex`] recognizes symbols, keywords, identifiers, strings, numbers, and trivia
//! while preserving every source byte. [`Lexed`] exposes tokens, spans, and errors;
//! [`source`] stores locations separately from tokens and future tree nodes.
//! [`token`] defines the vocabulary tables outside the scanning implementation.
//!
//! [`diagnostic`] provides structured lexical errors and short messages without
//! terminal or editor rendering. Malformed input is preserved during recovery.
//! Delimiter grouping and grammar parsing are unimplemented. This crate does not
//! perform name resolution, type checking, or semantic validation.

pub mod diagnostic;
mod lexer;
pub mod source;
pub mod token;

pub use lexer::{Lexed, lex};
