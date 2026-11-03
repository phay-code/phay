//! Lossless tokenization for the phay language.
//!
//! [`lex`] recognizes symbols, keywords, identifiers, strings, numbers, and trivia
//! while preserving every source byte. [`Lexed`] exposes tokens, spans, and errors;
//! [`source`] stores locations separately from tokens and future tree nodes.
//! [`token`] defines the vocabulary tables outside the scanning implementation.
//! Literal tokens retain their source spelling instead of decoded values.
//!
//! Pass a UTF-8 source string to [`lex`], then inspect [`Lexed::tokens`] and
//! [`Lexed::diagnostics`]. Keep token IDs with their owning result; IDs from
//! different sources are not interchangeable.
//!
//! [`diagnostic`] provides syntax error data and short messages without terminal
//! or editor rendering. [`lex`] emits only lexical errors; delimiter kinds and
//! grouping diagnostic variants are defined for planned delimiter grouping.
//! Malformed input is preserved during lexical recovery.
//! Delimiter grouping and grammar parsing are unimplemented. This crate does not
//! perform name resolution, type checking, or semantic validation.

pub mod diagnostic;
mod lexer;
pub mod source;
pub mod token;

pub use lexer::{Lexed, lex};
