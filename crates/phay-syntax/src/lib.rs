//! Tokenization and delimiter grouping with error recovery for the phay language.
//!
//! [`lex`] recognizes symbols, keywords, identifiers, strings, numbers, whitespace,
//! and comments while preserving every source byte. [`group`] organizes them
//! into a concrete syntax tree ([`Cst`]) of nested delimiter groups. Unbalanced
//! input still produces a tree. Tokens remain its leaves, including whitespace,
//! comments, and malformed text. Literals retain spellings rather than decoded values.
//!
//! Inspect [`Lexed::tokens`] for the flat stream, or pass the result to [`group`]
//! and use [`Cst::node`] and [`Cst::leaves`] to inspect groups and their tokens.
//! Format [`Cst::tree`] with `{}` for an indented view with escaped token text.
//! [`source`] provides source text and UTF-8 byte spans for token and node IDs.
//! Keep IDs with their owning result; IDs from different sources are not
//! interchangeable.
//!
//! [`diagnostic`] provides structured errors and short messages without terminal
//! or editor rendering. Neither tokenization nor grouping establishes grammatical
//! or semantic validity. Grammar parsing is not exposed through a public entry
//! point. Name resolution, type checking, and semantic validation are not provided.

pub mod cst;
pub mod diagnostic;
mod lexer;
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "Public grammar entry points will use these internal parsers and helpers."
    )
)]
mod parser;
pub mod source;
pub mod token;

pub use cst::{Cst, group};
pub use lexer::{Lexed, lex};
