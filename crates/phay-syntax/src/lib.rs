//! Lossless tokenization, delimiter grouping, and type/declaration parsing for phay.
//!
//! [`lex`] recognizes symbols, keywords, identifiers, strings, numbers, whitespace,
//! and comments while preserving every source byte. [`group`] organizes them
//! into a concrete syntax tree ([`Cst`]) of nested delimiter groups. Unbalanced
//! input still produces a tree. Tokens remain its leaves, including whitespace,
//! comments, and malformed text. Literals retain spellings rather than decoded values.
//! [`parse_type`] also groups its input, then recognizes one type: references,
//! unions, intersections, definitions, tuples (including singleton grouping),
//! records with identifier properties and `..` markers, function types such as
//! `(A, B) -> C`, and singleton types for strings and numbers.
//! Grammar errors recover locally while preserving all original tokens.
//! References may end in a tuple, as in `Foo<A>(B)`, and tuples may be empty.
//! [`parse_type_definition`] recognizes `type Name [<Parameters>] [Tuple] [= Type]`,
//! optionally inside singleton tuples, with identifier-only parameter declarations.
//! [`parse_type_annotation`] recognizes an optional parameter list followed by a
//! full type, as in `<T> (T) -> T`, without a preceding declaration colon.
//! All comma-separated lists allow an optional trailing comma after an element.
//!
//! [`parse_expression`] stores nonempty significant input as an opaque expression
//! stub, retaining the whole source without validating expression grammar or
//! separating declarations. Empty or trivia-only input is diagnosed.
//! [`parse_definition`] and [`parse_let_binding`] recognize `def` and `let`
//! headers with optional type annotations and opaque expression initializers.
//!
//! Inspect [`Lexed::tokens`] for the flat stream, or pass the result to [`group`]
//! and use [`Cst::node`] and [`Cst::leaves`] to inspect groups and their tokens.
//! Format [`Cst::tree`] with `{}` for an indented view with escaped token text.
//! [`source`] provides source text and UTF-8 byte spans for token and node IDs.
//! Keep IDs with their owning result; IDs from different sources are not
//! interchangeable.
//!
//! [`diagnostic`] provides structured errors and short messages without terminal
//! or editor rendering. Tokenization and grouping alone do not establish grammar
//! validity. Grammar parsing supports individual types, declarations, and annotations,
//! not expression grammar or complete programs. Name resolution, type checking,
//! and semantic validation are not provided. Recursive type nesting is bounded
//! by [`MAX_TYPE_NESTING`].

pub mod cst;
pub mod diagnostic;
mod lexer;
mod parser;
pub mod source;
pub mod token;

pub use cst::{Cst, group};
pub use lexer::{Lexed, lex};
pub use parser::{
    MAX_TYPE_NESTING, parse_definition, parse_expression, parse_let_binding, parse_type,
    parse_type_annotation, parse_type_definition,
};
