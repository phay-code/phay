//! Lossless syntax processing for phay compilers and language tools.
//!
//! This crate turns UTF-8 source into tokens and concrete syntax trees ([`Cst`]s).
//! Trees preserve every source byte, including whitespace, comments, and malformed
//! input. Errors are reported separately so callers can inspect incomplete input.
//!
//! # Capabilities
//!
//! - **Tokenize and group:** [`lex`] produces a flat token stream; [`group`]
//!   organizes parentheses, brackets, and braces into a tree.
//! - **Parse source files:** [`parse_source_file`] recognizes type definitions,
//!   `def`/`let` declarations, inline modules, rulesets, keyword-only axioms,
//!   and expressions. Blocks use the same lists.
//! - **Parse types:** [`parse_type`], [`parse_type_definition`], and
//!   [`parse_type_annotation`] recognize individual types, type definitions,
//!   and type annotations. Supported forms include type references, unions,
//!   intersections, tuple types, record types, function types,
//!   and string and numeric singleton types.
//! - **Parse values:** [`parse_expression`] recognizes literals, names such
//!   as `pkg::make[T]`, grouping, tuples, records, blocks, function expressions,
//!   projection/call chains, unary negation, and binary operators.
//!   [`parse_definition`] and [`parse_let_binding`] recognize `def` and `let`
//!   declarations with optional type annotations and expression initializers.
//! - **Parse patterns:** names, wildcards, grouping, tuples, and records work in
//!   declarations and function parameter lists. Use [`parse_pattern`] in isolation.
//! - **Inspect source:** use [`Cst`] for structure, source locations, diagnostics,
//!   leaf traversal, source reconstruction, and formatted tree views.
//!
//! # Example
//!
//! Parse a type and print its tree for inspection:
//!
//! ```
//! use phay_syntax::{lex, parse_type};
//!
//! let tree = parse_type(lex("Int | (String, Bool)"));
//! assert!(tree.diagnostics().is_empty());
//! println!("{}", tree.tree(tree.root()).unwrap());
//! ```
//!
//! # Limits
//!
//! Expression grammar, including value initializers, does not support unary
//! `+`, logical `!`, or bitwise operators.
//! Name resolution, type checking, and semantic validation are not provided.
//! This crate is specific to phay syntax and independent of `phay-typing`.
//!
//! Recursive types have a separate limit from expressions, patterns, and block bodies:
//! [`MAX_TYPE_NESTING`] and [`MAX_EXPRESSION_NESTING`]. [`diagnostic`] provides structured errors and
//! short messages, not source excerpts,
//! line/column conversion, or terminal/editor rendering.
//!
//! The linked entry points document supported syntax and recovery; [`Cst`],
//! [`source`], and [`token`] document tree access, source identity, and token
//! representations.

pub mod cst;
pub mod diagnostic;
mod lexer;
mod parser;
pub mod source;
pub mod token;

pub use cst::{Cst, group};
pub use lexer::{Lexed, lex};
pub use parser::{
    MAX_EXPRESSION_NESTING, MAX_TYPE_NESTING, parse_definition, parse_expression,
    parse_let_binding, parse_pattern, parse_source_file, parse_type, parse_type_annotation,
    parse_type_definition,
};
