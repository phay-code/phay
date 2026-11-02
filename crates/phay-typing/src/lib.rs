//! Building blocks for representing and comparing types in a compiler or other
//! language tool.
//!
//! This crate uses **set-theoretic types**: a type describes a set of possible
//! values. Type `A` is a subtype of `B` when every value in `A` also belongs to `B`.
//! Types can describe basic values, pairs, functions, records, type variables, and
//! parameterized recursive types. Combine them with union (either type),
//! intersection (both types), and complement (values outside a type).
//!
//! # What you can do
//!
//! - **Compare types.** Check whether one type is a subtype of another or whether
//!   two types describe the same values. For types containing variables, these
//!   checks must hold under every shared assignment of their variables
//!   ([`subtype`]).
//! - **Solve type constraints.** Find replacements for type variables that make
//!   specified subtype relationships hold, rather than requiring the
//!   relationships to hold for every assignment ([`tally`]).
//! - **Work with generic types.** Create generic types, supply their type
//!   arguments, and replace variables throughout a type ([`poly`]).
//! - **Simplify types.** Reduce a type's representation without changing which
//!   values it describes ([`simplify`]).
//! - **Use record fields.** Project values and absence separately, or describe
//!   immutable update, deletion, and right-biased concatenation ([`record_ops`]).
//!
//! Records support construction, Boolean combinations, formatting, generic
//! operations, exact checking, and tallying, including recursive definitions
//! under the input requirements below. Record transformations are conservative
//! upper bounds; exact checking and tallying do not use their approximations.
//! Optional simplification also reduces record fields and Boolean redundancy,
//! preserving exact exclusions and shared variable meanings.
//!
//! # Using this crate
//!
//! Start with [`types::TypeConfig`] to supply your basic types and their
//! relationships, compile-time record labels, and variable and definition
//! identifiers.
//! [`types::TypeContext`] stores your types and provides the operations above.
//! Keep types in the context that created them; mixing types from different
//! contexts is unsupported.
//!
//! If you use recursive definitions, you must ensure they meet the requirements
//! of the operations you call; see [`types::TypeContext::is_subtype`]. The crate
//! does not validate those recursion requirements.
//!
//! This is not a complete type checker. You define your language's typing rules
//! and how its types map to these representations. The crate does not define
//! phay's language-level types.

pub mod bdd;
mod constraints;
pub mod poly;
pub mod record_ops;
mod records;
pub mod simplify;
pub mod subtype;
pub mod tally;
pub mod types;

#[cfg(test)]
mod testing;
