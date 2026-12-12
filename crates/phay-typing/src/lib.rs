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
//! These examples use a configured [`TypeContext`](types::TypeContext) named
//! `ctx`. In the [example configuration], `integer` is a subtype of `number`,
//! and `text` is separate from both.
//!
//! - **Compare types.** Check whether one type is a subtype of another or whether
//!   two types describe the same values. For types containing variables, these
//!   checks must hold under every shared assignment of their variables
//!   ([`subtype`]).
//!
//!   A formatter that accepts any number also works where callers pass only
//!   integers:
//!
//!   ```
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let number = ctx.basic(setup::Basic::Number);
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   # let text = ctx.basic(setup::Basic::Text);
//!   let formatter = ctx.arrow(&number, &text);
//!   let required = ctx.arrow(&integer, &text);
//!   assert!(ctx.is_subtype(&formatter, &required));
//!   ```
//!
//! - **Solve type constraints.** Find replacements for type variables that make
//!   specified subtype relationships hold, rather than requiring the
//!   relationships to hold for every assignment ([`tally`]).
//!
//!   For a generic `choose(T, T)` call, find a type for `T` that accepts both
//!   an integer and a text argument:
//!
//!   ```
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   # let text = ctx.basic(setup::Basic::Text);
//!   use phay_typing::tally::Constraint;
//!
//!   let parameter = ctx.fresh_var();
//!   let t = ctx.var(parameter);
//!   let constraints = [
//!       Constraint { subtype: integer, supertype: t },
//!       Constraint { subtype: text, supertype: t },
//!   ];
//!   let solution = ctx.tally(&constraints, &[]).next(&mut ctx).unwrap();
//!   let accepted = ctx.substitute(solution.substitution(), &t);
//!   assert!(ctx.is_subtype(&integer, &accepted));
//!   assert!(ctx.is_subtype(&text, &accepted));
//!   ```
//!
//! - **Work with generic types.** Create generic types, supply their type
//!   arguments, and replace variables throughout a type ([`poly`]).
//!
//!   Specialize a generic `(name, value)` entry to store integer scores by name:
//!
//!   ```
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   # let text = ctx.basic(setup::Basic::Text);
//!   let parameter = ctx.fresh_var();
//!   let value = ctx.var(parameter);
//!   let entry = ctx.product(&text, &value);
//!   let generic = ctx.generalize(&entry, &[]);
//!   let score_entry = ctx.instantiate_at(&generic, &[integer]); // (Text, Integer)
//!   # let expected = ctx.product(&text, &integer);
//!   # assert!(ctx.is_equivalent(&score_entry, &expected));
//!   ```
//!
//! - **Simplify types.** Reduce a type's representation without changing which
//!   values it describes ([`simplify`]).
//!
//!   If two branches return `Integer` and `Number`, the combined result
//!   simplifies to `Number`:
//!
//!   ```
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let number = ctx.basic(setup::Basic::Number);
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   let combined = ctx.union(&integer, &number);
//!   assert_eq!(ctx.simplify(&combined), number);
//!   ```
//!
//! - **Use record fields.** Project values and absence separately, or describe
//!   immutable update, deletion, and right-biased concatenation with conservative
//!   result types ([`types::TypeContext::record_project`]).
//!
//!   Look up an optional integer `timeout` field in a settings record:
//!
//!   ```
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   use phay_typing::types::{FieldType, RecordOpenness};
//!
//!   let timeout = FieldType::optional(integer);
//!   let settings = ctx.record([("timeout", timeout)], RecordOpenness::Open);
//!   let field = ctx.record_project(&settings, &"timeout").unwrap();
//!   assert!(ctx.is_equivalent(&field.value_type, &integer));
//!   assert!(field.allows_absence);
//!   ```
//!
//! [example configuration]: https://github.com/phay-code/phay/blob/main/crates/phay-typing/examples/support/mod.rs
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
mod record_ops;
mod records;
pub mod simplify;
pub mod subtype;
pub mod tally;
pub mod types;

#[cfg(test)]
mod testing;

#[cfg(test)]
mod test_cfg_policy;
