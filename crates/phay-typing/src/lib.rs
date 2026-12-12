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
//! In the type notation below, `A <: B` means `A` is a subtype of `B`,
//! `A → B` is a function type, `A × B` is a pair type, and `∀T` introduces
//! a type parameter `T`.
//!
//! - **Compare types.** Check whether one type is a subtype of another or whether
//!   two types describe the same values. For types containing variables, these
//!   checks must hold under every shared assignment of their variables
//!   ([`subtype`]).
//!
//!   ```
//!   // Example: Check function subtyping. Because Integer <: Number, a function
//!   // accepting any Number also satisfies Integer → Text, but not the reverse:
//!
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let number = ctx.basic(setup::Basic::Number);
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   # let text = ctx.basic(setup::Basic::Text);
//!   let from_number = ctx.arrow(&number, &text); // Number → Text
//!   let from_integer = ctx.arrow(&integer, &text); // Integer → Text
//!   assert!(ctx.is_subtype(&from_number, &from_integer)); // (Number → Text) <: (Integer → Text)
//!   assert!(!ctx.is_subtype(&from_integer, &from_number)); // Reverse fails: Number </: Integer.
//!   ```
//!
//! - **Solve type constraints.** Find replacements for type variables that make
//!   specified subtype relationships hold, rather than requiring the
//!   relationships to hold for every assignment ([`tally`]).
//!
//!   ```
//!   // Example: Solve Integer <: T and Text <: T for an unknown type T (such as
//!   // inferring T for a call to ∀T. (T × T) → T with Integer and Text
//!   // arguments). Integer ∪ Text (either type) is one valid choice:
//!
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   # let text = ctx.basic(setup::Basic::Text);
//!   use phay_typing::tally::Constraint; // A requirement of the form A <: B.
//!
//!   let parameter = ctx.fresh_var(); // Allocate a fresh variable for T.
//!   let t = ctx.var(parameter); // Build the type T.
//!   let first = Constraint { subtype: integer, supertype: t }; // Integer <: T
//!   let second = Constraint { subtype: text, supertype: t }; // Text <: T
//!   let mut solutions = ctx.tally(&[first, second], &[]); // Set up the search.
//!   let solution = solutions.next(&mut ctx).unwrap(); // Take a solution family.
//!   let solved = ctx.substitute(solution.substitution(), &t); // Replace T.
//!   assert!(ctx.is_subtype(&integer, &solved)); // Integer <: T holds.
//!   assert!(ctx.is_subtype(&text, &solved)); // Text <: T holds.
//!   ```
//!
//! - **Negate and subtract types.** The [complement](types::TypeContext::not)
//!   `~B` describes every value outside `B`. [Subtract](types::TypeContext::diff)
//!   `B` from `A` with `A & ~B`: keep only the values in `A` that are outside `B`.
//!
//!   ```
//!   // Example: Narrow Number after ruling out Integer (as in the false branch
//!   // of a type test): Number & ~Integer.
//!
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let number = ctx.basic(setup::Basic::Number);
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   let not_integer = ctx.not(&integer); // ~Integer (all values outside Integer)
//!   let narrowed = ctx.intersect(&number, &not_integer); // Number & ~Integer
//!   let difference = ctx.diff(&number, &integer); // Same type via diff: Number & ~Integer
//!   assert!(ctx.is_equivalent(&narrowed, &difference)); // Same set of values.
//!   ```
//!
//! - **Work with generic types.** Create generic types, supply their type
//!   arguments, and replace variables throughout a type ([`poly`]).
//!
//!   ```
//!   // Example: Generalize Text × T into ∀T. Text × T, then instantiate T with
//!   // Integer to obtain Text × Integer:
//!
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   # let text = ctx.basic(setup::Basic::Text);
//!   let parameter = ctx.fresh_var(); // Allocate a fresh variable for T.
//!   let t = ctx.var(parameter); // Build the type T.
//!   let pair = ctx.product(&text, &t); // Text × T
//!   let generic = ctx.generalize(&pair, &[]); // Bind T: ∀T. Text × T
//!   let instantiated = ctx.instantiate_at(&generic, &[integer]); // Text × Integer
//!   # let expected = ctx.product(&text, &integer);
//!   # assert!(ctx.is_equivalent(&instantiated, &expected));
//!   ```
//!
//! - **Simplify types.** Reduce a type's representation without changing which
//!   values it describes ([`simplify`]).
//!
//!   ```
//!   // Example: Combine branch types Integer and Number as Integer ∪ Number.
//!   // Since Integer <: Number, the union simplifies to Number:
//!
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let number = ctx.basic(setup::Basic::Number);
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   let combined = ctx.union(&integer, &number); // Integer ∪ Number
//!   assert_eq!(ctx.simplify(&combined), number); // Representation reduces to Number.
//!   ```
//!
//! - **Use record fields.** Project values and absence separately, or describe
//!   immutable update, deletion, and right-biased concatenation with conservative
//!   result types ([`types::TypeContext::record_project`]).
//!
//!   ```
//!   // Example: Project field x from an open record type {x? : Integer, …}.
//!   // The ? marks x as optional; … permits additional fields:
//!
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   use phay_typing::types::{FieldType, RecordOpenness}; // Record type components.
//!
//!   let optional_int = FieldType::optional(integer); // x? : Integer
//!   let record = ctx.record([("x", optional_int)], RecordOpenness::Open); // {x? : Integer, …}
//!   let field = ctx.record_project(&record, &"x").unwrap(); // Project field x.
//!   assert!(ctx.is_equivalent(&field.value_type, &integer)); // Present value: Integer.
//!   assert!(field.allows_absence); // Field x may be absent.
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
