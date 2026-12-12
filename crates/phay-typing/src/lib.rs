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
//! In the type notation below, `e : A` means `e` has type `A`, `A <: B` means
//! `A` is a subtype of `B`, and `∀T` introduces a type parameter `T`.
//!
//! - **Compare types.** Check whether one type is a subtype of another or whether
//!   two types describe the same values. For types containing variables, these
//!   checks must hold under every shared assignment of their variables
//!   ([`subtype`]).
//!
//!   ```
//!   // Example: A formatter that accepts any number also works where callers pass only
//!   // integers:
//!
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let number = ctx.basic(setup::Basic::Number);
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   # let text = ctx.basic(setup::Basic::Text);
//!   let formatter = ctx.arrow(&number, &text); // format : Number → Text
//!   let required = ctx.arrow(&integer, &text); // Required type: Integer → Text.
//!   assert!(ctx.is_subtype(&formatter, &required)); // It accepts every Integer.
//!   ```
//!
//! - **Solve type constraints.** Find replacements for type variables that make
//!   specified subtype relationships hold, rather than requiring the
//!   relationships to hold for every assignment ([`tally`]).
//!
//!   ```
//!   // Example: Given choose : ∀T. (T × T) → T, find a common type T for an
//!   // integer and a text argument. Integer ∪ Text (either type) is one valid
//!   // choice:
//!
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   # let text = ctx.basic(setup::Basic::Text);
//!   use phay_typing::tally::Constraint; // A requirement of the form A <: B.
//!
//!   let parameter = ctx.fresh_var(); // Pick an unused name for T.
//!   let t = ctx.var(parameter); // Use that name as an unknown type.
//!   let first = Constraint { subtype: integer, supertype: t }; // Integer <: T
//!   let second = Constraint { subtype: text, supertype: t }; // Text <: T
//!   let mut solutions = ctx.tally(&[first, second], &[]); // Set up the search.
//!   let solution = solutions.next(&mut ctx).unwrap(); // Get a family of solutions.
//!   let accepted = ctx.substitute(solution.substitution(), &t); // Replace T.
//!   assert!(ctx.is_subtype(&integer, &accepted)); // The first argument fits.
//!   assert!(ctx.is_subtype(&text, &accepted)); // The second argument fits.
//!   ```
//!
//! - **Negate and subtract types.** The [complement](types::TypeContext::not)
//!   `~B` describes every value outside `B`. [Subtract](types::TypeContext::diff)
//!   `B` from `A` with `A & ~B`: keep only the values in `A` that are outside `B`.
//!
//!   ```
//!   // Example: If x : Number fails an is_integer(x) test, narrow it to the
//!   // numbers that are not integers in that branch:
//!
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let number = ctx.basic(setup::Basic::Number);
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   let not_integer = ctx.not(&integer); // ~Integer, which includes text too.
//!   let narrowed = ctx.intersect(&number, &not_integer); // x : Number & ~Integer
//!   let difference = ctx.diff(&number, &integer); // Subtract Integer directly.
//!   assert!(ctx.is_equivalent(&narrowed, &difference)); // Same possible values.
//!   ```
//!
//! - **Work with generic types.** Create generic types, supply their type
//!   arguments, and replace variables throughout a type ([`poly`]).
//!
//!   ```
//!   // Example: Specialize a generic name-value pair ∀T. Text × T to store
//!   // integer scores by name:
//!
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   # let text = ctx.basic(setup::Basic::Text);
//!   let parameter = ctx.fresh_var(); // Pick an unused name for T.
//!   let value = ctx.var(parameter); // Use T as the value type.
//!   let entry = ctx.product(&text, &value); // Pair type: Text × T.
//!   let generic = ctx.generalize(&entry, &[]); // Bind T: ∀T. Text × T.
//!   let score_entry = ctx.instantiate_at(&generic, &[integer]); // Text × Integer
//!   # let expected = ctx.product(&text, &integer);
//!   # assert!(ctx.is_equivalent(&score_entry, &expected));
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
//!   assert_eq!(ctx.simplify(&combined), number); // Only Number is needed.
//!   ```
//!
//! - **Use record fields.** Project values and absence separately, or describe
//!   immutable update, deletion, and right-biased concatenation with conservative
//!   result types ([`types::TypeContext::record_project`]).
//!
//!   ```
//!   // Example: Look up timeout in settings : {timeout? : Integer, …}.
//!   // The ? means timeout can be absent; … allows other fields:
//!
//!   # mod setup { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/mod.rs")); }
//!   # let mut ctx = setup::context();
//!   # let integer = ctx.basic(setup::Basic::Integer);
//!   use phay_typing::types::{FieldType, RecordOpenness}; // Record type components.
//!
//!   let timeout = FieldType::optional(integer); // timeout : Integer if present.
//!   let fields = [("timeout", timeout)]; // Give the optional field its label.
//!   let settings = ctx.record(fields, RecordOpenness::Open); // Allow other fields.
//!   let field = ctx.record_project(&settings, &"timeout").unwrap(); // Look it up.
//!   assert!(ctx.is_equivalent(&field.value_type, &integer)); // Present: Integer.
//!   assert!(field.allows_absence); // The field can also be missing.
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
