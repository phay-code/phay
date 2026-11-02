# phay-typing

Building blocks for representing and comparing types in a compiler or other
language tool. This crate supplies generic type operations, not a complete type
checker or phay's language-level types.

Types describe sets of possible values. A type `A` is a subtype of `B` when
every value in `A` also belongs to `B`. You can describe basic values, pairs,
functions, records, type variables, and parameterized recursive types. Combine
them with union (either type), intersection (both types), and complement
(values outside a type).

## Capabilities

- **Compare types:** check containment or semantic equivalence. When types
  contain variables, the relationship must hold under every shared assignment
  of those variables.
- **Solve constraints:** find variable replacements that make several subtype
  relationships hold together. This operation, called *tallying*, returns
  solution families one at a time and can protect selected variables from
  replacement.
- **Work with generics:** generalize a type over selected variables and
  instantiate it with supplied types or fresh variables. Generic parameters
  belong to the outermost type; this is rank-1 polymorphism.
- **Simplify results:** optionally reduce type representations and remove
  irrelevant parameters from tally solutions without changing their meaning.
- **Use record fields:** project possible values and absence separately, or
  describe immutable update, deletion, and right-biased concatenation.

## Configuration

Implement [`TypeConfig`](src/types.rs) to supply:

- Basic types and an exact test for whether a combination of included and
  excluded basic types is empty (`TypeBasic::conjunction_is_empty`). Basic
  types may contain or partially overlap one another.
- Variable and definition identities (`TypeVar` and `TypeDefId`).
- Compile-time record labels (`TypeConfig::Label`), with cloning, equality,
  and diagnostic formatting. Labels are field identities, not value types;
  neither hashing nor ordering is required.
- Sources of fresh variables and generated definition identifiers (`VarSource`
  and `DefSource`). Keep generated names distinct from consumer-chosen names.

Create a `TypeContext` with those sources. It owns the type storage and named
definitions; each `Dnfs` value is a copyable handle into that context. Do not
mix handles from different contexts. Handle equality compares stored
representations, not meaning; use `is_equivalent` to compare meaning.

## Example

Given a context configured for your language, narrowing a pair's first
component produces a subtype:

```rust
use phay_typing::types::{TypeConfig, TypeContext};

fn compare_pairs<T: TypeConfig>(ctx: &mut TypeContext<T>) {
    let a = ctx.fresh_var();
    let b = ctx.fresh_var();
    let alpha = ctx.var(a);
    let beta = ctx.var(b);
    let both = ctx.intersect(&alpha, &beta);
    let narrow = ctx.product(&both, &alpha); // (alpha & beta) x alpha
    let wide = ctx.product(&alpha, &alpha);  // alpha x alpha

    assert!(ctx.is_subtype(&narrow, &wide));
    assert!(!ctx.is_subtype(&wide, &narrow));
}
```

The reverse fails because `alpha` values need not belong to `beta`. These
checks do not choose replacements for either variable; use `tally` when that
is the task. See `TypeBasic`'s Rustdoc for concrete basic-type configurations.

## Records

Use `record` with `FieldType::required`, `FieldType::optional`, or `absent_field`.
For example, a required integer field must exist and contain an integer; an
optional integer field may instead be missing. An absent field must be missing,
not present with a nil value. `RecordOpenness::Open` permits arbitrary unlisted
fields, whereas `Closed` forbids them. Open records also permit labels that have
not yet been used in the context.

Record types support exact subtype/equivalence checks and tallying, including
Boolean exclusions, shared ordinary variables, and recursive definitions.
One substitution spans all fields and value kinds; selected variables can stay
protected. Construction, formatting, generic instantiation, substitution, and
variable collection also support records. The recursive-input requirements
below apply to records too.
Explicit `simplify` calls also reduce record field values and redundant Boolean
parts. A required empty field makes the record empty; an optional empty field
requires absence. Fields matching the open/closed default can disappear, but
exclusions and shared variable meanings stay exact. Handle equality remains a
representation comparison.

For a known label, `record_project` returns a `FieldType`: its `value_type`
describes possible present values and `may_be_absent` reports possible absence.
The consumer decides whether absence is an error, nil, or another language
behavior. Bottom input reports neither values nor absence.

`record_update` inserts or replaces a required field, `record_delete` requires
it to be absent, and `record_concat` gives present right-hand fields priority.
An optional right field falls back to the left when absent. These methods
reject possible non-record operands with `RecordOperationError::NotRecord`;
an unknown label is not an error.

Transformations return sound upper bounds, not always exact images. They
decompose Boolean exclusions first, then discard only outer requirements that
some additional field exists. Untouched nested constraints remain unchanged.
All operations forget outer variable membership while keeping variables in
fields; without row polymorphism, they cannot preserve an unknown record's full
polymorphic shape. Projection is exact for variable-free inputs, but can be
wider for polymorphic inputs. These approximations do not affect checking or
tallying. See `record_ops` Rustdoc for contracts and an example.

You can simplify operation results before displaying them. Simplification
preserves the computed upper bound; it does not recover precision already lost
by the operation. Formatting itself is read-only and does not simplify types
or unfold recursive definitions.

## Recursive inputs and limits

Register named definitions with `define` and construct references with
`reference`. Definition bodies may use only their declared parameters; pass
other variables explicitly as arguments.

Recursive checks require finitely many distinct component types after
unfolding and argument substitution (*regularity*), and every recursive cycle
must pass through a pair component, function component, or record field value
(*contractivity*). The crate does not validate these properties. Constraint
solving also requires a finite reachable
instantiated component graph. Merely unfolding an alias or processing record
presence/defaults does not guard a recursive cycle. See the `is_subtype` and
`Tally` Rustdoc for the precise input contracts.

Semantic operations can be expensive. Tallying supports incremental polling,
but its allowance is not a wall-clock timeout and does not interrupt every
individual operation. Keep reached definitions fixed during a query or while
pulling results from a tally cursor.

## Further reading

- [DETAILS.md](DETAILS.md): architecture, algorithm choices, differences from
  the papers, and annotated references.
- Rustdoc: API contracts and usage examples. Run
  `cargo doc -p phay-typing --open` from the workspace root.
- [Implementation notes](../../IMPLEMENTATION.md): unfinished work,
  limitations, and performance investigations.

## License

Licensed under either the [MIT License](../../LICENSE-MIT) or the
[Apache License, Version 2.0](../../LICENSE-APACHE), at your option.
