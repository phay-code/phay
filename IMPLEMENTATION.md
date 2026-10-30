# Implementation notes

Unfinished work, current limitations, and performance investigations for
`phay-typing`. The implemented architecture, design rationale, and paper
correspondence belong in [DETAILS.md](crates/phay-typing/DETAILS.md);
API contracts and local correctness arguments belong in Rustdoc.
Keep this note focused on work still worth pursuing, not completed changes,
test inventories, or historical benchmark logs.

## Planned work

1. Add immutable structural records with consumer-defined compile-time labels,
   required/optional/absent fields, open/closed constructors, ordinary variables,
   recursion, and known-label projection, update, deletion, and concatenation.
   Preserve exact subtyping and tallying; use the conservative operation
   approximation described in [the design mapping](crates/phay-typing/DETAILS.md#planned-record-extension).
   Defer computed keys, key-type partitions, typed defaults, and mutation. No
   cardinality changes to `TypeBasic` are needed.
2. Add row polymorphism later. Consider Castagna and Peyrot's *Polymorphic
   Records for Dynamic Languages* (2025), Laurent et al.'s *Revisiting Row
   Polymorphism for Set-Theoretic Types* (2026), and any relevant literature
   available then. The design is not yet selected.

### Record integration

No production record support is implemented yet. Follow the published row-free
rules mapped in `DETAILS.md`, not the later row-variable extensions. Remaining
implementation stages are:

1. Add configured labels, field descriptions, a record BDD arena, and structural
   traversals through substitution, references, and variable collection.
2. Add exact record subtyping and independent constraint normalization using
   lazy paths/partitions and full-type variable bounds. Connect the independent
   membership fixtures to production queries once records can be constructed.
3. Complete recursive search and tallying integration, including record guards,
   scoped ancestors, protected variables, saturation, and generated definitions.
4. Add known-label operations and their soundness checks. Derive positive
   operation forms on demand; forget only their outer existence requirements
   for update/deletion/concatenation, never negative or nested constraints.
5. Complete simplification, rendering, and the corresponding documentation.

When adapting Section 3.3.1 of the linked 2026 row paper, retain the existing
`Normalizer::isolate` bound directions: `A & R` empty gives `A <= ~R`, whereas
`~A & R` empty gives `R <= A`. The displayed negative-variable lower bound in
the author's PDF appears to add an extra complement to `R`; this is not an
author-confirmed erratum. Use the direct Boolean equivalence and the existing
normalizer rather than copying that display literally. A kind-local upper
bound must complement the full-type embedding, leaving other kinds available.

The finite tagged record fixtures are independent membership checks, not a
proof of record subtyping/tallying completeness. Add independent recursive and
fair-search checks during integration; finite sample agreement does not replace
the published semantic argument or the existing input contracts.

### Solution postprocessing

1. Add optional removal of duplicate or subsumed solution families.
2. Then investigate reducing multiple meaningful parameters to a smaller
   equivalent parameterization.

Both must preserve the complete solution family and remain outside the
independent solvability core. Removing irrelevant parameters and simplifying
individual replacements are already separate, explicit operations; neither
addresses these family-level tasks.

### Language-facing presentation

Decide which presentation responsibilities belong in the consumer before
designing a language-facing layer. Consumer-oriented primitives may be more
useful than a fixed presentation. Do not assume phay-specific syntax or
geometry/CAD requirements in this generic crate.

### Additional simplification

Constructor factoring is not part of the current fixed local candidate set.
Inspect actual results before selecting further rules. Preserve equivalence
under shared variable assignments, not merely the existence of some satisfying
substitution, and keep simplification optional.

## Performance investigations

### Boolean expansion and atom ordering

Complement and the equal/earlier-right-root cases of difference still
materialize lazy branches locally. Investigate remaining expansion without
forcing whole-graph normalization. Atom ordering should change only if measured
graph sizes or traversal costs justify it.

Self-intersection of `OR_i (a_i & b_i)` still emits quadratically many redundant
positive clauses under blocked atom ordering; interleaving gives linear paths
in that fixture. Cross terms are not globally simplified. The targeted control
is `adversarial_self_intersection_of_paired_unions_avoids_exponential_expansion`
in [bdd.rs](crates/phay-typing/src/bdd.rs). This is not evidence that all
intersections can be made linear.

### Incremental bound merging

The saturation fixture `L <= alpha <= U`, with
`L = OR_i (Int x tag_i)` and `U = Int x OR_i tag_i`, has linear continuation
work but quadratic intermediate allocation from incremental lower-bound unions.
It needs only one consistency check in the compatible/protected case, not
repeated propagation rounds. At 64 arms the final lower-bound outer BDD has
64 reachable nodes, but historical intermediate nodes remain in append-only
storage; final graph size alone hides the allocation cost.

Use `adversarial_large_union_bounds_preserve_correlations_and_protection` in
[saturate.rs](crates/phay-typing/src/constraints/saturate.rs) to investigate.
Preserve variable correlations and all protected/substitutable outcomes. Measure
allocations before semantic-equivalence assertions add their own work.

### Ancestor matching and retained search state

The exact containment cache does not recognize alpha-equivalent queries or
distinct lazy BDD structures with the same meaning. Broader matching is deferred
unless profiling shows enough repeated work to justify its cost. Do not obtain
semantic cache keys by normalizing whole BDDs.

Iterative deepening recomputes shallow paths and unfinished independent matches.
Retaining more work is a possible investigation, not an implemented feature.
Any retained conditional emptiness proof would need its assumption dependencies
tracked; an independent containment fact alone does not prove emptiness.
Preserve fair sibling exploration, immutable variable order/protection, and
branch scopes. Polling still does not interrupt freshening, individual Boolean
operations, consumer predicates, or extraction of a ready tally solution, so
continuation allowances are not wall-clock responsiveness guarantees.

### Path-local substitution

Step 4 of subtyping eagerly rebuilds constructor components once per path to
replace each negative top-level variable `alpha` with `~beta` for a fresh
`beta`. If profiling identifies significant retained allocation here, investigate
a path-local signed substitution environment instead of immediate rewriting.

Such an environment would swap variable polarity when traversing substituted
components while Boolean operations could retain the original handles. It must
be mandatory throughout recursive semantic emptiness: accepting an optional
environment or defaulting to an empty one could silently inspect an unsubstituted
component. Consider a private wrapper pairing the type handle with its environment
at every recursive entry point. Do not implement this without a measured need
and an API that enforces propagation.

### Captured property-test seeds

These seeds exercise `subtype::tests::product_intersection_is_componentwise`.
All completed after the existing pruning, caching, and requirement-ordering
changes; they are replay inputs, not currently failing tests.

| Seed | Investigation status |
| --- | --- |
| `12360164371361046317` | The dominant case is captured by `product_intersection_slow_seed_case_is_componentwise` and `product_ancestor_containment_from_slow_seed_has_bounded_normalization`; redundant product proofs were pruned. |
| `5572990300151731535` | The dominant case is captured by `product_intersection_repeated_containment_uses_original_seed_handles` and `ordered_product_ancestor_requirements_reject_the_slow_seed_without_branch_explosion`; caching and ordering avoid repeated/irrelevant work. |
| `6798954037298392076` | A previous full replay timed out and later completed after the same changes, but its dominant individual case has not been profiled. Do not infer its cause from the aggregate speedup. |

Replay a chosen seed from the workspace root:

```sh
PROPTEST_RNG_SEED=6798954037298392076 cargo test -p phay-typing subtype::tests::product_intersection_is_componentwise -- --exact
```

For new outliers, record the seed, command, build/profile, elapsed time, and
outcome before investigating. An external timeout does not produce a proptest
regression case. Distinguish BDD growth, redundant finite proof enumeration,
repeated matching, and unfair exploration rather than assuming one cause.
Profile the generated ancestor-containment query as well as the original
inequality: their costs can differ substantially.

Use `cargo test adversarial_` for the existing deterministic size/work controls.
Keep large fixtures lazy; only small controls should deliberately demonstrate
ordinary-BDD expansion. Allocation/path/continuation counts are stronger
regression evidence than one-off elapsed times, and compact storage does not
guarantee cheap exhaustive traversal.
