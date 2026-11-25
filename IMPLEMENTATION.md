# Implementation notes

Unfinished work, current limitations, and performance investigations for phay.
Architecture and design rationale belong in each crate's `DETAILS.md`,
including [phay-typing's paper correspondence](crates/phay-typing/DETAILS.md);
API contracts and local correctness arguments belong in Rustdoc.
Keep this note focused on work still worth pursuing, not completed changes,
test inventories, or historical benchmark logs.

## Syntax front end

Diagnostics in `phay-syntax` provide structured syntax errors and short messages,
but no source excerpts, line/column conversion, or terminal/editor rendering.
Add the remaining type grammar beyond references, unions, intersections,
definitions, tuples, records, function types, and string and numeric
singleton types and standalone annotations with optional type parameters.
Expression parsing recognizes scalar literals, names, grouping, tuples,
records, blocks, and function expressions with left-to-right projection and call chains,
unary negation, and arithmetic/comparison/equality/boolean binary operators,
including in `def`/`let` initializers. Add other expression forms. Source files,
blocks, and module and ruleset bodies share a statement list grammar. Which items
are permitted in each context and how module names and members resolve belong
to later validation and name resolution.
Define axiom payload syntax. The current item accepts only the `axiom` keyword.
Improve record-pattern field recovery so a missing subpattern does not consume
a later field name. Complete record patterns before adding branching syntax.
Keep recovery local as more grammatical contexts become available; the standalone
type, type-definition, annotation, expression, pattern, and value-declaration
entry points reject additional significant input rather than parsing another
construct.
Annotation recovery still uses type-local synchronization after a type starts.
For example, `def x: A | = value` can absorb the initializer marker while
recovering the missing union operand. Investigate context-aware synchronization
that preserves declaration boundaries without changing valid type-definition bodies.
Parameter constraints are not implemented.
Parameter binding, duplicate declarations, and the semantic "forall" treatment
of type-definition and annotation parameters belong to later compiler stages, as
do polymorphism restrictions, enum variant scoping, and restrictions on
declarations in inappropriate type positions.
Implement the intended value-binding rules: `def` declares statically resolved
constants/functions and permits recursion and mutual recursion; `let` declares
immutable lexical values visible only after declaration, with nonrecursive
initializers and no let-polymorphism. Syntax parsing enforces none of these rules
and retains polymorphic `let` annotations for later rejection.

Implement block evaluation separately from parsing:

- The compiler hoists and evaluates `def` declarations. They do not supply the
  block's result.
- A `let` statement yields unit, and an expression statement yields the
  expression's value. The last `let` or expression supplies the block's value.
  Empty blocks and blocks containing only `def` declarations yield unit.
- A trailing semicolon does not discard a statement's value.

Record property uniqueness, openness-marker placement and multiplicity, and
property/type binding also belong to semantic analysis.
Record-value duplicate-field rules and field binding likewise belong to semantic
analysis.
The same applies to record-pattern field uniqueness and openness-marker placement
and multiplicity. Parsing does not match fields or bind pattern names.
String literal decoding and singleton-type interpretation belong to later stages.
Literal expressions likewise retain spelling without decoding or evaluation.
Numeric conversion and rational zero-denominator validation also belong to later
compiler stages.
Define operator operand and result types, whether division produces exact
rationals, and how remainder behaves for negative operands. Check for zero
divisors outside the syntax parser. Implement short-circuit evaluation for `&&`
and `||` when evaluation is available. Diagnose invalid unparenthesized
comparison and equality chains above syntax parsing, using explicit grouping
to distinguish them from parenthesized expressions. Unary `+`, logical `!`, and
bitwise operators remain unsupported.
Receiver support for projection and calls, call arity checks, and whether a
name segment or projection accepts type arguments belong to later stages.

Type parsing limits active recursive constructs to 64: argument lists,
tuple and record interiors, definition bodies, and function return
types share the budget. Supporting deeper valid types requires revisiting that
limit or replacing recursive recognition; rejected text is retained and skipped
iteratively.
Expression and pattern group interiors, explicit blocks, and function bodies
share a separate 64-level limit. Rejected groups and bodies remain under error
nodes.
Postfix and operator chains do not consume recursive depth.
See [the syntax design](crates/phay-syntax/DETAILS.md) for boundaries.

## Planned typing work

1. Add row polymorphism later. Consider Castagna and Peyrot's *Polymorphic
   Records for Dynamic Languages* (2025), Laurent et al.'s *Revisiting Row
   Polymorphism for Set-Theoretic Types* (2026), and any relevant literature
   available then. The design is not yet selected.

Computed keys, key-type partitions, typed defaults, and mutation remain deferred.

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

### Public API conformance

Extend the external suite beyond the explicit fragments in
[the test guide](crates/phay-typing/tests/README.md) when new behavior requires it.
Continue reviewing mutation survivors and retained fuzz failures for missing
consumer assertions. Current independent models do not interpret arbitrary
nested arrows, polymorphic replacements, or recursive semantics; public
cross-checks can share implementation bugs. Keep internal regressions and avoid
treating bounded coverage as unrestricted completeness.
Public coverage for general existential ancestor matching and erased matching
variables remains incomplete; the focused CI mutation gate does not cover those
gaps.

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
in [the BDD module](crates/phay-typing/src/bdd/mod.rs). This is not evidence that all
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
[the saturation module](crates/phay-typing/src/constraints/saturate/mod.rs) to investigate.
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
