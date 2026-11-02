# Public API conformance tests

`public_api.rs` is one Cargo integration-test target, compiled as a separate
crate against `phay_typing`'s public API. It cannot access private implementation
items. Do not include production source by path, import `src/testing.rs`, or add
test-only public hooks. Existing inline unit tests retain responsibility for
implementation invariants and internal allocation/search budgets.

Run from the workspace root:

```sh
cargo test -p phay-typing --test public_api
```

Normal `cargo test` and the workspace CI commands include this target.

## Current scope

The target exercises public subtyping, solving, substitution, generics, variable
queries, and simplification, as well as its own configurations and generators.
Generated inputs are finite; hand-built equations also exercise recursive solver
outputs. Independent models cover the ground fragments specified below.
Recursive input generators and broader stateful workflows remain planned.
Constructor-dispatch checks still test only the adapter, not semantic correctness.

Behavioral groups:

- `cases/subtyping.rs`: Boolean laws, constructed subtype chains, constructor
  variance, presence/default rules, positive and negative examples, basic-type
  semantics, renaming, and independence from registration order/unrelated
  definitions. The basic bit-set checks use the consumer's known semantics;
  the general laws do not constitute an independent subtype oracle.
- `cases/substitution.rs`: simultaneous replacement against independently
  rewritten syntax, rebinding, unmapped variables, composition, Boolean laws,
  preservation of constructed subtyping, and a finite reference-argument case.
- `cases/generics.rs`: parameter selection/order, keep-free behavior, explicit
  arguments, fresh independent instances, free and meaningful variables, and
  incorrect argument counts. Source observations identify returned names without
  assuming the library requests them in quantified-parameter order.
- `cases/simplification.rs`: equivalence under shared variable assignments,
  retained dependencies, selected reductions/nonreductions, and unchanged finite
  definitions. Neither canonical handles nor one-pass idempotence are required.
- `cases/solving.rs`: returned-family soundness, sampled parameter assignments,
  independently rewritten syntax witnesses for every constructor, shared bounds
  and contradictions, protection, polling, cursor independence, postprocessing,
  and generated-definition lifetime. Known witnesses require a result; arbitrary
  inputs check returned results without claiming completeness. Fully protected
  queries cross-check existence against public subtyping. Direct and one-step
  polling must both retain two constructed product witnesses; family membership
  is cross-checked with another public solve, not an independent oracle.
- `cases/models.rs`: independent ground data and first-order arrow expectations,
  generated mixed queries, explicit catalogs, and all basic-type pairs.
- `cases/bdd.rs`: exhaustive three-atom truth tables and Boolean operations.
- `cases/bounded_solving.rs`: exhaustive bounded input assignments and solution
  family images, before and after solution postprocessing.

Extremes, generalization round trips, explicit argument replacement, and
simplification visit every constructor root in each generated case. Substitution
also visits every root with explicit free and bound variables, in addition to
arbitrary mixed syntax. Relationships are constructed rather than obtained by
filtering random pairs for a convenient premise. These checks still compare
meaning through public library APIs, so shared bugs can escape them.

Support modules:

- `support/config.rs`: consumer identities, basic-type semantics, and observable
  name sources, including the variables and definition identifiers they return.
  The bit-set family supports empty, overlapping, and contained basic types.
  The separate Number/Integer/Text hierarchy satisfies the public containment
  helper's stronger requirements. Neither family is phay's language.
- `support/syntax.rs`: owned finite syntax lowered using public constructors.
  The basic family is configurable. Syntax traversal does not inspect library
  storage or decide subtype relationships. Simultaneous syntax replacement
  supplies expected input trees without using library substitution.
- `support/strategies.rs`: every finite syntax variant, with mixed nesting,
  both variable classifications, explicit compound-root strategies, smaller
  operands, binding sequences, bounded constraint sets, and deterministic
  constructor cases.
- `support/checks.rs`: public equivalence assertions and per-group failure
  persistence, preserving environment-controlled case counts and seeds.
- `support/models/`: independent membership models using owned syntax, with no
  library normalization, subtyping, or solving calls.
- `support/solving.rs`: shared cursor traversal with explicit search budgets.

The mixed strategy has maximum edge depth three and at most four children per
node (four explicit record labels), hence at most 85 type occurrences. The
`prop_recursive` desired size is a sampling target, not this hard limit.
Record shrinking removes fixed label slots or shrinks their values/flags; it
cannot create duplicate labels. Generated syntax uses only consumer-chosen
variable names, leaving the generated namespace exclusively to the name sources.

Multi-input laws generally use depth-two operands (at most 21 type occurrences
each). The properties can build larger expressions from those operands,
especially through substitution. These bounds are input-generation limits,
not claims about library allocation or semantic search complexity.

Arbitrary constraint sets have zero to three inequalities with depth-one operands
(at most five occurrences per side). Constructor-root witness cases wrap such
operands and use depth-one replacements in a disjoint protected namespace;
shrinking preserves the witness construction. Shared-interval and fully protected
queries use depth-two operands. These general solving properties sample bottom,
top, and heterogeneous parameter choices, not every member of a family.

Reference/recursive input generators and broader stateful workflows are planned.
Hand-built reference and recursive-output cases do not replace those features.
Bounded labels and basic families do not establish coverage of arbitrary
configurations.

## Independent models and exhaustive domains

The data model supports variable-free, reference-free Boolean combinations of
basics, pairs, and records with arbitrary finite nesting. It recursively groups
child values by membership in the query's component types, retaining one value
per group. Records enumerate missing/present fields at every mentioned label and
one additional unmentioned field. Four basic regions and an opaque function
representative cover the other observable cases. This construction covers every
membership pattern of the query, rather than assuming shallow samples exhaust
the value universe. Typed arrows and variables are rejected.

The separate first-order arrow model has two basic input regions and three
output regions (the same two basics and everything else). For each input region,
it enumerates refusal or acceptance with each output subset: 81 function
summaries in total. Acceptance with no returned values permits divergence;
refusal distinguishes domain coverage from output requirements. Outer Boolean
formulas also observe four basic regions and one non-function composite case.
This is not a model of nested function types, arbitrary domains, or variables.

Generated data inputs have depth two, two record labels, and at most seven
occurrences. Arrow inputs have two outer Boolean levels (maximum total depth
four and 19 occurrences). Their shrink/backtrack checks preserve these fragments.
Each generated query gets an exact model answer, but generation does not exhaust
the syntax space. Deterministic checks do exhaust these explicit domains:

- All 256 basic pairs, plus all nine pairs in the separate hierarchy.
- All 10,816 ordered pairs in a 104-syntax data catalog: 52 extremes, basics,
  products, and records, plus their complements.
- All 4,096 ordered pairs of 32 first-order arrow atoms and their complements.
- All 256 Boolean functions of three BDD atoms, all 65,536 ordered operand pairs,
  and all eight truth assignments. Normalized-handle equality is required only
  where the BDD API promises it; stored graph shapes are not exhausted.
- All 241 ordered constraint sequences of length zero to two from 15 templates,
  with two input variables bounded to subsets of two basic regions. Each query
  checks all 16 input assignments and enumerates every bounded family instance,
  in raw, simplified, cleaned, and simplified-then-cleaned modes. Templates
  include Boolean, pair, record, and first-order arrow constraints.

For bounded solver coverage, family parameters and inputs without bindings each
range over the four basic subsets. Restricting a parameter to these regions
preserves its basic memberships; constructors cannot inspect children when the
observed value is basic. Enumeration therefore covers the family images in this
domain, not just selected endpoints. Expected solutions use the independent
ground models. Replacement handles are opaque, so decoding their basic subsets
still uses public comparisons; that observation step is not an independent
replacement interpreter. No result establishes unrestricted solver completeness.

## Public API coverage matrix

This matrix assigns all public API groups a test responsibility. **Harness**
means only setup/adapter checks exist. **Behavioral** identifies implemented
contract/property checks, not complete coverage of the row. **Planned** means
the behavior has no tests in this integration target yet; existing internal
tests are not counted here. Remaining groups will live under `cases/`.

Expectation kinds:

- **Contract/law:** a documented result or relationship between public calls.
- **Cross-check:** agreement between different public library APIs; shared bugs
  remain possible.
- **Model:** an independently computed expected answer for a stated fragment.
- **Exhaustive:** every case in an explicitly bounded domain, not a claim about
  arbitrary types or infinite solution families.

| Public API | Group and behavior | Expectations | Current status |
| --- | --- | --- | --- |
| `TypeConfig`, `TypeVar::is_free`, `TypeDefId` | Configuration: compile with equality-only identities, independent free/bound status, and colliding diagnostic names | Contract | Harness configurations compile; classification and label fixtures checked |
| `VarSource::fresh`, `DefSource::fresh` | Configuration/definitions: unique generated namespaces and observable consumer callbacks | Contract | Harness source checks; behavioral fresh-instance, solver parameter, and generated-definition checks |
| `TypeBasic::conjunction_is_empty` | Configuration/subtyping: exact consumer semantics, including overlaps and empty basics | Model, exhaustive | Harness predicate checked against direct membership |
| `TypeBasic::{is_subtype_of, overlaps}` | Configuration/subtyping: default pairwise queries agree with the consumer model | Model, exhaustive | Independent exhaustive checks for all pairs in both configurations |
| `TypeBasic::containment_conjunction_is_empty` | Configuration/subtyping: hierarchical configuration, without applying the helper to partial overlaps or finite covers | Model, exhaustive | Harness hierarchy checked over every positive/negative subset |
| `TypeContext::{new, fresh_var, fresh_def_id}` | Configuration/definitions: construction, source calls, identifier reservation and collisions | Contract | Harness construction/source smoke checks; full contracts planned |
| `TypeContext::{top, bottom, basic, var}` | Subtyping/construction: all value kinds, basics, variables, extremes, kind disjointness | Contract/law, model | Behavioral finite laws and counterexamples; bit-set and hierarchy cases |
| `TypeContext::{product, arrow, record}` | Subtyping/construction: variance, mixed nesting, fields/defaults, empty components, function divergence and domain requirements | Contract/law, model for supported fragments | Behavioral laws; independent ground data and first-order arrow models; nested arrows/variables outside model scope |
| `RecordOpenness`, `FieldType::{required, optional}`, `FieldType` fields, `TypeContext::absent_field` | Records/construction: required/optional/absent/impossible combinations, open/closed defaults, duplicate labels | Contract/law, model | Behavioral presence/default checks and independent ground record model; duplicate-label errors planned |
| `TypeContext::{union, intersect, not, diff}` | Subtyping: Boolean laws, full-type complements, cross-kind combinations | Contract/law, model | Behavioral laws and independent ground-fragment model checks |
| `TypeContext::{is_subtype, is_equivalent}` | Subtyping: positive and negative cases, shared variables, recursive definitions, independent construction orders | Contract/law, cross-check, model, exhaustive | Behavioral finite comparisons and independent ground models/catalogs; recursive input generation planned |
| `TypeContext::{free_vars, meaningful_vars, is_meaningful}` | Variables/generics: classification versus semantic relevance, negative and recursive occurrences | Contract/law, cross-check, model | Behavioral finite queries, order/filtering and bottom-replacement cross-checks; recursive cases/models planned |
| `Substitution::{new, default, bind, bindings}`, `TypeContext::{substitute, compose}` | Substitution: simultaneous replacement, rebinding, unmapped variables, composition, every constructor and reference argument | Contract/law, model | Behavioral syntax-backed substitution, composition, shared-variable and finite-argument checks; recursive references planned |
| `Polytype::{quantified, clone}`, `TypeContext::{generalize, instantiate, instantiate_at}` | Generics: keep-free selection, argument order, fresh instances, round trips, incorrect arity | Contract/law, cross-check | Behavioral finite properties and arity error; recursive/reference workflows planned |
| `TypeContext::{define, definition, reference}` | Definitions: declared dependencies, arguments, aliases, guarded recursion, redefinition between completed queries, reached invalid references | Contract/law, cross-check | Behavioral finite argument/body-preservation cases; broader definition/error/recursive workflows planned |
| `Constraint` fields, `TypeContext::tally` | Solving: shared constraints, protection, empty/contradictory/known-satisfiable inputs, lazy construction | Contract/law, cross-check, model | Behavioral bounded random inputs, syntax witnesses, intervals, constructor conflicts, free/bound/generated protection, lazy source observations |
| `Tally::{next, poll_next}` | Solving: sound results, bounded-domain coverage, suspension, exhaustion, independent cursors, early drop | Contract/law, cross-check, model, exhaustive | Behavioral workflows; exhaustive two-region family images against independent expectations for the stated constraint grammar |
| `TallySolution::{substitution, parameters, into_parts}` | Solving: usable family parameters, binding domains, generated definitions and lifetime after cursor drop | Contract/law, cross-check | Behavioral sampled instantiation, metadata, solved-substitution stability, pair/record recursive outputs and lifetime after result/cursor drop |
| `TallySolution::{simplify_replacements, cleanup_parameters}` | Solving/simplification: unchanged families and definitions, retained binding domains, irrelevant parameters | Contract/law, cross-check, exhaustive for specified fragments | Behavioral preservation plus exhaustive bounded family images in four processing modes |
| `TypeContext::simplify` | Simplification: equivalent output, retained dependencies, unchanged definitions, no canonical-handle requirement | Contract/law, cross-check, model | Behavioral finite preservation and ground-model query answers; recursive input cases planned |
| `TypeContext::{record_project, record_update, record_delete, record_concat}` | Records: concrete field behavior, error cases, exact projection where promised, conservative transformation results | Contract/law, model | Planned |
| `RecordOperationError::{NotRecord, fmt, source}` | Records/presentation: public error matching and standard error/display behavior | Contract | Planned |
| `TypeContext::{display, tree}`, `RenderedDnfs`, `RenderedDnfTrees`, public `Debug` implementations | Presentation: documented formatting, nested-depth limits, named references, read-only behavior; do not require canonical output | Contract | Rendering smoke check only; full contracts planned |
| Public handle/data traits (`Dnfs`, `FieldType`, `RecordOpenness`, `Constraint`, `RecordOperationError`) | Construction/presentation: copy/clone and representation equality/hash where available, without inferring semantic equality | Contract; derived mechanics need no separate algorithm oracle | Lowering copies and compares handles; other smoke checks planned |
| `BddContext::{new, default, top, bottom, atom}` | BDD: terminals, equality-based atom identities, context-local handles | Contract, model | Equality-only atoms and terminals exercised by exhaustive truth-table checks |
| `BddContext::{union, intersect, not, diff, normalize}` | BDD: truth-table semantics and Boolean normalization | Model, exhaustive | Exhaustive three-atom truth functions and operand pairs; not all stored graph shapes |
| `BddContext::{node_atom, high, lazy, low, node_count}` | BDD: public inspection contracts and documented terminal panics | Contract, model | Public branches independently evaluated against truth tables; count/panic contracts planned |
| `BddContext::{display, tree}`, `Rendered`, `RenderedTree`, `Bdd` handle traits | BDD/presentation: formula/tree behavior, no hidden type-atom semantics or semantic-equality claims | Contract | Planned |

Across the planned semantic groups, exercise basics, variables, top/bottom,
products, arrows, records, Boolean operators, and mixed nesting. Definitions and
recursion need separately validated generators. A model must state the fragment
for which its representatives are exhaustive; depth-limited sampling alone
cannot prove containment or absence of solutions. Full arrow modeling is not a
prerequisite for arrow contract/law coverage.

## Failure handling and boundaries

Use proptest's failure persistence, not just successful random runs. Each group
saves to its own `tests/proptest-regressions/<group>.txt`; Cargo runs the target
with the package as its working directory. `PROPTEST_CASES` and
`PROPTEST_RNG_SEED` can adjust/replay these tests using normal proptest settings.
Keep important minimized failures as readable regression tests as well.

Compare semantic results through the appropriate contracts, not private BDD
storage, exact generated names, or unpromised family counts/order. A public API
cross-check is not an independent model. Budget exhaustion must be a test
failure, never silently treated as a negative semantic answer. Mixing contexts
and invalid recursive graphs are unsupported inputs, not expected rejection
tests. Error tests must account for documented short-circuiting of unused
references.

Solver cursors have per-query limits of 65,536 continuation steps and 256 returned
families; one-step polling has a 65,536-call limit. Exceeding a limit fails the
test. These are test search budgets, not exhaustive semantic domains or timeouts:
individual type operations and ready-solution construction remain unpreempted.
Known-witness constructor cases request only the first family. Draining arbitrary
small queries checks every returned family, not coverage of every possible input
solution. Data-model queries allow 100,000 candidate values; bounded
solver checks allow 65,536 family instances per query/processing mode. Exhaustion
fails the test rather than weakening an expected answer. These limits do not
change the exhaustive domains described above.
