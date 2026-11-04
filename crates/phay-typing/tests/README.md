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
Inputs include finite syntax, guarded recursive graph recipes, and stateful
definition workflows. Independent models cover the ground fragments specified
below; recursive checks use laws and public API cross-checks. Constructor-dispatch
checks still test only the adapter, not semantic correctness.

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
- `cases/recursive.rs`: generated recursive inputs, unfolding and renaming,
  argument substitution/composition, generics, relevance, simplification, and
  usable solver results. Recipe invariants are checked separately from queries.
- `cases/workflows.rs`: live references and aliases across completed queries,
  redefinition, saved value handles, simplification, solving, rendering, and
  unrelated definitions, checked against a ground definition model.
- `cases/records.rs`: exact bounded projection, transformation witnesses,
  right-biased concatenation, defaults, variable precision limits, recursive
  fields, and operation errors. General transformations are upper bounds.
- `cases/contracts.rs`: dependency/arity errors, fresh-ID reservation/collisions,
  mutually recursive reservations, duplicate labels, and public data traits.
- `cases/presentation.rs`: documented notation, depth limits, diagnostic name
  collisions, read-only observations, BDD counts, and terminal-inspection panics.
- `cases/campaigns.rs`: retained fuzz seeds and deterministic byte smoke tests
  using the same assertions as the libFuzzer targets.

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
- `support/recursive.rs`: bounded recursive recipes with fixed arity, guarded
  edges, parameter permutations, and acyclic entry aliases.
- `support/campaigns.rs`: total bounded byte decoders and reusable model/law checks.

## Input generation and workflows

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

Recursive recipes have one to three guarded definitions and zero to two entry
aliases. Each definition declares two parameters, including a non-free one.
Every cyclic edge is beneath a pair component, either function component, or a
required/optional record field value. Recursive arguments only preserve or swap
the two parameters, so a fixed argument pair reaches at most two instantiations
per definition; finite payloads cannot create growing argument types. Aliases
form a chain into the guarded graph. Targets are rebuilt after shrinking so
they stay in range. Structural checks and shrink/backtrack tests validate the
recipe's closure, arity, regularity, and contractivity independently of semantic
queries. This does not cover arbitrary recursive graphs or provide an independent
recursive semantic oracle.

Stateful traces use three initially defined ground slots and one alias pointing
to a slot. Every trace retains a four-action query/redefinition prefix and has
up to 12 additional actions. Ground bodies cannot introduce alias cycles or
undeclared dependencies, and every cursor completes before a used definition
changes. The model checks both live references and saved non-reference values.
Shrinking preserves the prefix, defined slots, and valid ground bodies. Bounded
labels, graph shapes, and basic families do not cover arbitrary configurations
or operation histories.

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

Record-operation properties restrict each generated ground source to closed
records with two optional basic-valued fields. The independent data model
classifies all 25 missing/value combinations. Projection must match these
observations exactly. Updates, deletions, and all pairs of input records for
concatenation produce concrete expected output witnesses; the operation's result
must include them. This tests soundness, not exactness of general transformations.
Separate cases cover open defaults, variable-induced widening, and recursive
field values outside this finite witness domain.

## Public API coverage matrix

This matrix assigns all public API groups a test responsibility. Statuses identify
implemented checks, not complete coverage of every behavior or input in the row.
Existing inline unit tests are not counted here.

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
| `TypeContext::{new, fresh_var, fresh_def_id}` | Configuration/definitions: construction, source calls, identifier reservation and collisions | Contract | Construction/source observations, reserved/registered/forward-reference collisions, and recovery after rejected IDs |
| `TypeContext::{top, bottom, basic, var}` | Subtyping/construction: all value kinds, basics, variables, extremes, kind disjointness | Contract/law, model | Behavioral finite laws and counterexamples; bit-set and hierarchy cases |
| `TypeContext::{product, arrow, record}` | Subtyping/construction: variance, mixed nesting, fields/defaults, empty components, function divergence and domain requirements | Contract/law, model for supported fragments | Behavioral laws; independent ground data and first-order arrow models; nested arrows/variables outside model scope |
| `RecordOpenness`, `FieldType::{required, optional}`, `FieldType` fields, `TypeContext::absent_field` | Records/construction: required/optional/absent/impossible combinations, open/closed defaults, duplicate labels | Contract/law, model | Presence/default checks, independent ground record model, duplicate-label rejection, and record-operation outcomes |
| `TypeContext::{union, intersect, not, diff}` | Subtyping: Boolean laws, full-type complements, cross-kind combinations | Contract/law, model | Behavioral laws and independent ground-fragment model checks |
| `TypeContext::{is_subtype, is_equivalent}` | Subtyping: positive and negative cases, shared variables, recursive definitions, independent construction orders | Contract/law, cross-check, model, exhaustive | Finite and generated recursive comparisons; independent ground models/catalogs; live definition workflows |
| `TypeContext::{free_vars, meaningful_vars, is_meaningful}` | Variables/generics: classification versus semantic relevance, negative and recursive occurrences | Contract/law, cross-check, model | Finite/recursive collection, filtering, and relevance cross-checks, including forwarded but irrelevant parameters; no independent polymorphic oracle |
| `Substitution::{new, default, bind, bindings}`, `TypeContext::{substitute, compose}` | Substitution: simultaneous replacement, rebinding, unmapped variables, composition, every constructor and reference argument | Contract/law, model | Syntax-backed replacement/composition for finite and recursive reference arguments, with unchanged definition bodies |
| `Polytype::{quantified, clone}`, `TypeContext::{generalize, instantiate, instantiate_at}` | Generics: keep-free selection, argument order, fresh instances, round trips, incorrect arity | Contract/law, cross-check | Finite and recursive argument/instantiation workflows, observed fresh names, irrelevant parameters, and arity errors |
| `TypeContext::{define, definition, reference}` | Definitions: declared dependencies, arguments, aliases, guarded recursion, redefinition between completed queries, reached invalid references | Contract/law, cross-check | Closure/arity errors, unused/positional parameters, returned metadata, guarded graphs, aliases, and modeled redefinition workflows |
| `Constraint` fields, `TypeContext::tally` | Solving: shared constraints, protection, empty/contradictory/known-satisfiable inputs, lazy construction | Contract/law, cross-check, model | Finite and recursive witnesses, shared bounds/conflicts, protection, lazy source observations, modeled definition workflows, and reached-reference errors |
| `Tally::{next, poll_next}` | Solving: sound results, bounded-domain coverage, suspension, exhaustion, independent cursors, early drop | Contract/law, cross-check, model, exhaustive | Behavioral workflows; exhaustive two-region family images against independent expectations for the stated constraint grammar |
| `TallySolution::{substitution, parameters, into_parts}` | Solving: usable family parameters, binding domains, generated definitions and lifetime after cursor drop | Contract/law, cross-check | Behavioral sampled instantiation, metadata, solved-substitution stability, pair/record recursive outputs and lifetime after result/cursor drop |
| `TallySolution::{simplify_replacements, cleanup_parameters}` | Solving/simplification: unchanged families and definitions, retained binding domains, irrelevant parameters | Contract/law, cross-check, exhaustive for specified fragments | Behavioral preservation plus exhaustive bounded family images in four processing modes |
| `TypeContext::simplify` | Simplification: equivalent output, retained dependencies, unchanged definitions, no canonical-handle requirement | Contract/law, cross-check, model | Finite/recursive preservation, ground-model query answers, and repeated calls across definition changes |
| `TypeContext::{record_project, record_update, record_delete, record_concat}` | Records: concrete field behavior, error cases, exact projection where promised, conservative transformation results | Contract/law, model | Independent bounded projection/images; defaults, right priority, bottom/error cases, variable precision limits, and recursive fields |
| `RecordOperationError::{NotRecord, fmt, source}` | Records/presentation: public error matching and standard error/display behavior | Contract | Error matching, display/source, and both concat operands validated even when the other is bottom |
| `TypeContext::{display, tree}`, `RenderedDnfs`, `RenderedDnfTrees`, public `Debug` implementations | Presentation: documented formatting, nested-depth limits, named references, read-only behavior; do not require canonical output | Contract | Notation and exported views, depth limits, unresolved/unfolded-reference boundaries, diagnostic collisions, source/definition observations |
| Public handle/data traits (`Dnfs`, `FieldType`, `RecordOpenness`, `Constraint`, `RecordOperationError`) | Construction/presentation: copy/clone and representation equality/hash where available, without inferring semantic equality | Contract; derived mechanics need no separate algorithm oracle | Public copy/clone/equality/hash/debug smoke checks and saved-handle workflows |
| `BddContext::{new, default, top, bottom, atom}` | BDD: terminals, equality-based atom identities, context-local handles | Contract, model | Equality-only atoms and terminals exercised by exhaustive truth-table checks |
| `BddContext::{union, intersect, not, diff, normalize}` | BDD: truth-table semantics and Boolean normalization | Model, exhaustive | Exhaustive three-atom truth functions and operand pairs; not all stored graph shapes |
| `BddContext::{node_atom, high, lazy, low, node_count}` | BDD: public inspection contracts and documented terminal panics | Contract, model | Truth-table branch evaluation, terminal panics, empty/count/retention observations, and read-only inspection |
| `BddContext::{display, tree}`, `Rendered`, `RenderedTree`, `Bdd` handle traits | BDD/presentation: formula/tree behavior, no hidden type-atom semantics or semantic-equality claims | Contract | Public notation/views, read-only node counts, saved atoms, and handle-trait smoke checks |

When extending these groups, exercise basics, variables, top/bottom, products,
arrows, records, Boolean operators, and mixed nesting. Preserve separate validity
checks for definition/recursive generators. A model must state the fragment
for which its representatives are exhaustive; depth-limited sampling alone
cannot prove containment or absence of solutions. Full arrow modeling is not a
prerequisite for arrow contract/law coverage.

## Failure handling and boundaries

The library's unit-test suite also checks its reviewed test-dependent source
against an explicit allowlist. See [the source policy](../TEST-CFG-POLICY.md) for
scope, exceptions, and review requirements. This does not replace consumer-side
tests of the library compiled without `cfg(test)`.

Use proptest's failure persistence, not just successful random runs. Each property
group saves to its own `tests/proptest-regressions/<group>.txt`; Cargo runs the
target with the package as its working directory. `PROPTEST_CASES` and
`PROPTEST_RNG_SEED` can adjust/replay these tests using normal proptest settings.
Keep important minimized failures as readable regression tests as well.

An external timeout can kill a test before proptest persists a failure. When
investigating hangs, set and record `PROPTEST_RNG_SEED` before running, and use
`PROPTEST_VERBOSE=2` with `-- --nocapture` to retain generated inputs. Seed replay
also depends on the source, lockfile, regression files, case count, and property
environment. Keep performance regressions in inline unit tests with deterministic
work budgets rather than wall-time assertions or private consumer-test hooks.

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

Deep presentation checks allow 16 KiB per rendered view, without requiring an
exact nesting cutoff or canonical spelling. BDD allocation counts are public;
type-rendering checks observe source calls, unchanged definitions, and usable
saved handles rather than inspecting private arenas.

## Mutation, fuzzing, and CI

Install the campaign tools separately from ordinary testing:

```sh
cargo install cargo-mutants --version 27.1.0 --locked
cargo install cargo-fuzz --version 0.13.2 --locked
rustup toolchain install nightly --profile minimal --component rust-src
```

The root `.cargo/mutants.toml` selects substitution, records, solution
postprocessing, and constraint registry/merging code. Only `public_api` runs
against each mutant; internal tests cannot hide missing consumer assertions.
The tool edits temporary copies, not the working tree. From the workspace root:

```sh
PROPTEST_CASES=32 PROPTEST_RNG_SEED=6798954037298392076 cargo mutants --timeout 30 --build-timeout 120 --jobs 2
```

The 32-case setting bounds campaign cost; ordinary tests retain proptest's
default case count. Inspect `mutants.out/` separately for caught, missed,
unviable, and timed-out changes. A timeout is not a caught semantic defect.
Review survivors for missing promised behavior, equivalent changes, or changes
outside the consumer contract; do not add assertions about private behavior
merely to improve a mutation score. Use `--no-config` and explicit `--file`
and `--cargo-test-arg` options for a differently scoped campaign.
CI uses the narrower selection:

```sh
PROPTEST_CASES=32 PROPTEST_RNG_SEED=6798954037298392076 cargo mutants --re '::(merge_records|compose|cleanup_parameters|collect_basics_vars)' --timeout 30 --build-timeout 120 --jobs 2
```

The focused CI gate does not establish coverage of the broader audit. Review
broader campaign outcomes separately; do not exclude unresolved survivors or
count timeouts as caught assertions.

`../fuzz/Cargo.toml` is a standalone workspace with a tracked lockfile. Its
library target compiles `public_api.rs` without the integration cases, reusing
only consumer-owned support. The three tiny libFuzzer wrappers call that
library; the production crate gains no test hooks or source-path imports.
Build and run a target from the workspace root:

```sh
cargo +nightly fuzz build --fuzz-dir crates/phay-typing/fuzz
mkdir -p crates/phay-typing/fuzz/corpus/finite
cp crates/phay-typing/fuzz/seeds/finite/* crates/phay-typing/fuzz/corpus/finite/
cargo +nightly fuzz run --fuzz-dir crates/phay-typing/fuzz finite -- -seed=1 -max_len=256 -max_total_time=30 -timeout=10 -rss_limit_mb=2048
```

Repeat corpus initialization and `run` for `solver` and `recursive`.
`finite` compares depth-two ground data or first-order arrows against the
independent models, or evaluates up to 24 BDD operations over three atoms.
`solver` decodes zero to two flat data/Boolean inequalities with two bounded
variables and checks all 16 assignments and complete bounded family images,
before and after the selected postprocessing. Unlike the fixed exhaustive
constraint catalog, this decoder has no typed arrows. `recursive` constructs
one to three guarded nodes and zero to two aliases, then checks unfolding,
renaming, basic regions, and excluded value kinds. These are recursive laws,
not an independent recursive model.

Version-1 decoders zero-pad missing bytes and ignore input beyond 256 bytes.
Record labels stay unique; graph arity, closure, parameter permutations, and
guards are structural, so deleting bytes during libFuzzer minimization still
produces valid inputs. The cursor/model budgets above still fail on exhaustion.
libFuzzer's ten-second per-input limit and memory limit are external campaign
guards, not semantic expectations or operation-preemption guarantees.
Use `cargo +nightly fuzz tmin` to minimize a failure, then retain the relevant
input under `fuzz/seeds/<target>/` and add it explicitly to the ordinary replay
test. Prefer a readable behavioral regression for a newly understood defect.

CI keeps ordinary stable checks and coverage, logs a decimal property seed
from the workflow run ID, and runs 20 seconds per fuzz target. Weekly and manual
runs use 120 seconds per target, a separate 1,024-case public property run,
and the focused 32-case mutation campaign above. Extended property logs record
generated inputs; uploaded artifacts retain logs, property regressions, fuzz
corpora/failures, and mutation outcomes. Job deadlines and libFuzzer limits fail
the job rather than turning incomplete search into success. Replay commands
need the logged seed, case count, toolchain, and retained input; a fixed seed
alone does not make time-bounded fuzz runs identical across machines.
