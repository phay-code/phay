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

The target currently checks its consumer configurations, syntax lowering, and
finite generators. It does **not yet** provide the planned public subtyping,
solving, or independent-model suites. Constructor-dispatch checks compare the
adapter with the same public constructor calls; they are not semantic oracles.

Support modules:

- `support/config.rs`: consumer identities, basic-type semantics, and observable
  name sources. The bit-set family supports empty, overlapping, and contained
  basic types. The separate Number/Integer/Text hierarchy satisfies the public
  containment helper's stronger requirements. Neither family is phay's language.
- `support/syntax.rs`: owned finite syntax lowered using public constructors.
  The basic family is configurable. Syntax traversal does not inspect library
  storage or decide subtype relationships.
- `support/strategies.rs`: every finite syntax variant, with mixed nesting,
  both variable classifications, and explicit compound-root strategies.

The mixed strategy has maximum edge depth three and at most four children per
node (four explicit record labels), hence at most 85 type occurrences. The
`prop_recursive` desired size is a sampling target, not this hard limit.
Record shrinking removes fixed label slots or shrinks their values/flags; it
cannot create duplicate labels. Generated syntax uses only consumer-chosen
variable names, leaving the generated namespace exclusively to the name sources.

Reference/recursive generators, related-type and constraint strategies,
independent models, and stateful workflows are planned. The finite generator
does not stand in for those features. Its bounded labels and basic family also
do not establish coverage of arbitrary consumer configurations.

## Public API coverage matrix

This matrix assigns all public API groups a test responsibility. **Harness**
means only the setup/adapter checks above exist. **Planned** means the behavior
has no tests in this integration target yet; existing internal tests are not
counted here. Planned groups will live under `cases/` as they are implemented.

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
| `VarSource::fresh`, `DefSource::fresh` | Configuration/definitions: unique generated namespaces and observable consumer callbacks | Contract | Harness source checks |
| `TypeBasic::conjunction_is_empty` | Configuration/subtyping: exact consumer semantics, including overlaps and empty basics | Model, exhaustive | Harness predicate checked against direct membership |
| `TypeBasic::{is_subtype_of, overlaps}` | Configuration/subtyping: default pairwise queries agree with the consumer model | Model, exhaustive | Planned |
| `TypeBasic::containment_conjunction_is_empty` | Configuration/subtyping: hierarchical configuration, without applying the helper to partial overlaps or finite covers | Model, exhaustive | Harness hierarchy checked over every positive/negative subset |
| `TypeContext::{new, fresh_var, fresh_def_id}` | Configuration/definitions: construction, source calls, identifier reservation and collisions | Contract | Harness construction/source smoke checks; full contracts planned |
| `TypeContext::{top, bottom, basic, var}` | Subtyping/construction: all value kinds, basics, variables, extremes, kind disjointness | Contract/law, model | Harness dispatch only |
| `TypeContext::{product, arrow, record}` | Subtyping/construction: variance, mixed nesting, fields/defaults, empty components, function divergence and domain requirements | Contract/law, model for supported fragments | Harness dispatch only |
| `RecordOpenness`, `FieldType::{required, optional}`, `FieldType` fields, `TypeContext::absent_field` | Records/construction: required/optional/absent/impossible combinations, open/closed defaults, duplicate labels | Contract/law, model | Harness adapter constructs field combinations; full contracts planned |
| `TypeContext::{union, intersect, not, diff}` | Subtyping: Boolean laws, full-type complements, cross-kind combinations | Contract/law, model | Harness dispatch only |
| `TypeContext::{is_subtype, is_equivalent}` | Subtyping: positive and negative cases, shared variables, recursive definitions, independent construction orders | Contract/law, cross-check, model, exhaustive | Planned |
| `TypeContext::{free_vars, meaningful_vars, is_meaningful}` | Variables/generics: classification versus semantic relevance, negative and recursive occurrences | Contract/law, cross-check, model | Planned |
| `Substitution::{new, default, bind, bindings}`, `TypeContext::{substitute, compose}` | Substitution: simultaneous replacement, rebinding, unmapped variables, composition, every constructor and reference argument | Contract/law, model | Planned |
| `Polytype::{quantified, clone}`, `TypeContext::{generalize, instantiate, instantiate_at}` | Generics: keep-free selection, argument order, fresh instances, round trips, incorrect arity | Contract/law, cross-check | Planned |
| `TypeContext::{define, definition, reference}` | Definitions: declared dependencies, arguments, aliases, guarded recursion, redefinition between completed queries, reached invalid references | Contract/law, cross-check | Named-definition namespace smoke check only; full contracts planned |
| `Constraint` fields, `TypeContext::tally` | Solving: shared constraints, protection, empty/contradictory/known-satisfiable inputs, lazy construction | Contract/law, cross-check, model | Planned |
| `Tally::{next, poll_next}` | Solving: sound results, bounded-domain coverage, suspension, exhaustion, independent cursors, early drop | Contract/law, cross-check, model, exhaustive | Planned |
| `TallySolution::{substitution, parameters, into_parts}` | Solving: usable family parameters, binding domains, generated definitions and lifetime after cursor drop | Contract/law, cross-check | Planned |
| `TallySolution::{simplify_replacements, cleanup_parameters}` | Solving/simplification: unchanged families and definitions, retained binding domains, irrelevant parameters | Contract/law, cross-check, exhaustive for specified fragments | Planned |
| `TypeContext::simplify` | Simplification: equivalent output, retained dependencies, unchanged definitions, no canonical-handle requirement | Contract/law, cross-check, model | Planned |
| `TypeContext::{record_project, record_update, record_delete, record_concat}` | Records: concrete field behavior, error cases, exact projection where promised, conservative transformation results | Contract/law, model | Planned |
| `RecordOperationError::{NotRecord, fmt, source}` | Records/presentation: public error matching and standard error/display behavior | Contract | Planned |
| `TypeContext::{display, tree}`, `RenderedDnfs`, `RenderedDnfTrees`, public `Debug` implementations | Presentation: documented formatting, nested-depth limits, named references, read-only behavior; do not require canonical output | Contract | Rendering smoke check only; full contracts planned |
| Public handle/data traits (`Dnfs`, `FieldType`, `RecordOpenness`, `Constraint`, `RecordOperationError`) | Construction/presentation: copy/clone and representation equality/hash where available, without inferring semantic equality | Contract; derived mechanics need no separate algorithm oracle | Lowering copies and compares handles; other smoke checks planned |
| `BddContext::{new, default, top, bottom, atom}` | BDD: terminals, equality-based atom identities, context-local handles | Contract, model | Planned |
| `BddContext::{union, intersect, not, diff, normalize}` | BDD: truth-table semantics and Boolean normalization | Model, exhaustive | Planned |
| `BddContext::{node_atom, high, lazy, low, node_count}` | BDD: public inspection contracts and documented terminal panics | Contract, model | Planned |
| `BddContext::{display, tree}`, `Rendered`, `RenderedTree`, `Bdd` handle traits | BDD/presentation: formula/tree behavior, no hidden type-atom semantics or semantic-equality claims | Contract | Planned |

Across the planned semantic groups, exercise basics, variables, top/bottom,
products, arrows, records, Boolean operators, and mixed nesting. Definitions and
recursion need separately validated generators. A model must state the fragment
for which its representatives are exhaustive; depth-limited sampling alone
cannot prove containment or absence of solutions. Full arrow modeling is not a
prerequisite for arrow contract/law coverage.

## Failure handling and boundaries

Use proptest's failure persistence, not just successful random runs. Generator
regressions are saved to `tests/proptest-regressions/strategies.txt`; Cargo runs
the target with the package as its working directory. `PROPTEST_CASES` and
`PROPTEST_RNG_SEED` can adjust/replay these tests using normal proptest settings.
Keep important minimized failures as readable regression tests as well.

Compare semantic results through the appropriate contracts, not private BDD
storage, exact generated names, or unpromised family counts/order. A public API
cross-check is not an independent model. Budget exhaustion must be a test
failure, never silently treated as a negative semantic answer. Mixing contexts
and invalid recursive graphs are unsupported inputs, not expected rejection
tests. Error tests must account for documented short-circuiting of unused
references.
