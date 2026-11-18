# phay-typing

Generic representations and algorithms for set-theoretic types. This crate
does not define phay's language-level types or expression-typing rules.

## Documentation

- [README.md](README.md): capabilities, configuration, and usage overview.
- [DETAILS.md](DETAILS.md): architecture, design rationale, paper-to-code
  mapping, and public references.
- [Implementation notes](../../IMPLEMENTATION.md): unfinished work,
  limitations, and performance investigations. Consult these before proposing
  extensions or optimizations; do not duplicate the roadmap here.
- Rustdoc: API contracts and local implementation invariants. Keep these beside
  the code, following [DOC-GUIDELINES.md](../../DOC-GUIDELINES.md).
- [TEST-CFG-POLICY.md](TEST-CFG-POLICY.md): reviewed test-dependent source
  exceptions and the automatic allowlist check.

## Module map

| Module | Responsibility |
| --- | --- |
| `src/bdd/mod.rs` | Boolean operations, lazy unions, and path traversal; atoms are opaque. |
| `src/types/mod.rs` | Consumer configuration, context-local types, and named definitions. |
| `src/poly/mod.rs` | Simultaneous substitution, reference unfolding, and rank-1 polytypes. |
| `src/records/mod.rs` | Shared symbolic field algebra and finite label views; no semantic queries or partition enumeration. |
| `src/record_ops/mod.rs` | Private implementation of known-label `TypeContext` operations and conservative result types. |
| `src/subtype/mod.rs` | Semantic subtyping/equivalence, guarded ancestor matching, and meaningful variables. |
| `src/constraints/mod.rs` | Independent normalization, merging, saturation, and equation solving. |
| `src/tally/mod.rs` | Public solution enumeration and explicit solution postprocessing. |
| `src/simplify/mod.rs` | Optional semantic simplification in the existing representation. |
| `src/testing/` | Shared test configurations, fixtures, and assertions. |
| `src/test_cfg_policy/` | Test-only source-policy checker, approved conditional fragments, and checker fixture tests. |
| `tests/public_api.rs` | Consumer-side integration target; behavioral groups in `tests/cases/`, helpers in `tests/support/`, API coverage matrix in `tests/README.md`. |
| `fuzz/` | Standalone libFuzzer workspace reusing the consumer harness; retained seeds replay in ordinary tests. |

## Maintenance boundaries

- Preserve lazy BDD paths and on-demand constraint alternatives. Semantic
  checking and solving must not call `BddContext::normalize` or eagerly collect
  every path/alternative. Existing Boolean operations may materialize locally.
- Keep the constraint core independent of the public subtype checker and its
  assumptions. Ancestor matching stops after saturation; only public tallying
  connects equation construction and solving to extract substitutions.
- Keep conditional assumptions branch-local and constructor-guarded. Cache
  independent containment answers, not completed emptiness proofs that may
  depend on active ancestors. Never treat `Pending` as false or exhausted, and
  preserve decisive sibling exploration and scopes on suspension.
- Restore known ancestor instances after every variable-elimination branch and
  clause. Their fixed containment checks protect all variables and retain the
  original constructor guard; failed checks are not failed general matches.
- For record recursion, retain original signed clauses for outer matching;
  isolate variables before installing normalizer constructor assumptions.
- Keep query variable IDs/order immutable. Collect all syntactic variables for
  solver dependencies and protection, including non-free variables and reference
  arguments. `TypeVar::is_free` is not solver protection or parameter metadata.
  Do not add consumer `Hash` or `Ord` requirements merely for internal indexing.
- Keep handles context-local and semantic caches scoped to fixed definitions.
  Handle equality is not semantic equality. Definition bodies must not capture
  variables: expose dependencies through declared parameters and reference args.
- Keep record labels separate from value types. Internal label order is private;
  the intern registry must not limit which extra fields an open record permits.
- Keep conservative operation forms out of exact checking, normalization, and
  simplification. Include operated-on labels before deriving record forms and
  check emptiness before overwriting fields.
- Preserve simultaneous substitution and restore BDD atom order when rebuilding.
  Reserve all generated IDs in a recursive group before building its bodies;
  collect outside parameters after substituting solved dependencies.
- Keep simplification and parameter cleanup explicit and outside the independent
  solver and cursor pulls. Preserve solution families, binding domains, and
  shared definition bodies when postprocessing.
- Review additions or changes to test-dependent production source against
  `TEST-CFG-POLICY.md`. Update the explicit allowlist only after review, never
  by automatically accepting the current source. Keep checker rejection tests.

## Test layout

Put unit tests, property generators, and local test helpers in `tests.rs`
beside the implementation's `mod.rs`. Declare the child with
`#[cfg(test)] mod tests;`. Keep access to private code through the module
hierarchy rather than exposing test-only public hooks. Shared unit test
fixtures live in `src/testing/`; keep runnable Rustdoc examples beside the
APIs they document.

Keep integration tests public-only: no source-path imports or internal test
helpers. Consumer test configuration and syntax belong in `tests/support/`;
see [`tests/README.md`](tests/README.md) for coverage.

Proptest regression seed paths mirror their test sources under `src/`.
For example, `src/subtype/tests.rs` replays
`proptest-regressions/subtype/tests.txt`. Move the seed file when moving
the corresponding tests.

## Verification

From the workspace root, run `cargo test`, `cargo fmt --check`, and
`cargo clippy --all-targets`. For internal documentation changes, also run
`RUSTDOCFLAGS='-D warnings' cargo doc --no-deps --document-private-items`.

Use semantic assertions when testing meaning, not handle equality or the
stronger structural comparison in `src/testing/`. Those shared helpers can
normalize BDDs; do not use them to measure laziness or large-fixture allocation.
Keep independent finite-type oracles and scoped recursive/fair-search tests
independent of the production behavior they check. Bound performance regressions
with deterministic node/path/continuation budgets rather than wall time; do not
weaken expected semantic answers to make a termination test pass.
