# Public-only campaign report

Measured on Linux x86_64, 2026-11-02. Mutation runs used cargo-mutants 27.1.0,
stable Rust 1.99.1, debug tests, `PROPTEST_CASES=32`, and
`PROPTEST_RNG_SEED=6798954037298392076`. Only the `public_api` integration target
ran against mutants; building internal tests did not execute them. Tools edited
temporary source copies, with two workers, a 120-second build limit, and a
30-second test limit. Production source was unchanged.

Reproduction commands and decoder limits are in [the test guide](README.md).
These results describe these selections, not mutation coverage of the crate.

## Mutation outcomes

| Selection | Tested | Caught | Unviable | Missed | Timed out |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial `merge_records`, `compose`, `cleanup_parameters` | 15 | 12 | 3 | 0 | 0 |
| Broad six-file audit from `.cargo/mutants.toml`, before strengthening | 229 | 117 | 83 | 20 | 9 |
| Focused selection including `collect_basics_vars`, after strengthening | 20 | 17 | 3 | 0 | 0 |

The broad audit exposed a genuine consumer assertion gap: removing reference
argument traversal from `collect_basics_vars` survived. Existing references
retained several value kinds, allowing another kind's traversal to collect the
same variables. `kind_restricted_reference_arguments_remain_visible_to_generalization`
now restricts an identity reference to each value kind, checks free-variable
collection and generalization, and instantiates it. The previously missed
deletion fails this test in the focused rerun. No canonical handles, generated
names, allocation counts, or private helpers are required.

The other broad survivors were reviewed as follows; they are not all claimed
equivalent or fixed:

| Count | Mutations | Interpretation |
| ---: | --- | --- |
| 7 | Constant results or identity-branch reversal in unbounded `is_subtype_of_instance`, `is_subtype_of_conjunction_instance`, and `is_solvable` wrappers | No production callers outside these wrappers; internal tests own these entry points. |
| 1 | Always-false result in `poll_subtype_of_conjunction_instance` | The public suite does not force a nontrivial ancestor-containment success that ordinary decomposition cannot replace. Unresolved coverage gap. |
| 1 | Reverse the poll helper's zero-fuel test | Changes matching/fallback scheduling; no public responsiveness guarantee or deterministic consumer work counter identifies this change. Not established equivalent. |
| 2 | Replace the restored-variable registry boundary increment with subtraction/multiplication | Public recursive recipes do not force erased matching variables with the necessary remaining requirements. Unresolved coverage gap. |
| 2 | Change `PositiveRecords::next`'s test-only step counter | The counter is absent from consumer builds. Retain internal budget tests. |
| 2 | Change record update/concat bottom short-circuit OR to AND | Later construction/enumeration still produces semantic bottom for supported inputs; the early return changes work, not promised meaning. |
| 1 | No-op `simplify_replacements` | Original replacements remain equivalent; the API promises neither a canonical representation nor a specific reduction. |
| 2 | Always merge duplicate lower/upper handles | Union/intersection with the same type preserves meaning; skipping duplicates is an internal optimization. |
| 1 | Empty successful `Polytype` Debug output | No precise Debug representation is promised; do not invent one to improve the score. |

The nine timeouts changed reference-unfolding termination conditions (six) or
record-partition progress increments (three). They are failed bounded campaigns,
not caught assertions or evidence of equivalent behavior. The broad audit was
not rerun after strengthening; do not infer updated broad totals from the
focused run. CI gates the focused selection, not the unresolved broad audit.

## Fuzz and property outcomes

cargo-fuzz 0.13.2 used nightly Rust 1.101.0-nightly (92ffebece, 2026-10-28),
address sanitizer, default optimized builds with debug assertions, tracked fuzz
dependencies, and the retained seed corpus. Each target ran with `-seed=1`,
`-max_len=256`, `-max_total_time=30`, `-timeout=10`, and `-rss_limit_mb=2048`.

| Target | Executions | Result |
| --- | ---: | --- |
| `finite` | 121,262 | Passed |
| `solver` | 12,250 | Passed |
| `recursive` | 9,839 | Passed |

Each target reported 31 seconds including its final execution. No failing input
needed minimization; generated coverage corpora are not semantic regressions.
Hand-selected seeds replay without nightly in ordinary tests. Counts and timing
are observations, not exhaustive domains or performance regression limits.

The 1,024-case public property run passed all 101 tests with the seed above.
This does not diagnose or bound the separately recorded unseeded solver-witness
latency outlier. Its investigation remains a separate step.
