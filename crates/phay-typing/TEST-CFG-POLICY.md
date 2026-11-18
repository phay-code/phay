# Test-dependent source policy

Unit tests compile this library with `cfg(test)` enabled; consumer integration
tests compile it without that flag. Test-dependent code can therefore change the
algorithm being tested. The source-policy check keeps such differences explicit
and reviewable. It is a review fence, not a proof that test and production builds
have equivalent behavior.

## Enforcement

`cargo test` runs
`test_cfg_policy::tests::production_test_conditionals_match_the_reviewed_allowlist`.
To run the checker and its fixture tests alone:

```sh
cargo test -p phay-typing test_cfg_policy
```

The checker parses unexpanded Rust starting at `src/lib.rs` and follows ordinary
file and inline modules, including inactive configuration branches. A private
`#[cfg(test)] mod tests;` declaration with no other attributes except Rustdoc
is exempt if it resolves unambiguously to a colocated `tests.rs`. Its body is
not scanned. The same exemption applies to equivalent inline test modules.
Other test-only module declarations require explicit approval, including
those for the checker and shared test fixtures.

Each exception in
[`src/test_cfg_policy/allowlist.rs`](src/test_cfg_policy/allowlist.rs) specifies:

- Source file and enclosing item.
- Syntax-node kind and configuration condition.
- The complete gated syntax, not merely the attribute or its location.
- The audit rationale, including whether it changes algorithm selection.

Comparison ignores formatting, ordinary comments, and outer Rustdoc attributes.
It retains literals and executable syntax. New, modified, moved, duplicated, or
removed occurrences fail unless the allowlist changes accordingly. Missing or
ambiguous module files and parser errors also fail.

The check recognizes negation and compound conditions, nested `cfg_attr`, and
`cfg!(test)`. It inspects opaque macro tokens for conditional syntax rather than
assuming those tokens are harmless. Configuration forwarded through macro
metavariables, `include!`, and module path overrides fail closed: supporting them
requires extending and testing the checker first.

The checker does not expand macros, resolve macro aliases, inspect dependencies,
prove data-flow properties, or compare complete binaries. It does not cover
runtime environment switches unrelated to `cfg(test)`, or ordinary algorithm
changes outside the approved fragments. Production-build integration regressions
remain necessary.
Like any test, it assumes the checker and its invocation have not themselves
been disabled or weakened.

## Approved differences

- The checker and shared test fixtures are separate test-only modules. They
  do not replace production items.
- `allow(dead_code)` affects diagnostics only.
- Subtyping counters record work; algorithmic decisions do not read them.
- Normalizer and record-operation guards panic on exhaustion instead of returning
  a successful or truncated answer. Normalizer continuations copy their guard;
  it is not one shared total-work budget across the search.
- Trace suppression disables tree printing, not the depth-limit panic. Its
  default matches production behavior.
- `Query::use_memo` changes algorithm selection. Its default is `true`, matching
  production. Explicitly disabling it bypasses ancestor matching and independent
  emptiness checks for reference-path comparisons and fairness tests. Those
  fairness tests exercise the shortcut-disabled search, not the full production
  path, and must not substitute for normal-path coverage.

## Reviewing changes

Review a failing occurrence before editing the allowlist. Check its defaults,
all reads and writes of affected state, control-flow effects, and associated
test expectations. Keep the rationale accurate. Do not generate approvals from
the current source or automatically accept a failing checker result.

Add fixture tests when extending supported syntax or traversal. The fixtures
must demonstrate rejection as well as acceptance. Keep removals and broader
refactoring of behavioral switches separate from approving the existing code.
