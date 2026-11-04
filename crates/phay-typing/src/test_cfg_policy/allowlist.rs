//! Reviewed test-dependent production-source fragments. Changes require review
//! of both the gated code and its rationale; do not regenerate this from failures.

use super::Approved;

const fn test(
    file: &'static str,
    owner: &'static str,
    kind: &'static str,
    code: &'static str,
    rationale: &'static str,
) -> Approved {
    Approved {
        file,
        owner,
        kind,
        condition: "cfg(test)",
        code,
        rationale,
    }
}

const FIXTURE: &str =
    "Test support only; this module is absent from production and cannot replace production items.";
const OBSERVATION: &str =
    "Observation-only: tests read this counter; algorithmic decisions do not.";
const GUARD: &str = "Assertion-only: exhaustion panics rather than changing an answer or truncating enumeration. Defaults to disabled.";
const TRACE: &str = "Diagnostic-only: suppresses tree printing, not the depth-limit panic. Defaults to production behavior.";
const ALGORITHM: &str = "Behavior-changing: explicitly disables ancestor matching and independent checks for reference-path and fairness tests. Defaults to true, matching production. Those tests do not replace normal-path integration coverage.";

pub(super) const APPROVED: &[Approved] = &[
    test(
        "src/lib.rs",
        "testing",
        "item",
        "#[cfg(test)] mod testing;",
        FIXTURE,
    ),
    test(
        "src/lib.rs",
        "test_cfg_policy",
        "item",
        "#[cfg(test)] mod test_cfg_policy;",
        FIXTURE,
    ),
    Approved {
        file: "src/constraints/mod.rs",
        owner: "constraints",
        kind: "inner attribute",
        condition: "cfg_attr(not(test), allow(dead_code))",
        code: "#![cfg_attr(not(test), allow(dead_code))]",
        rationale: "Lint-only: permits private solver entry points used by unit tests; changes no compiled algorithm.",
    },
    test(
        "src/constraints/normalize.rs",
        "constraints::normalize::struct Normalizer::field remaining_steps",
        "field",
        "#[cfg(test)] remaining_steps: Option<usize>",
        GUARD,
    ),
    test(
        "src/constraints/normalize.rs",
        "constraints::normalize::impl Normalizer < V >::fn with_registry",
        "field initializer",
        "#[cfg(test)] remaining_steps: None",
        GUARD,
    ),
    test(
        "src/constraints/normalize.rs",
        "constraints::normalize::impl Normalizer < V >::fn poll",
        "expression",
        r#"#[cfg(test)] if let Some(remaining) = &mut self.remaining_steps { assert!(*remaining > 0, "normalization step limit reached"); *remaining -= 1; }"#,
        GUARD,
    ),
    test(
        "src/constraints/normalize.rs",
        "constraints::normalize::impl Normalizer < V >::fn poll",
        "field initializer",
        "#[cfg(test)] remaining_steps: self.remaining_steps",
        "Assertion-only guard propagation. Copies an allowance into a detached cursor; this is not one shared total-work budget across the search.",
    ),
    test(
        "src/record_ops.rs",
        "record_ops::struct PositiveRecords::field remaining_steps",
        "field",
        "#[cfg(test)] remaining_steps: Option<usize>",
        GUARD,
    ),
    test(
        "src/record_ops.rs",
        "record_ops::impl PositiveRecords::fn new",
        "field initializer",
        "#[cfg(test)] remaining_steps: None",
        GUARD,
    ),
    test(
        "src/record_ops.rs",
        "record_ops::impl PositiveRecords::fn next",
        "expression",
        r#"#[cfg(test)] if let Some(steps) = &mut self.remaining_steps { assert!(*steps > 0, "positive record form step limit reached"); *steps -= 1; }"#,
        GUARD,
    ),
    test(
        "src/subtype.rs",
        "subtype::impl Decision::fn expect_decided",
        "impl item",
        r#"#[cfg(test)] fn expect_decided(self) -> bool { match self { Self::Proven => true, Self::Refuted => false, Self::Pending => panic!("expected a completed emptiness decision"), } }"#,
        "Test helper only: exposes a completed decision and panics on Pending rather than treating it as success.",
    ),
    test(
        "src/subtype.rs",
        "subtype::impl PreparedSingleNormalForm < C , V >",
        "item",
        "#[cfg(test)] impl<C, V> PreparedSingleNormalForm<C, V> { fn into_parts(self) -> (Vec<C>, Vec<C>, Vec<V>) { (self.positive_constructors, self.negative_constructors, self.positive_variables,) } }",
        "Test helper only: destructures prepared clauses for assertions; does not change preparation.",
    ),
    test(
        "src/subtype.rs",
        "subtype::struct Query::field depth_cutoffs",
        "field",
        "#[cfg(test)] depth_cutoffs: usize",
        OBSERVATION,
    ),
    test(
        "src/subtype.rs",
        "subtype::struct Query::field record_partitions",
        "field",
        "#[cfg(test)] record_partitions: usize",
        OBSERVATION,
    ),
    test(
        "src/subtype.rs",
        "subtype::impl Query < T >::fn new",
        "field initializer",
        "#[cfg(test)] depth_cutoffs: 0",
        OBSERVATION,
    ),
    test(
        "src/subtype.rs",
        "subtype::impl Query < T >::fn new",
        "field initializer",
        "#[cfg(test)] record_partitions: 0",
        OBSERVATION,
    ),
    test(
        "src/subtype.rs",
        "subtype::impl TypeContext < T >::fn empty_at_depth",
        "expression",
        "#[cfg(test)] { q.depth_cutoffs += 1; }",
        OBSERVATION,
    ),
    test(
        "src/subtype.rs",
        "subtype::impl TypeContext < T >::fn record_partitions_are_empty",
        "expression",
        "#[cfg(test)] { q.record_partitions += 1; }",
        OBSERVATION,
    ),
    test(
        "src/subtype.rs",
        "subtype::struct Query::field suppress_depth_trace",
        "field",
        "#[cfg(test)] suppress_depth_trace: bool",
        TRACE,
    ),
    test(
        "src/subtype.rs",
        "subtype::impl Query < T >::fn new",
        "field initializer",
        "#[cfg(test)] suppress_depth_trace: false",
        TRACE,
    ),
    test(
        "src/subtype.rs",
        "subtype::impl TypeContext < T >::fn empty_at_depth",
        "local",
        "#[cfg(test)] let tracing = tracing && !q.suppress_depth_trace;",
        TRACE,
    ),
    test(
        "src/subtype.rs",
        "subtype::struct Query::field use_memo",
        "field",
        "#[cfg(test)] use_memo: bool",
        ALGORITHM,
    ),
    test(
        "src/subtype.rs",
        "subtype::impl Query < T >::fn new",
        "field initializer",
        "#[cfg(test)] use_memo: true",
        ALGORITHM,
    ),
    test(
        "src/subtype.rs",
        "subtype::impl Query < T >::fn assumes_empty",
        "expression",
        "#[cfg(test)] if !self.use_memo { return false; }",
        ALGORITHM,
    ),
    test(
        "src/subtype.rs",
        "subtype::impl TypeContext < T >::fn empty_at_depth",
        "local",
        "#[cfg(test)] let had_references = had_references && q.use_memo;",
        ALGORITHM,
    ),
    test(
        "src/subtype.rs",
        "subtype::impl TypeContext < T >::fn products_are_empty",
        "local",
        "#[cfg(test)] let precheck = precheck && q.use_memo;",
        ALGORITHM,
    ),
];
