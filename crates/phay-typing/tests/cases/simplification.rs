//! Equivalence preservation and selected reductions through the public API.
//! Do not require canonical handles, a globally minimal result, or one-pass
//! idempotence. Operational record widening is not a simplification rule.

use crate::support::checks::{assert_equivalent, config};
use crate::support::config::{Basic, Definition, Label, context};
use crate::support::strategies::{arb_operand, arb_variable, constructor_cases};
use phay_typing::poly::Substitution;
use phay_typing::types::{FieldType, RecordOpenness};
use proptest::prelude::*;

proptest! {
    #![proptest_config(config("tests/proptest-regressions/simplification.txt"))]

    #[test]
    fn simplification_preserves_every_constructor_and_shared_variable_assignments(
        a in arb_operand(), b in arb_operand(), variable in arb_variable(),
    ) {
        let (mut ctx, counts) = context::<Basic>();
        let replacement = b.lower(&mut ctx);
        let mut sigma = Substitution::new();
        sigma.bind(variable, replacement);
        for syntax in constructor_cases(&a, &b) {
            let original = syntax.lower(&mut ctx);
            let before = ctx.free_vars(&original);
            let simplified = ctx.simplify(&original);
            assert_equivalent(&mut ctx, &simplified, &original);
            prop_assert!(ctx.free_vars(&simplified).iter().all(|v| before.contains(v)));
            let again = ctx.simplify(&simplified);
            assert_equivalent(&mut ctx, &again, &original);
            let before = ctx.substitute(&sigma, &original);
            let after = ctx.substitute(&sigma, &simplified);
            assert_equivalent(&mut ctx, &before, &after);
        }
        prop_assert_eq!(counts.definitions(), 0);
    }

    #[test]
    fn impossible_components_and_redundant_branches_are_removed(component in arb_operand()) {
        let (mut ctx, _) = context::<Basic>();
        let component = component.lower(&mut ctx);
        let bottom = ctx.bottom();
        let first = ctx.product(&bottom, &component);
        let second = ctx.product(&component, &bottom);
        let record = ctx.record([(Label(0), FieldType::required(bottom))], RecordOpenness::Open);
        for impossible in [first, second, record] {
            let actual = ctx.simplify(&impossible);
            assert_equivalent(&mut ctx, &actual, &bottom);
            let union = ctx.union(&component, &impossible);
            let actual = ctx.simplify(&union);
            assert_equivalent(&mut ctx, &actual, &component);
        }
        let all_pairs = ctx.product(&ctx.top(), &ctx.top());
        let all_functions = ctx.arrow(&bottom, &component);
        let all_records = ctx.record([], RecordOpenness::Open);
        for kind in [all_pairs, all_functions, all_records] {
            let actual = ctx.simplify(&kind);
            assert_equivalent(&mut ctx, &actual, &kind);
            prop_assert!(!ctx.is_equivalent(&actual, &ctx.top()));
        }
    }

    #[test]
    fn simplifying_a_finite_reference_keeps_its_registered_definition(syntax in arb_operand()) {
        let (mut ctx, counts) = context::<Basic>();
        let parameters = syntax.variables();
        let body = syntax.lower(&mut ctx);
        let def = Definition::Named(0);
        ctx.define(def.clone(), parameters.clone(), body);
        let args: Vec<_> = parameters.iter().map(|v| ctx.var(v.clone())).collect();
        let reference = ctx.reference(def.clone(), args);
        let actual = ctx.simplify(&reference);
        assert_equivalent(&mut ctx, &actual, &body);
        prop_assert_eq!(ctx.definition(&def), Some((parameters, body)));
        prop_assert_eq!(counts.definitions(), 0);
    }
}

#[test]
fn absence_exclusions_and_diverging_functions_survive_simplification() {
    let (mut ctx, _) = context::<Basic>();
    let all = ctx.record([], RecordOpenness::Open);
    let empty = ctx.record([], RecordOpenness::Closed);
    let nonempty = ctx.diff(&all, &empty);
    let simplified = ctx.simplify(&nonempty);
    assert_equivalent(&mut ctx, &simplified, &nonempty);
    assert!(!ctx.is_subtype(&empty, &simplified));
    assert!(!ctx.is_equivalent(&simplified, &all));
    let nested = ctx.record(
        [(Label(0), FieldType::required(nonempty))],
        RecordOpenness::Closed,
    );
    let bad = ctx.record(
        [(Label(0), FieldType::required(empty))],
        RecordOpenness::Closed,
    );
    let simplified = ctx.simplify(&nested);
    assert_equivalent(&mut ctx, &simplified, &nested);
    assert!(!ctx.is_subtype(&bad, &simplified));
    let absent = ctx.record([(Label(0), ctx.absent_field())], RecordOpenness::Closed);
    let simplified = ctx.simplify(&absent);
    assert_equivalent(&mut ctx, &simplified, &empty);
    let open_absent = ctx.record([(Label(0), ctx.absent_field())], RecordOpenness::Open);
    let simplified = ctx.simplify(&open_absent);
    assert_equivalent(&mut ctx, &simplified, &open_absent);
    assert!(!ctx.is_equivalent(&simplified, &all));
    let domain = ctx.basic(Basic::from_bits(1));
    let diverges = ctx.arrow(&domain, &ctx.bottom());
    let actual = ctx.simplify(&diverges);
    assert_equivalent(&mut ctx, &actual, &diverges);
    assert!(!ctx.is_subtype(&actual, &ctx.bottom()));
    let accepts_domain = ctx.arrow(&domain, &ctx.top());
    let all_functions = ctx.arrow(&ctx.bottom(), &ctx.bottom());
    let actual = ctx.simplify(&accepts_domain);
    assert_equivalent(&mut ctx, &actual, &accepts_domain);
    assert!(!ctx.is_equivalent(&actual, &all_functions));
}
