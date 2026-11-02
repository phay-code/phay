//! Public variable collection and rank-1 instantiation contracts. Fresh names
//! are observed at the consumer source, never extracted from private storage.

use crate::support::checks::{assert_equivalent, config};
use crate::support::config::{Basic, Definition, Label, Variable, context};
use crate::support::strategies::{arb_operand, arb_variable, constructor_cases};
use crate::support::syntax::{Field, Type};
use phay_typing::poly::Substitution;
use phay_typing::types::TypeVar;
use proptest::prelude::*;

#[test]
fn kind_restricted_reference_arguments_remain_visible_to_generalization() {
    let (mut ctx, _) = context::<Basic>();
    let formal = Variable::Free(200);
    let body = ctx.var(formal.clone());
    let id = Definition::Named(0);
    ctx.define(id.clone(), vec![formal], body);
    let input = Variable::Free(0);
    let argument = ctx.var(input.clone());
    let reference = ctx.reference(id, vec![argument]);
    let top = ctx.top();
    let bottom = ctx.bottom();
    let kinds = [
        ctx.basic(Basic::from_bits(15)),
        ctx.product(&top, &top),
        ctx.arrow(&bottom, &top),
        ctx.record([], phay_typing::types::RecordOpenness::Open),
    ];
    for kind in kinds {
        let restricted = ctx.intersect(&reference, &kind);
        assert_eq!(ctx.free_vars(&restricted), vec![input.clone()]);
        let generic = ctx.generalize(&restricted, &[]);
        assert_eq!(generic.quantified(), std::slice::from_ref(&input));
        let instance = ctx.instantiate_at(&generic, &[top]);
        assert_equivalent(&mut ctx, &instance, &kind);
    }
}

proptest! {
    #![proptest_config(config("tests/proptest-regressions/generics.txt"))]

    #[test]
    fn generalization_selects_free_variables_and_round_trips(
        a in arb_operand(), b in arb_operand(), keep_mask in 0u8..16,
    ) {
        let (mut ctx, counts) = context::<Basic>();
        let keep: Vec<_> = (0..4).filter(|id| keep_mask & (1 << id) != 0).map(Variable::Free).collect();
        for syntax in constructor_cases(&a, &b) {
            let ty = syntax.lower(&mut ctx);
            let free = ctx.free_vars(&ty);
            let original = syntax.variables();
            prop_assert!(free.iter().all(|v| v.is_free() && original.contains(v)));
            prop_assert!((0..free.len()).all(|i| !free[..i].contains(&free[i])));
            let before = counts.variables();
            let generic = ctx.generalize(&ty, &keep);
            let expected: Vec<_> = free.iter().filter(|v| !keep.contains(v)).cloned().collect();
            prop_assert_eq!(generic.quantified(), &expected);
            let cloned = generic.clone();
            prop_assert_eq!(cloned.quantified(), generic.quantified());
            let args: Vec<_> = generic.quantified().iter().map(|v| ctx.var(v.clone())).collect();
            let actual = ctx.instantiate_at(&cloned, &args);
            prop_assert_eq!(counts.variables(), before);
            assert_equivalent(&mut ctx, &actual, &ty);
        }
        prop_assert_eq!(counts.definitions(), 0);
    }

    #[test]
    fn explicit_arguments_follow_parameter_order_and_do_not_replace_kept_or_bound_variables(
        syntax in arb_operand(), arguments in prop::array::uniform4(arb_operand()), keep_mask in 0u8..16,
    ) {
        let (mut ctx, counts) = context::<Basic>();
        let keep: Vec<_> = (0..4).filter(|id| keep_mask & (1 << id) != 0).map(Variable::Free).collect();
        for syntax in constructor_cases(&syntax, &Type::Variable(Variable::Free(0))) {
            let before = counts.variables();
            let original = syntax.lower(&mut ctx);
            let generic = ctx.generalize(&original, &keep);
            let bindings: Vec<_> = generic.quantified().iter().cloned().zip(arguments.iter().cloned()).collect();
            let args: Vec<_> = bindings.iter().map(|(_, value)| value.lower(&mut ctx)).collect();
            let actual = ctx.instantiate_at(&generic, &args);
            let expected = syntax.substitute(&bindings).lower(&mut ctx);
            prop_assert_eq!(counts.variables(), before);
            prop_assert_eq!(counts.definitions(), 0);
            assert_equivalent(&mut ctx, &actual, &expected);
        }
    }

    #[test]
    fn fresh_instances_share_repeated_parameters_but_not_each_others_names(payload in arb_operand()) {
        let marker = Variable::Free(0);
        let repeated = Type::Variable(marker.clone());
        let syntax = Type::Record {
            fields: vec![
                Field { label: Label(0), value: repeated.clone(), allows_absence: false },
                Field { label: Label(1), value: Type::Product(Box::new(repeated.clone()), Box::new(repeated.clone())), allows_absence: false },
                Field { label: Label(2), value: Type::Arrow(Box::new(repeated.clone()), Box::new(repeated)), allows_absence: true },
                Field { label: Label(3), value: payload, allows_absence: true },
            ],
            open: false,
        };
        let (mut ctx, counts) = context::<Basic>();
        let body = syntax.lower(&mut ctx);
        // Keep payload variables fixed so this property has one generic
        // parameter. Source request order is not an argument-order contract.
        let keep: Vec<_> = ctx.free_vars(&body).into_iter().filter(|v| *v != marker).collect();
        let generic = ctx.generalize(&body, &keep);
        prop_assert_eq!(generic.quantified(), std::slice::from_ref(&marker));
        let before = counts.issued_variables().len();
        let first = ctx.instantiate(&generic);
        let issued = counts.issued_variables();
        let first_names = issued[before..].to_vec();
        let before = issued.len();
        let second = ctx.instantiate(&generic);
        let issued = counts.issued_variables();
        let second_names = issued[before..].to_vec();
        prop_assert!(!first_names.is_empty());
        prop_assert!(!second_names.is_empty());
        let original_variables = syntax.variables();
        prop_assert!(first_names.iter().chain(&second_names).all(|v| !v.is_free() && !original_variables.contains(v)));
        prop_assert!(first_names.iter().all(|v| !second_names.contains(v)));
        for (actual, names) in [(first, first_names), (second, second_names)] {
            let matches_source_name = names.into_iter().any(|name| {
                let bindings = [(marker.clone(), Type::Variable(name))];
                let expected = syntax.substitute(&bindings).lower(&mut ctx);
                ctx.is_equivalent(&actual, &expected)
            });
            prop_assert!(matches_source_name);
        }
        prop_assert!(!ctx.is_equivalent(&first, &second));
        prop_assert_eq!(counts.definitions(), 0);
    }

    #[test]
    fn meaningful_variable_queries_agree_with_replacing_that_variable_by_bottom(
        syntax in arb_operand(), variable in arb_variable(),
    ) {
        let (mut ctx, _) = context::<Basic>();
        let ty = syntax.lower(&mut ctx);
        let free = ctx.free_vars(&ty);
        let meaningful = ctx.meaningful_vars(&ty);
        prop_assert!(meaningful.iter().all(|v| free.contains(v) && v.is_free()));
        let expected_order: Vec<_> = free.iter().filter(|v| meaningful.contains(v)).cloned().collect();
        prop_assert_eq!(&meaningful, &expected_order);
        for v in &free {
            prop_assert_eq!(meaningful.contains(v), ctx.is_meaningful(&ty, v));
        }
        let mut sigma = Substitution::new();
        sigma.bind(variable.clone(), ctx.bottom());
        let replaced = ctx.substitute(&sigma, &ty);
        let expected = !ctx.is_equivalent(&ty, &replaced);
        prop_assert_eq!(ctx.is_meaningful(&ty, &variable), expected);
        prop_assert!(!ctx.is_meaningful(&ty, &Variable::Bound(250)));
    }
}

#[test]
fn bound_variables_can_be_meaningful_without_becoming_generic_parameters() {
    let (mut ctx, _) = context::<Basic>();
    let free = Variable::Free(0);
    let bound = Variable::Bound(0);
    let a = ctx.var(free.clone());
    let b = ctx.var(bound.clone());
    let pair = ctx.product(&a, &b);
    assert_eq!(ctx.free_vars(&pair), vec![free.clone()]);
    assert!(ctx.is_meaningful(&pair, &free));
    assert!(ctx.is_meaningful(&pair, &bound));
    let generic = ctx.generalize(&pair, &[]);
    assert_eq!(generic.quantified(), &[free]);
    let argument = ctx.basic(Basic::from_bits(1));
    let actual = ctx.instantiate_at(&generic, &[argument]);
    let expected = ctx.product(&argument, &b);
    assert_equivalent(&mut ctx, &actual, &expected);
}

#[test]
fn explicit_arguments_can_contain_parameters_without_being_substituted_again() {
    let (mut ctx, _) = context::<Basic>();
    let a = Variable::Free(0);
    let b = Variable::Free(1);
    let first = ctx.var(a.clone());
    let second = ctx.var(b.clone());
    let original = ctx.product(&first, &second);
    let generic = ctx.generalize(&original, &[]);
    assert_eq!(generic.quantified(), &[a, b]);
    let concrete = ctx.basic(Basic::from_bits(1));
    let actual = ctx.instantiate_at(&generic, &[second, concrete]);
    let expected = ctx.product(&second, &concrete);
    assert_equivalent(&mut ctx, &actual, &expected);
    let wrong = ctx.product(&concrete, &concrete);
    assert!(!ctx.is_equivalent(&actual, &wrong));
}

#[test]
fn distinct_generic_parameters_receive_distinct_source_variables() {
    let (mut ctx, counts) = context::<Basic>();
    let first = ctx.var(Variable::Free(0));
    let second = ctx.var(Variable::Free(1));
    let body = ctx.product(&first, &second);
    let generic = ctx.generalize(&body, &[]);
    let instance = ctx.instantiate(&generic);
    let names = counts.issued_variables();
    // Do not assume source calls follow quantified() order. At least one
    // injective assignment of observed names must explain the instance.
    let mut found = false;
    for first in &names {
        for second in &names {
            if first == second {
                continue;
            }
            let first = ctx.var(first.clone());
            let second = ctx.var(second.clone());
            let expected = ctx.product(&first, &second);
            found |= ctx.is_equivalent(&instance, &expected);
        }
    }
    assert!(found);
}

#[test]
#[should_panic(expected = "instantiate_at: args must match quantified")]
fn incorrect_explicit_argument_count_panics() {
    let (mut ctx, _) = context::<Basic>();
    let variable = ctx.var(Variable::Free(0));
    let generic = ctx.generalize(&variable, &[]);
    ctx.instantiate_at(&generic, &[]);
}
