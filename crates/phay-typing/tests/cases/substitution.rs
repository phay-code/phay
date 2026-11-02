//! Simultaneous replacement and composition through public APIs. Expected trees
//! are rewritten by the test-owned syntax, not by library substitution helpers.

use crate::support::checks::{assert_equivalent, config};
use crate::support::config::{Basic, Config, Context, Definition, Label, Variable, context};
use crate::support::strategies::{arb_bindings, arb_operand, arb_variable, constructor_cases};
use crate::support::syntax::Type;
use phay_typing::poly::Substitution;
use phay_typing::types::{FieldType, RecordOpenness};
use proptest::prelude::*;

/// Builds a public substitution in sequence, so later bindings replace earlier
/// values for the same key without applying any other binding to those values.
fn lower_bindings(ctx: &mut Context, bindings: &[(Variable, Type)]) -> Substitution<Config<Basic>> {
    let mut result = Substitution::new();
    for (key, value) in bindings {
        let value = value.lower(ctx);
        result.bind(key.clone(), value);
    }
    result
}

proptest! {
    #![proptest_config(config("tests/proptest-regressions/substitution.txt"))]

    #[test]
    fn substitution_matches_simultaneous_syntax_replacement(
        syntax in arb_operand(), bindings in arb_bindings(),
    ) {
        let (mut ctx, counts) = context::<Basic>();
        let sigma = lower_bindings(&mut ctx, &bindings);
        let mut cases = constructor_cases(
            &Type::Variable(Variable::Free(0)),
            &Type::Variable(Variable::Bound(0)),
        );
        cases.push(syntax);
        for original in cases {
            let before = counts.variables();
            let ty = original.lower(&mut ctx);
            let actual = ctx.substitute(&sigma, &ty);
            let expected = original.substitute(&bindings).lower(&mut ctx);
            // Check source side effects before semantic comparisons, which
            // are allowed to request internal variables themselves.
            prop_assert_eq!(counts.variables(), before);
            prop_assert_eq!(counts.definitions(), 0);
            assert_equivalent(&mut ctx, &actual, &expected);
        }
    }

    #[test]
    fn composition_agrees_with_sequential_replacement(
        syntax in arb_operand(), first in arb_bindings(), second in arb_bindings(),
    ) {
        let (mut ctx, _) = context::<Basic>();
        let original = syntax.lower(&mut ctx);
        let first = lower_bindings(&mut ctx, &first);
        let second = lower_bindings(&mut ctx, &second);
        let first_before = first.bindings().to_vec();
        let second_before = second.bindings().to_vec();
        let composed = ctx.compose(&first, &second);
        let sequential = ctx.substitute(&first, &original);
        let sequential = ctx.substitute(&second, &sequential);
        let actual = ctx.substitute(&composed, &original);
        assert_equivalent(&mut ctx, &actual, &sequential);
        prop_assert_eq!(first.bindings(), first_before);
        prop_assert_eq!(second.bindings(), second_before);
    }

    #[test]
    fn rebinding_keeps_unique_keys_and_uses_the_last_value(bindings in arb_bindings()) {
        let (mut ctx, _) = context::<Basic>();
        let sigma = lower_bindings(&mut ctx, &bindings);
        let mut keys = Vec::new();
        for (key, _) in &bindings {
            if !keys.contains(key) { keys.push(key.clone()); }
        }
        prop_assert_eq!(sigma.bindings().len(), keys.len());
        for key in keys {
            let expected = bindings.iter().rev().find(|(known, _)| *known == key).unwrap().1.lower(&mut ctx);
            let actual = sigma.bindings().iter().find(|(known, _)| *known == key).unwrap().1;
            assert_equivalent(&mut ctx, &actual, &expected);
        }
        let unmapped = ctx.var(Variable::Free(250));
        let actual = ctx.substitute(&sigma, &unmapped);
        assert_equivalent(&mut ctx, &actual, &unmapped);
        let identity: Substitution<Config<Basic>> = Substitution::default();
        prop_assert!(identity.bindings().is_empty());
        let actual = ctx.substitute(&identity, &unmapped);
        assert_equivalent(&mut ctx, &actual, &unmapped);
    }

    #[test]
    fn swapping_free_and_bound_variables_is_simultaneous(variable in arb_variable()) {
        let other = match variable {
            Variable::Free(id) => Variable::Bound(id),
            Variable::Bound(id) => Variable::Free(id),
            Variable::Generated(_) => unreachable!(),
        };
        let a = Type::Variable(variable.clone());
        let b = Type::Variable(other.clone());
        let bindings = [(variable, b.clone()), (other, a.clone())];
        let (mut ctx, _) = context::<Basic>();
        let sigma = lower_bindings(&mut ctx, &bindings);
        for syntax in constructor_cases(&a, &b) {
            let original = syntax.lower(&mut ctx);
            let actual = ctx.substitute(&sigma, &original);
            let expected = syntax.substitute(&bindings).lower(&mut ctx);
            assert_equivalent(&mut ctx, &actual, &expected);
        }
    }

    #[test]
    fn substitution_preserves_constructed_subtyping_and_boolean_operations(
        a in arb_operand(), b in arb_operand(), c in arb_operand(), bindings in arb_bindings(),
    ) {
        let (mut ctx, _) = context::<Basic>();
        let a = a.lower(&mut ctx);
        let b = b.lower(&mut ctx);
        let c = c.lower(&mut ctx);
        let sigma = lower_bindings(&mut ctx, &bindings);
        let narrow = ctx.intersect(&a, &b);
        let wide = ctx.union(&a, &c);
        let narrow = ctx.substitute(&sigma, &narrow);
        let wide = ctx.substitute(&sigma, &wide);
        prop_assert!(ctx.is_subtype(&narrow, &wide));
        let sa = ctx.substitute(&sigma, &a);
        let sb = ctx.substitute(&sigma, &b);
        for (original, expected) in [
            (ctx.union(&a, &b), ctx.union(&sa, &sb)),
            (ctx.intersect(&a, &b), ctx.intersect(&sa, &sb)),
            (ctx.diff(&a, &b), ctx.diff(&sa, &sb)),
            (ctx.not(&a), ctx.not(&sa)),
        ] {
            let actual = ctx.substitute(&sigma, &original);
            assert_equivalent(&mut ctx, &actual, &expected);
        }
    }

    #[test]
    fn reference_arguments_change_without_mutating_the_definition(
        argument in arb_operand(), bindings in arb_bindings(),
    ) {
        let (mut ctx, _) = context::<Basic>();
        let parameter = Variable::Free(240);
        let formal = ctx.var(parameter.clone());
        let pair = ctx.product(&formal, &formal);
        let function = ctx.arrow(&formal, &formal);
        let body = ctx.record([
            (Label(0), FieldType::required(pair)),
            (Label(1), FieldType::optional(function)),
        ], RecordOpenness::Closed);
        let def = Definition::Named(0);
        ctx.define(def.clone(), vec![parameter.clone()], body);
        let input = argument.lower(&mut ctx);
        let original = ctx.reference(def.clone(), vec![input]);
        let sigma = lower_bindings(&mut ctx, &bindings);
        let actual = ctx.substitute(&sigma, &original);
        let replacement = argument.substitute(&bindings).lower(&mut ctx);
        let expected = ctx.reference(def.clone(), vec![replacement]);
        assert_equivalent(&mut ctx, &actual, &expected);
        prop_assert_eq!(ctx.definition(&def), Some((vec![parameter], body)));
    }
}
