use super::*;
use crate::testing::{
    Basic, Ctx, Var, arb_expr, assert_semantically_equal, assert_structurally_equal,
};
use crate::types::{FieldType, RecordOpenness};
use proptest::prelude::*;

#[test]
fn record_substitution_is_simultaneous_and_restores_atom_order() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Free(1));
    let int = ctx.basic(Basic::Int);
    // Intern the replacement constructor first, so rewriting changes order.
    let expected_a = ctx.record([("x", FieldType::required(beta))], RecordOpenness::Open);
    let a = ctx.record([("x", FieldType::required(alpha))], RecordOpenness::Open);
    let b = ctx.record([("y", FieldType::optional(beta))], RecordOpenness::Closed);
    let c = ctx.record([("z", ctx.absent_field())], RecordOpenness::Closed);
    let not_b = ctx.not(&b);
    let high = ctx.intersect(&a, &b);
    let lazy = ctx.union(&high, &c);
    let low = ctx.diff(&not_b, &a);
    let original = ctx.union(&lazy, &low);
    let mut sigma = Substitution::new();
    sigma.bind(Var::Free(0), beta);
    sigma.bind(Var::Free(1), int);
    let actual = ctx.substitute(&sigma, &original);
    let expected_b = ctx.record([("y", FieldType::optional(int))], RecordOpenness::Closed);
    let not_b = ctx.not(&expected_b);
    let high = ctx.intersect(&expected_a, &expected_b);
    let lazy = ctx.union(&high, &c);
    let low = ctx.diff(&not_b, &expected_a);
    let expected = ctx.union(&lazy, &low);
    assert_structurally_equal(&mut ctx, &actual, &expected);
    assert_eq!(ctx.free_vars(&actual), vec![Var::Free(1)]);
    let mut replacement = Substitution::new();
    replacement.bind(Var::Free(0), c);
    assert_eq!(ctx.substitute(&replacement, &alpha), c);
}

#[test]
fn record_values_and_reference_arguments_are_collected_without_unfolding() {
    let mut ctx = Ctx::new_test();
    let free = ctx.var(Var::Free(3));
    let bound = ctx.var(Var::Bound(7));
    let unknown = ctx.new_def_id();
    let reference = ctx.reference(unknown, vec![bound, free]);
    let a = ctx.record([("a", FieldType::required(free))], RecordOpenness::Closed);
    let b = ctx.record(
        [("b", FieldType::optional(reference))],
        RecordOpenness::Open,
    );
    let negative = ctx.not(&b);
    let both = ctx.union(&a, &negative);
    let before = crate::testing::type_node_count(&ctx);
    assert_eq!(ctx.all_vars(&both), vec![Var::Free(3), Var::Bound(7)]);
    assert_eq!(ctx.free_vars(&both), vec![Var::Free(3)]);
    assert_eq!(crate::testing::type_node_count(&ctx), before);
    let poly = ctx.generalize(&both, &[]);
    assert_eq!(poly.quantified(), &[Var::Free(3)]);
    let int = ctx.basic(Basic::Int);
    let actual = ctx.instantiate_at(&poly, &[int]);
    let mut sigma = Substitution::new();
    sigma.bind(Var::Free(3), int);
    let expected = ctx.substitute(&sigma, &both);
    assert_structurally_equal(&mut ctx, &actual, &expected);
}

#[test]
fn record_unfolding_substitutes_arguments_but_stops_at_field_guards() {
    let mut ctx = Ctx::new_test();
    let parameter = Var::Bound(0);
    let p = ctx.var(parameter.clone());
    let def = ctx.new_def_id();
    let recursive = ctx.reference(def.clone(), vec![p]);
    let body = ctx.record(
        [
            ("value", FieldType::required(p)),
            ("next", FieldType::optional(recursive)),
        ],
        RecordOpenness::Closed,
    );
    ctx.define(def.clone(), vec![parameter], body);
    let int = ctx.basic(Basic::Int);
    let instance = ctx.reference(def.clone(), vec![int]);
    let expected = ctx.record(
        [
            ("value", FieldType::required(int)),
            ("next", FieldType::optional(instance)),
        ],
        RecordOpenness::Closed,
    );
    let actual = ctx.unfold_references(&instance);
    assert_eq!(actual, expected);
    assert!(!ctx.has_top_level_references(&actual));
    assert_eq!(ctx.unfold_references(&actual), actual);
    assert_eq!(ctx.definition(&def), Some((vec![Var::Bound(0)], body)));
    let alias = ctx.new_def_id();
    ctx.define(alias.clone(), vec![], instance);
    let alias = ctx.reference(alias, vec![]);
    let once = ctx.unfold_references(&alias);
    assert!(ctx.has_top_level_references(&once));
    assert_eq!(ctx.unfold_references(&once), expected);
    // A record used as an argument is rewritten, not semantically inspected.
    let unknown = ctx.new_def_id();
    let argument = ctx.reference(unknown, vec![body]);
    let mut sigma = Substitution::new();
    sigma.bind(Var::Bound(0), int);
    let actual = ctx.substitute(&sigma, &argument);
    assert!(ctx.all_vars(&actual).is_empty());
}

#[test]
fn record_only_references_are_detected_and_unfolded() {
    let mut ctx = Ctx::new_test();
    let parameter = Var::Bound(0);
    let p = ctx.var(parameter.clone());
    let def = ctx.new_def_id();
    ctx.define(def.clone(), vec![parameter], p);
    let record = ctx.record([], RecordOpenness::Closed);
    let reference = ctx.reference(def, vec![record]);
    let record_only = Dnfs {
        records: reference.records,
        ..ctx.bottom()
    };
    assert!(ctx.has_top_level_references(&record_only));
    assert_eq!(ctx.unfold_references(&record_only), record);
}

#[test]
#[should_panic(expected = "reference to an undefined definition")]
fn undefined_record_only_references_are_rejected_on_unfolding() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let reference = ctx.reference(def, vec![]);
    let record_only = Dnfs {
        records: reference.records,
        ..ctx.bottom()
    };
    ctx.unfold_references(&record_only);
}

#[test]
#[should_panic(expected = "reference argument count differs from the definition's arity")]
fn wrong_arity_record_only_references_are_rejected_on_unfolding() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let reference = ctx.reference(def.clone(), vec![]);
    ctx.define(def, vec![Var::Bound(0)], ctx.bottom());
    let record_only = Dnfs {
        records: reference.records,
        ..ctx.bottom()
    };
    ctx.unfold_references(&record_only);
}

#[test]
fn identity_substitution_returns_the_same_type() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let t = ctx.union(&alpha, &int);
    let sigma = Substitution::new();
    let s = ctx.substitute(&sigma, &t);
    assert_structurally_equal(&mut ctx, &s, &t);
}

#[test]
fn substituting_a_variable_by_a_basic() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let mut sigma = Substitution::new();
    sigma.bind(Var::Free(0), int);
    let s = ctx.substitute(&sigma, &alpha);
    let expected = ctx.basic(Basic::Int);
    assert_structurally_equal(&mut ctx, &s, &expected);
}

#[test]
fn substitution_collapses_repeated_unions() {
    // (α ∪ Int)[α := Int] collapses to Int.
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let either = ctx.union(&alpha, &int);
    let mut sigma = Substitution::new();
    sigma.bind(Var::Free(0), int);
    let s = ctx.substitute(&sigma, &either);
    assert_structurally_equal(&mut ctx, &s, &int);
}

#[test]
fn substituting_into_product_components() {
    // (α, Int)[α := Int] = (Int, Int).
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let pair = ctx.product(&alpha, &int);
    let mut sigma = Substitution::new();
    sigma.bind(Var::Free(0), int);
    let s = ctx.substitute(&sigma, &pair);
    let expected = ctx.product(&int, &int);
    assert_structurally_equal(&mut ctx, &s, &expected);
}

#[test]
fn replacements_land_in_their_own_field() {
    // With σ = [α := (Int, Int)], σ(α) is the product type.
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let prod = ctx.product(&int, &int);
    let mut sigma = Substitution::new();
    sigma.bind(Var::Free(0), prod);
    let s = ctx.substitute(&sigma, &alpha);
    assert_structurally_equal(&mut ctx, &s, &prod);
}

#[test]
fn unbound_variables_stay() {
    let mut ctx = Ctx::new_test();
    let alpha0 = ctx.var(Var::Free(0));
    let alpha1 = ctx.var(Var::Free(1));
    let int = ctx.basic(Basic::Int);
    let mut sigma = Substitution::new();
    sigma.bind(Var::Free(1), int);
    let s0 = ctx.substitute(&sigma, &alpha0);
    assert_structurally_equal(&mut ctx, &s0, &alpha0);
    let s1 = ctx.substitute(&sigma, &alpha1);
    let expected = ctx.basic(Basic::Int);
    assert_structurally_equal(&mut ctx, &s1, &expected);
}

#[test]
fn substitution_is_simultaneous() {
    // Simultaneous substitution does not apply σ again to its result.
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let replacement = ctx.union(&alpha, &int);
    let mut sigma = Substitution::new();
    sigma.bind(Var::Free(0), replacement);
    let s = ctx.substitute(&sigma, &alpha);
    assert_structurally_equal(&mut ctx, &s, &replacement);
}

#[test]
fn free_vars_of_constructed_types() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let alpha = ctx.var(Var::Free(3));
    assert!(ctx.free_vars(&int).is_empty());
    assert_eq!(ctx.free_vars(&alpha), vec![Var::Free(3)]);
    let twice = ctx.union(&alpha, &alpha);
    assert_eq!(ctx.free_vars(&twice), vec![Var::Free(3)]);
    let pair = ctx.product(&alpha, &int);
    let nested = ctx.product(&pair, &alpha);
    assert_eq!(ctx.free_vars(&nested), vec![Var::Free(3)]);
}

#[test]
fn free_vars_skip_bound_variables() {
    let mut ctx = Ctx::new_test();
    let bound = ctx.var(Var::Bound(0));
    assert!(ctx.free_vars(&bound).is_empty());
    let free = ctx.var(Var::Free(1));
    // The free variable occurs in the union's lazy branch.
    let t = ctx.union(&bound, &free);
    assert_eq!(ctx.free_vars(&t), vec![Var::Free(1)]);
}

#[test]
fn free_vars_skip_bound_variables_inside_constructors() {
    let mut ctx = Ctx::new_test();
    let bound = ctx.var(Var::Bound(0));
    let free = ctx.var(Var::Free(1));
    let pair = ctx.product(&bound, &free);
    assert_eq!(ctx.free_vars(&pair), vec![Var::Free(1)]);
}

#[test]
fn generalize_skips_bound_variables() {
    let mut ctx = Ctx::new_test();
    let bound = ctx.var(Var::Bound(0));
    let free = ctx.var(Var::Free(1));
    let t = ctx.union(&bound, &free);
    let p = ctx.generalize(&t, &[]);
    assert_eq!(p.quantified(), &[Var::Free(1)]);
}

#[test]
fn composing_with_empty_changes_nothing() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let mut sigma = Substitution::new();
    sigma.bind(Var::Free(0), int);
    let empty = Substitution::new();
    let after = ctx.compose(&sigma, &empty);
    let before = ctx.compose(&empty, &sigma);
    let sa = ctx.substitute(&after, &alpha);
    let sb = ctx.substitute(&before, &alpha);
    assert_structurally_equal(&mut ctx, &sa, &sb);
    assert_structurally_equal(&mut ctx, &sa, &int);
}

#[test]
fn composition_chains_substitutions() {
    // [α := β] followed by [β := Int] maps α to Int.
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Free(1));
    let int = ctx.basic(Basic::Int);
    let mut first = Substitution::new();
    first.bind(Var::Free(0), beta);
    let mut second = Substitution::new();
    second.bind(Var::Free(1), int);
    let composed = ctx.compose(&first, &second);
    let s = ctx.substitute(&composed, &alpha);
    assert_structurally_equal(&mut ctx, &s, &int);
}

#[test]
fn composition_respects_application_order() {
    // [α := Int] followed by [α := Str] maps α to Int because the first
    // replacement contains no α.
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let mut first = Substitution::new();
    first.bind(Var::Free(0), int);
    let mut second = Substitution::new();
    second.bind(Var::Free(0), string);
    let composed = ctx.compose(&first, &second);
    let s = ctx.substitute(&composed, &alpha);
    assert_structurally_equal(&mut ctx, &s, &int);
}

#[test]
fn generalize_quantifies_free_variables() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let t = ctx.union(&alpha, &int);
    let p = ctx.generalize(&t, &[]);
    assert_eq!(p.quantified().len(), 1);
    assert_eq!(p.quantified()[0], Var::Free(0));
    let p2 = ctx.generalize(&t, &[Var::Free(0)]);
    assert!(p2.quantified().is_empty());
    let s2 = ctx.instantiate(&p2);
    assert_structurally_equal(&mut ctx, &s2, &t);
}

#[test]
fn instantiate_of_generalize_is_identity_on_closed_types() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let pair = ctx.product(&int, &string);
    let p = ctx.generalize(&pair, &[]);
    assert!(p.quantified().is_empty());
    let s = ctx.instantiate(&p);
    assert_structurally_equal(&mut ctx, &s, &pair);
}

#[test]
fn instantiate_renames_to_fresh_variables() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let p = ctx.generalize(&alpha, &[]);
    let s = ctx.instantiate(&p);
    let free = ctx.free_vars(&s);
    assert_eq!(free.len(), 1);
    assert_ne!(free[0], Var::Free(0));
}

#[test]
fn instantiate_at_the_identity_function() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let identity = ctx.arrow(&alpha, &alpha);
    let p = ctx.generalize(&identity, &[]);
    let s = ctx.instantiate_at(&p, &[int]);
    let expected = ctx.arrow(&int, &int);
    assert_structurally_equal(&mut ctx, &s, &expected);
}

#[test]
fn instantiate_at_pairs() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let pair = ctx.product(&alpha, &int);
    let p = ctx.generalize(&pair, &[]);
    let s = ctx.instantiate_at(&p, &[string]);
    let expected = ctx.product(&string, &int);
    assert_structurally_equal(&mut ctx, &s, &expected);
}

#[test]
fn instantiate_at_two_variables() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Free(1));
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let pair = ctx.product(&alpha, &beta);
    let p = ctx.generalize(&pair, &[]);
    assert_eq!(p.quantified().len(), 2);
    let s = ctx.instantiate_at(&p, &[int, string]);
    let expected = ctx.product(&int, &string);
    assert_structurally_equal(&mut ctx, &s, &expected);
}

#[should_panic]
#[test]
fn instantiate_at_with_wrong_arity_panics() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let t = ctx.product(&alpha, &alpha);
    let p = ctx.generalize(&t, &[]);
    let _ = ctx.instantiate_at(&p, &[]);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    #[test]
    fn substitution_distributes_over_union(
        t in arb_expr(3),
        s in arb_expr(3),
        r in arb_expr(2),
    ) {
        let mut ctx = Ctx::new_test();
        let t = t.eval(&mut ctx);
        let s = s.eval(&mut ctx);
        let r = r.eval(&mut ctx);
        let mut sigma = Substitution::new();
        sigma.bind(Var::Free(0), r);
        let together = ctx.union(&t, &s);
        let subst_together = ctx.substitute(&sigma, &together);
        let subst_t = ctx.substitute(&sigma, &t);
        let subst_s = ctx.substitute(&sigma, &s);
        let rebuilt = ctx.union(&subst_t, &subst_s);
        assert_semantically_equal(&mut ctx, &subst_together, &rebuilt);
    }

    #[test]
    fn substitution_distributes_over_intersection(
        t in arb_expr(3),
        s in arb_expr(3),
        r in arb_expr(2),
    ) {
        let mut ctx = Ctx::new_test();
        let t = t.eval(&mut ctx);
        let s = s.eval(&mut ctx);
        let r = r.eval(&mut ctx);
        let mut sigma = Substitution::new();
        sigma.bind(Var::Free(0), r);
        let together = ctx.intersect(&t, &s);
        let subst_together = ctx.substitute(&sigma, &together);
        let subst_t = ctx.substitute(&sigma, &t);
        let subst_s = ctx.substitute(&sigma, &s);
        let rebuilt = ctx.intersect(&subst_t, &subst_s);
        assert_semantically_equal(&mut ctx, &subst_together, &rebuilt);
    }

    #[test]
    fn substitution_commutes_with_complement(t in arb_expr(3), r in arb_expr(2)) {
        let mut ctx = Ctx::new_test();
        let t = t.eval(&mut ctx);
        let r = r.eval(&mut ctx);
        let mut sigma = Substitution::new();
        sigma.bind(Var::Free(0), r);
        let not_t = ctx.not(&t);
        let subst_not_t = ctx.substitute(&sigma, &not_t);
        let subst_t = ctx.substitute(&sigma, &t);
        let not_subst_t = ctx.not(&subst_t);
        assert_semantically_equal(&mut ctx, &subst_not_t, &not_subst_t);
    }

    #[test]
    fn composition_agrees_with_sequential_application(
        t in arb_expr(3),
        ra in arb_expr(2),
        rb in arb_expr(2),
        rc in arb_expr(2),
        rd in arb_expr(2),
    ) {
        let mut ctx = Ctx::new_test();
        let t = t.eval(&mut ctx);
        let ra = ra.eval(&mut ctx);
        let rb = rb.eval(&mut ctx);
        let rc = rc.eval(&mut ctx);
        let rd = rd.eval(&mut ctx);
        // Both substitutions bind Var::Free(2).
        let mut first = Substitution::new();
        first.bind(Var::Free(0), ra);
        first.bind(Var::Free(2), rb);
        let mut second = Substitution::new();
        second.bind(Var::Free(1), rc);
        second.bind(Var::Free(2), rd);
        let sequential = ctx.substitute(&first, &t);
        let sequential = ctx.substitute(&second, &sequential);
        let composed = ctx.compose(&first, &second);
        let via_composition = ctx.substitute(&composed, &t);
        assert_semantically_equal(&mut ctx, &sequential, &via_composition);
    }

    #[test]
    fn generalizing_then_instantiating_preserves_meaningful_variables(t in arb_expr(3)) {
        let mut ctx = Ctx::new_test();
        let t = t.eval(&mut ctx);
        let original = ctx.free_vars(&t);
        let meaningful = ctx.meaningful_vars(&t);
        let p = ctx.generalize(&t, &[]);
        // Instantiate at the original variables so that the variable names
        // before and after coincide and the sets can be compared directly.
        let args: Vec<Dnfs> = original.iter().map(|v| ctx.var(v.clone())).collect();
        let s = ctx.instantiate_at(&p, &args);
        let result = ctx.free_vars(&s);
        let result_meaningful = ctx.meaningful_vars(&s);

        // No variable is invented.
        for var in &result {
            prop_assert!(original.contains(var));
        }
        // Every meaningful variable of `t` is present in the result.
        for var in &meaningful {
            prop_assert!(result.contains(var));
        }
        // The meaningful variables are exactly preserved.
        prop_assert_eq!(result_meaningful.len(), meaningful.len());
        for var in &meaningful {
            prop_assert!(result_meaningful.contains(var));
        }
        // Variables outside `meaningful` may or may not survive; the BDD
        // rebuild can drop them, so we do not require their absence.
    }

    #[test]
    fn instantiate_at_the_original_variables_reproduces_the_type(t in arb_expr(3)) {
        let mut ctx = Ctx::new_test();
        let t = t.eval(&mut ctx);
        let original = ctx.free_vars(&t);
        let p = ctx.generalize(&t, &[]);
        let args: Vec<Dnfs> = original.iter().map(|v| ctx.var(v.clone())).collect();
        let s = ctx.instantiate_at(&p, &args);
        assert_semantically_equal(&mut ctx, &s, &t);
    }
}
