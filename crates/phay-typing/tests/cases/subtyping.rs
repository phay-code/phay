//! Laws and constructed positive/negative comparisons, not an independent
//! general-purpose subtype oracle. Inputs contain no recursive definitions.

use crate::support::checks::{assert_equivalent, config};
use crate::support::config::{Basic, Definition, HierarchyBasic, Label, Variable, context};
use crate::support::strategies::{arb_basic, arb_operand, arb_variable, constructor_cases};
use crate::support::syntax::Type;
use phay_typing::poly::Substitution;
use phay_typing::types::{FieldType, RecordOpenness, TypeBasic};
use proptest::prelude::*;

proptest! {
    #![proptest_config(config("tests/proptest-regressions/subtyping.txt"))]

    #[test]
    fn every_constructor_obeys_reflexivity_and_extremes(a in arb_operand(), b in arb_operand()) {
        let (mut ctx, counts) = context::<Basic>();
        let top = ctx.top();
        let bottom = ctx.bottom();
        prop_assert!(!ctx.is_subtype(&top, &bottom));
        for syntax in constructor_cases(&a, &b) {
            let ty = syntax.lower(&mut ctx);
            prop_assert!(ctx.is_subtype(&ty, &ty));
            prop_assert!(ctx.is_equivalent(&ty, &ty));
            prop_assert!(ctx.is_subtype(&bottom, &ty));
            prop_assert!(ctx.is_subtype(&ty, &top));
        }
        prop_assert_eq!(counts.definitions(), 0);
    }

    #[test]
    fn boolean_identities_and_complements(a in arb_operand(), b in arb_operand()) {
        let (mut ctx, _) = context::<Basic>();
        let a = a.lower(&mut ctx);
        let b = b.lower(&mut ctx);
        let top = ctx.top();
        let bottom = ctx.bottom();
        let not_a = ctx.not(&a);
        let not_b = ctx.not(&b);
        let union = ctx.union(&a, &b);
        let intersection = ctx.intersect(&a, &b);
        let complement_union = ctx.not(&union);
        let complement_intersection = ctx.not(&intersection);
        let expected_union = ctx.intersect(&not_a, &not_b);
        let expected_intersection = ctx.union(&not_a, &not_b);
        assert_equivalent(&mut ctx, &complement_union, &expected_union);
        assert_equivalent(&mut ctx, &complement_intersection, &expected_intersection);
        let difference = ctx.diff(&a, &b);
        let expected = ctx.intersect(&a, &not_b);
        assert_equivalent(&mut ctx, &difference, &expected);
        let reversed_union = ctx.union(&b, &a);
        let reversed_intersection = ctx.intersect(&b, &a);
        assert_equivalent(&mut ctx, &union, &reversed_union);
        assert_equivalent(&mut ctx, &intersection, &reversed_intersection);
        for (actual, expected) in [
            (ctx.union(&a, &bottom), a), (ctx.intersect(&a, &top), a),
            (ctx.union(&a, &a), a), (ctx.intersect(&a, &a), a),
            (ctx.union(&a, &not_a), top), (ctx.intersect(&a, &not_a), bottom),
            (ctx.not(&not_a), a), (ctx.diff(&a, &a), bottom),
            (ctx.union(&a, &intersection), a), (ctx.intersect(&a, &union), a),
        ] {
            assert_equivalent(&mut ctx, &actual, &expected);
        }
    }

    #[test]
    fn boolean_associativity_and_distributivity(
        a in arb_operand(), b in arb_operand(), c in arb_operand(),
    ) {
        let (mut ctx, _) = context::<Basic>();
        let a = a.lower(&mut ctx);
        let b = b.lower(&mut ctx);
        let c = c.lower(&mut ctx);
        let ab_union = ctx.union(&a, &b);
        let bc_union = ctx.union(&b, &c);
        let ab_intersection = ctx.intersect(&a, &b);
        let bc_intersection = ctx.intersect(&b, &c);
        let ac_union = ctx.union(&a, &c);
        let ac_intersection = ctx.intersect(&a, &c);
        let left = ctx.union(&ab_union, &c);
        let right = ctx.union(&a, &bc_union);
        assert_equivalent(&mut ctx, &left, &right);
        let left = ctx.intersect(&ab_intersection, &c);
        let right = ctx.intersect(&a, &bc_intersection);
        assert_equivalent(&mut ctx, &left, &right);
        let left = ctx.intersect(&a, &bc_union);
        let right = ctx.union(&ab_intersection, &ac_intersection);
        assert_equivalent(&mut ctx, &left, &right);
        let left = ctx.union(&a, &bc_intersection);
        let right = ctx.intersect(&ab_union, &ac_union);
        assert_equivalent(&mut ctx, &left, &right);
    }

    #[test]
    fn comparison_apis_agree_and_constructed_chains_are_transitive(
        a in arb_operand(), b in arb_operand(), c in arb_operand(),
    ) {
        let (mut ctx, _) = context::<Basic>();
        let a = a.lower(&mut ctx);
        let b = b.lower(&mut ctx);
        let c = c.lower(&mut ctx);
        let forward = ctx.is_subtype(&a, &b);
        let reverse = ctx.is_subtype(&b, &a);
        prop_assert_eq!(ctx.is_equivalent(&a, &b), forward && reverse);
        prop_assert_eq!(ctx.is_equivalent(&b, &a), forward && reverse);
        let not_a = ctx.not(&a);
        let not_b = ctx.not(&b);
        prop_assert_eq!(ctx.is_subtype(&not_b, &not_a), forward);
        let difference = ctx.diff(&a, &b);
        prop_assert_eq!(ctx.is_subtype(&difference, &ctx.bottom()), forward);
        let narrow = ctx.intersect(&a, &b);
        let wide = ctx.union(&a, &c);
        prop_assert!(ctx.is_subtype(&narrow, &a));
        prop_assert!(ctx.is_subtype(&a, &wide));
        prop_assert!(ctx.is_subtype(&narrow, &wide));
    }

    #[test]
    fn products_are_covariant_and_distribute_over_components(
        a in arb_operand(), b in arb_operand(), c in arb_operand(), d in arb_operand(),
    ) {
        let (mut ctx, _) = context::<Basic>();
        let a = a.lower(&mut ctx);
        let b = b.lower(&mut ctx);
        let c = c.lower(&mut ctx);
        let d = d.lower(&mut ctx);
        let ab = ctx.intersect(&a, &b);
        let cd = ctx.intersect(&c, &d);
        let narrow = ctx.product(&ab, &cd);
        let wide = ctx.product(&a, &c);
        prop_assert!(ctx.is_subtype(&narrow, &wide));
        let other = ctx.product(&b, &d);
        let intersection = ctx.intersect(&wide, &other);
        assert_equivalent(&mut ctx, &narrow, &intersection);
        let either = ctx.union(&a, &b);
        let distributed = ctx.product(&either, &c);
        let first = ctx.product(&a, &c);
        let second = ctx.product(&b, &c);
        let expected = ctx.union(&first, &second);
        assert_equivalent(&mut ctx, &distributed, &expected);
    }

    #[test]
    fn arrows_are_contravariant_in_inputs_and_covariant_in_outputs(
        a in arb_operand(), b in arb_operand(), c in arb_operand(), d in arb_operand(),
    ) {
        let (mut ctx, _) = context::<Basic>();
        let a = a.lower(&mut ctx);
        let b = b.lower(&mut ctx);
        let c = c.lower(&mut ctx);
        let d = d.lower(&mut ctx);
        let smaller_domain = ctx.intersect(&a, &c);
        let larger_codomain = ctx.union(&b, &d);
        let narrow = ctx.arrow(&a, &b);
        let wide = ctx.arrow(&smaller_domain, &larger_codomain);
        prop_assert!(ctx.is_subtype(&narrow, &wide));
        let domain_union = ctx.union(&a, &c);
        let joined = ctx.arrow(&domain_union, &b);
        let first = ctx.arrow(&a, &b);
        let second = ctx.arrow(&c, &b);
        let expected = ctx.intersect(&first, &second);
        assert_equivalent(&mut ctx, &joined, &expected);
        let codomain_intersection = ctx.intersect(&b, &d);
        let joined = ctx.arrow(&a, &codomain_intersection);
        let second = ctx.arrow(&a, &d);
        let expected = ctx.intersect(&first, &second);
        assert_equivalent(&mut ctx, &joined, &expected);
    }

    #[test]
    fn record_fields_are_covariant_and_presence_permissions_intersect(
        a in arb_operand(), b in arb_operand(), optional_a in any::<bool>(), optional_b in any::<bool>(),
    ) {
        let (mut ctx, _) = context::<Basic>();
        let a = a.lower(&mut ctx);
        let b = b.lower(&mut ctx);
        let both = ctx.intersect(&a, &b);
        let narrow = ctx.record([(Label(0), FieldType::required(both))], RecordOpenness::Closed);
        let wide = ctx.record([(Label(0), FieldType::optional(a))], RecordOpenness::Open);
        prop_assert!(ctx.is_subtype(&narrow, &wide));
        let first = ctx.record([(Label(0), FieldType { value_type: a, allows_absence: optional_a })], RecordOpenness::Open);
        let second = ctx.record([(Label(0), FieldType { value_type: b, allows_absence: optional_b })], RecordOpenness::Closed);
        let actual = ctx.intersect(&first, &second);
        let field = FieldType { value_type: both, allows_absence: optional_a && optional_b };
        let expected = ctx.record([(Label(0), field)], RecordOpenness::Closed);
        assert_equivalent(&mut ctx, &actual, &expected);
        let fields = [(Label(0), FieldType::required(a)), (Label(1), FieldType::optional(b))];
        let forward = ctx.record(fields.clone(), RecordOpenness::Closed);
        let reverse = ctx.record(fields.into_iter().rev(), RecordOpenness::Closed);
        assert_equivalent(&mut ctx, &forward, &reverse);
    }

    #[test]
    fn basic_queries_match_consumer_semantics(a in arb_basic(), b in arb_basic()) {
        let (mut ctx, _) = context::<Basic>();
        let left = ctx.basic(a);
        let right = ctx.basic(b);
        let expected = a.bits() & !b.bits() == 0;
        prop_assert_eq!(ctx.is_subtype(&left, &right), expected);
        prop_assert_eq!(a.is_subtype_of(&b), expected);
        prop_assert_eq!(a.overlaps(&b), a.bits() & b.bits() != 0);
        prop_assert_eq!(ctx.is_equivalent(&left, &right), a == b);
    }

    #[test]
    fn injective_variable_renaming_preserves_comparisons(
        a in arb_operand(), b in arb_operand(),
    ) {
        let (mut ctx, _) = context::<Basic>();
        let left = a.lower(&mut ctx);
        let right = b.lower(&mut ctx);
        let expected = ctx.is_subtype(&left, &right);
        let bindings: Vec<_> = (0..4).flat_map(|id| [
            (Variable::Free(id), Type::Variable(Variable::Free(id + 16))),
            (Variable::Bound(id), Type::Variable(Variable::Bound(id + 16))),
        ]).collect();
        let left = a.substitute(&bindings).lower(&mut ctx);
        let right = b.substitute(&bindings).lower(&mut ctx);
        prop_assert_eq!(ctx.is_subtype(&left, &right), expected);
    }

    #[test]
    fn construction_order_and_unrelated_definitions_do_not_change_comparisons(
        a in arb_operand(), b in arb_operand(),
    ) {
        let (mut first, _) = context::<Basic>();
        let left = a.lower(&mut first);
        let right = b.lower(&mut first);
        let subtype = first.is_subtype(&left, &right);
        let equivalent = first.is_equivalent(&left, &right);

        let (mut second, _) = context::<Basic>();
        // Change registration order before lowering the same syntax. Handles
        // remain in their own contexts; only public comparison results cross.
        for bits in (0..=Basic::UNIVERSE).rev() {
            second.basic(Basic::from_bits(bits));
        }
        for id in (0..4).rev() {
            second.var(Variable::Bound(id));
            second.var(Variable::Free(id));
        }
        let fields = (0..4).rev().map(|id| (Label(id), FieldType::optional(second.top())));
        let fields: Vec<_> = fields.collect();
        second.record(fields, RecordOpenness::Open);
        second.define(Definition::Named(0), vec![], second.top());
        let right = b.lower(&mut second);
        let left = a.lower(&mut second);
        prop_assert_eq!(second.is_subtype(&left, &right), subtype);
        prop_assert_eq!(second.is_equivalent(&left, &right), equivalent);
    }

    #[test]
    fn variable_classification_does_not_make_comparison_choose_a_substitution(variable in arb_variable()) {
        let (mut ctx, _) = context::<Basic>();
        let other = match variable {
            Variable::Free(id) => Variable::Bound(id),
            Variable::Bound(id) => Variable::Free(id),
            Variable::Generated(_) => unreachable!(),
        };
        let a = ctx.var(variable);
        let b = ctx.var(other);
        prop_assert!(!ctx.is_subtype(&a, &b));
        prop_assert!(!ctx.is_subtype(&b, &a));
        let not_a = ctx.not(&a);
        let record = ctx.record([(Label(0), FieldType::required(not_a))], RecordOpenness::Open);
        let guarded = ctx.intersect(&a, &record);
        prop_assert!(!ctx.is_subtype(&guarded, &ctx.bottom()));
        prop_assert!(!ctx.is_equivalent(&guarded, &record));
        let mut sigma = Substitution::new();
        sigma.bind(ctx.fresh_var(), ctx.top());
        let unchanged = ctx.substitute(&sigma, &guarded);
        assert_equivalent(&mut ctx, &unchanged, &guarded);
    }
}

#[test]
fn known_counterexamples_and_kind_boundaries() {
    let (mut ctx, _) = context::<Basic>();
    let a = ctx.basic(Basic::from_bits(1));
    let b = ctx.basic(Basic::from_bits(2));
    let basic_top = ctx.basic(Basic::from_bits(Basic::UNIVERSE));
    let top = ctx.top();
    let bottom = ctx.bottom();
    let empty_basic = ctx.basic(Basic::from_bits(0));
    assert_equivalent(&mut ctx, &empty_basic, &bottom);
    let product_top = ctx.product(&top, &top);
    let arrow_top = ctx.arrow(&bottom, &bottom);
    let record_top = ctx.record([], RecordOpenness::Open);
    let kinds = [basic_top, product_top, arrow_top, record_top];
    for (i, kind) in kinds.iter().enumerate() {
        assert!(!ctx.is_subtype(kind, &bottom));
        assert!(!ctx.is_subtype(&top, kind));
        for other in &kinds[i + 1..] {
            let intersection = ctx.intersect(kind, other);
            assert_equivalent(&mut ctx, &intersection, &bottom);
            assert!(!ctx.is_subtype(kind, other));
            assert!(!ctx.is_subtype(other, kind));
        }
    }
    let universe = kinds.iter().fold(bottom, |acc, kind| ctx.union(&acc, kind));
    assert_equivalent(&mut ctx, &universe, &top);
    let pair = ctx.product(&a, &b);
    let swapped = ctx.product(&b, &a);
    assert!(!ctx.is_subtype(&pair, &swapped));
    let function = ctx.arrow(&a, &a);
    let wrong_output = ctx.arrow(&a, &b);
    assert!(!ctx.is_subtype(&function, &wrong_output));
    let bigger_domain = ctx.union(&a, &b);
    let more_inputs = ctx.arrow(&bigger_domain, &a);
    assert!(ctx.is_subtype(&more_inputs, &function));
    assert!(!ctx.is_subtype(&function, &more_inputs));
    let accepts_a = ctx.arrow(&a, &top);
    assert!(!ctx.is_equivalent(&accepts_a, &arrow_top));
    let diverges = ctx.arrow(&a, &bottom);
    assert!(!ctx.is_subtype(&diverges, &bottom));
    let empty = ctx.record([], RecordOpenness::Closed);
    let required = ctx.record([(Label(0), FieldType::required(a))], RecordOpenness::Closed);
    let optional = ctx.record([(Label(0), FieldType::optional(a))], RecordOpenness::Closed);
    assert!(ctx.is_subtype(&required, &optional));
    assert!(!ctx.is_subtype(&optional, &required));
    assert!(!ctx.is_subtype(&empty, &required));
    let other_label = ctx.record([(Label(1), FieldType::required(a))], RecordOpenness::Closed);
    assert!(!ctx.is_subtype(&required, &other_label));
}

#[test]
fn record_defaults_depend_on_both_values_and_absence_permissions() {
    let (mut ctx, _) = context::<Basic>();
    let top = ctx.top();
    let bottom = ctx.bottom();
    let empty = ctx.record([], RecordOpenness::Closed);
    let all = ctx.record([], RecordOpenness::Open);
    for openness in [RecordOpenness::Open, RecordOpenness::Closed] {
        let required_bottom = ctx.record([(Label(0), FieldType::required(bottom))], openness);
        assert_equivalent(&mut ctx, &required_bottom, &bottom);
        let optional_bottom = ctx.record([(Label(0), FieldType::optional(bottom))], openness);
        assert!(!ctx.is_subtype(&optional_bottom, &bottom));
        let optional_top = ctx.record([(Label(0), FieldType::optional(top))], openness);
        let required_top = ctx.record([(Label(0), FieldType::required(top))], openness);
        assert!(ctx.is_subtype(&required_top, &optional_top));
        assert!(!ctx.is_subtype(&optional_top, &required_top));
        if openness == RecordOpenness::Closed {
            assert_equivalent(&mut ctx, &optional_bottom, &empty);
            assert!(!ctx.is_equivalent(&optional_top, &all));
        } else {
            assert_equivalent(&mut ctx, &optional_top, &all);
            assert!(!ctx.is_equivalent(&optional_bottom, &all));
        }
    }
    // An open default includes labels outside the generator's finite registry.
    let fresh_label = ctx.record(
        [(Label(250), FieldType::required(top))],
        RecordOpenness::Closed,
    );
    assert!(ctx.is_subtype(&fresh_label, &all));
    assert!(!ctx.is_subtype(&fresh_label, &empty));
}

#[test]
fn hierarchical_basics_keep_strict_containment_and_residual_values() {
    let (mut ctx, _) = context::<HierarchyBasic>();
    let integer = ctx.basic(HierarchyBasic::Integer);
    let number = ctx.basic(HierarchyBasic::Number);
    let text = ctx.basic(HierarchyBasic::Text);
    assert!(ctx.is_subtype(&integer, &number));
    assert!(!ctx.is_subtype(&number, &integer));
    let remainder = ctx.diff(&number, &integer);
    assert!(!ctx.is_subtype(&remainder, &ctx.bottom()));
    let disjoint = ctx.intersect(&number, &text);
    assert!(ctx.is_equivalent(&disjoint, &ctx.bottom()));
}
