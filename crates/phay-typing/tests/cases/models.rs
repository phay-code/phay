//! Independent ground-type answers. Generated syntax is sampled, but the model
//! covers all semantic observations of each query within its declared fragment.
//! The separate catalog test exhausts every ordered pair in an explicit list.

use crate::support::checks::config;
use crate::support::config::{Basic, Context, HierarchyBasic, Label, context};
use crate::support::models::{arrows, data};
use crate::support::strategies::{arb_flat_arrow_formula, arb_ground_data};
use crate::support::syntax::{Field, Type};
use phay_typing::types::TypeBasic;
use proptest::prelude::*;

fn check(ctx: &mut Context, a: &Type, b: &Type, expected: (bool, bool)) {
    let left = a.lower(ctx);
    let right = b.lower(ctx);
    assert_eq!(
        ctx.is_subtype(&left, &right),
        expected.0,
        "containment: {a:?} <= {b:?}"
    );
    assert_eq!(
        ctx.is_equivalent(&left, &right),
        expected.1,
        "equivalence: {a:?} == {b:?}"
    );
}

proptest! {
    #![proptest_config(config("tests/proptest-regressions/models.txt"))]

    #[test]
    fn mixed_data_queries_match_all_observable_value_classes(a in arb_ground_data(), b in arb_ground_data()) {
        let expected = data::compare(&a,&b);
        let (mut ctx,_) = context::<Basic>();
        check(&mut ctx,&a,&b,expected);
        let left = a.lower(&mut ctx);
        let right = b.lower(&mut ctx);
        let simplified_left = ctx.simplify(&left);
        let simplified_right = ctx.simplify(&right);
        prop_assert_eq!(ctx.is_subtype(&simplified_left,&right),expected.0);
        prop_assert_eq!(ctx.is_subtype(&left,&simplified_right),expected.0);
        prop_assert_eq!(ctx.is_equivalent(&simplified_left,&simplified_right),expected.1);
    }

    #[test]
    fn first_order_arrow_booleans_match_relation_observations(a in arb_flat_arrow_formula(), b in arb_flat_arrow_formula()) {
        let expected = arrows::compare(&a,&b);
        let (mut ctx,_) = context::<Basic>();
        check(&mut ctx,&a,&b,expected);
        let left = a.lower(&mut ctx);
        let right = b.lower(&mut ctx);
        let simplified = ctx.simplify(&left);
        prop_assert_eq!(ctx.is_subtype(&simplified,&right),expected.0);
    }
}

#[test]
fn all_basic_pairs_match_direct_set_membership() {
    let (mut ctx, _) = context::<Basic>();
    for a in 0..16 {
        for b in 0..16 {
            let basic_a = Basic::from_bits(a);
            let basic_b = Basic::from_bits(b);
            assert_eq!(basic_a.is_subtype_of(&basic_b), a & !b == 0);
            assert_eq!(basic_a.overlaps(&basic_b), a & b != 0);
            check(
                &mut ctx,
                &Type::Basic(basic_a),
                &Type::Basic(basic_b),
                (a & !b == 0, a == b),
            );
        }
    }
    let (mut ctx, _) = context::<HierarchyBasic>();
    let family = [
        (HierarchyBasic::Number, 3u8),
        (HierarchyBasic::Integer, 1),
        (HierarchyBasic::Text, 4),
    ];
    for (a, a_bits) in &family {
        for (b, b_bits) in &family {
            assert_eq!(a.is_subtype_of(b), a_bits & !b_bits == 0);
            assert_eq!(a.overlaps(b), a_bits & b_bits != 0);
            let left = ctx.basic(*a);
            let right = ctx.basic(*b);
            assert_eq!(ctx.is_subtype(&left, &right), a_bits & !b_bits == 0);
            assert_eq!(ctx.is_equivalent(&left, &right), a_bits == b_bits);
        }
    }
}

/// 52 base syntaxes and their 52 complements: extremes, all 16 basics,
/// 16 two-region products, 16 single-field records, and both empty defaults.
fn data_catalog() -> Vec<Type> {
    let mut types = vec![Type::Top, Type::Bottom];
    types.extend((0..16).map(|mask| Type::Basic(Basic::from_bits(mask))));
    for a in 0..4 {
        for b in 0..4 {
            types.push(Type::Product(
                Box::new(Type::Basic(Basic::from_bits(a))),
                Box::new(Type::Basic(Basic::from_bits(b))),
            ));
        }
        for open in [false, true] {
            for allows_absence in [false, true] {
                types.push(Type::Record {
                    fields: vec![Field {
                        label: Label(0),
                        value: Type::Basic(Basic::from_bits(a)),
                        allows_absence,
                    }],
                    open,
                });
            }
        }
    }
    types.extend([
        Type::Record {
            fields: vec![],
            open: false,
        },
        Type::Record {
            fields: vec![],
            open: true,
        },
    ]);
    assert_eq!(types.len(), 52);
    types.extend(
        types
            .clone()
            .into_iter()
            .map(|ty| Type::Complement(Box::new(ty))),
    );
    types
}

#[test]
fn every_ordered_pair_in_the_ground_data_catalog_matches_the_model() {
    let types = data_catalog();
    let (mut ctx, _) = context::<Basic>();
    for a in &types {
        for b in &types {
            check(&mut ctx, a, b, data::compare(a, b));
        }
    }
}

#[test]
fn every_pair_of_first_order_arrow_atoms_and_their_complements_matches_the_model() {
    let mut types = Vec::new();
    for domain in 0..4 {
        for output in 0..8 {
            // Every subset of the three observable output regions is expressible.
            let codomain = if output & 4 == 0 {
                Type::Basic(Basic::from_bits(output))
            } else {
                Type::Complement(Box::new(Type::Basic(Basic::from_bits(3 ^ (output & 3)))))
            };
            types.push(Type::Arrow(
                Box::new(Type::Basic(Basic::from_bits(domain))),
                Box::new(codomain),
            ));
        }
    }
    types.extend(
        types
            .clone()
            .into_iter()
            .map(|ty| Type::Complement(Box::new(ty))),
    );
    let (mut ctx, _) = context::<Basic>();
    for a in &types {
        for b in &types {
            check(&mut ctx, a, b, arrows::compare(a, b));
        }
    }
}

#[test]
fn nested_record_defaults_and_arrow_output_correlations_keep_counterexamples() {
    let open = Type::Record {
        fields: vec![],
        open: true,
    };
    let empty = Type::Record {
        fields: vec![],
        open: false,
    };
    let nonempty = Type::Difference(Box::new(open.clone()), Box::new(empty));
    let wrap = |value| Type::Record {
        fields: vec![Field {
            label: Label(0),
            value,
            allows_absence: false,
        }],
        open: false,
    };
    let a = wrap(open);
    let b = wrap(nonempty);
    let (mut ctx, _) = context::<Basic>();
    assert_eq!(data::compare(&a, &b), (false, false));
    check(&mut ctx, &a, &b, data::compare(&a, &b));
    check(&mut ctx, &b, &a, data::compare(&b, &a));

    let arrow = |mask| {
        Type::Arrow(
            Box::new(Type::Basic(Basic::from_bits(1))),
            Box::new(Type::Basic(Basic::from_bits(mask))),
        )
    };
    let either_output = arrow(3);
    let either_arrow = Type::Union(Box::new(arrow(1)), Box::new(arrow(2)));
    assert_eq!(
        arrows::compare(&either_output, &either_arrow),
        (false, false)
    );
    check(
        &mut ctx,
        &either_output,
        &either_arrow,
        arrows::compare(&either_output, &either_arrow),
    );
}
