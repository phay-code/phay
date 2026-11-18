use super::*;
use crate::constraints::Constraint;
use crate::testing::{Basic, Ctx, Var, assert_semantically_equal};

fn registry(context: &Ctx, types: &[crate::types::Dnfs]) -> VariableRegistry<Var> {
    let constraints: Vec<_> = types
        .iter()
        .map(|&ty| Constraint {
            subtype: ty,
            supertype: context.top(),
        })
        .collect();
    VariableRegistry::from_constraints(context, &constraints, &[])
}

#[test]
fn empty_merge_does_not_allocate_bdds() {
    let mut context = Ctx::new_test();
    let registry = registry(&context, &[]);
    let mut merged = MergedConstraintSet::default();
    merged.extend(&mut context, &registry, &[]);
    assert!(merged.rows().is_empty());
    assert_eq!(context.basics.node_count(), 0);
    assert_eq!(context.products.node_count(), 0);
    assert_eq!(context.arrows.node_count(), 0);
    assert_eq!(context.records.node_count(), 0);
}

#[test]
fn rows_are_ordered_and_missing_bounds_use_global_defaults() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let beta = context.var(Var::Bound(0));
    let registry = registry(&context, &[alpha, beta]);
    let a = registry.id(&Var::Free(0)).unwrap();
    let b = registry.id(&Var::Bound(0)).unwrap();
    let int = context.basic(Basic::Int);
    let mut merged = MergedConstraintSet::default();
    merged.extend(
        &mut context,
        &registry,
        &[
            Bound::Upper {
                variable: b,
                ty: int,
            },
            Bound::Lower {
                variable: a,
                ty: int,
            },
        ],
    );
    assert_eq!(
        merged.rows(),
        &[
            BoundsRow {
                variable: a,
                lower: int,
                upper: context.top()
            },
            BoundsRow {
                variable: b,
                lower: context.bottom(),
                upper: int
            },
        ]
    );
}

#[test]
fn merging_unions_lowers_and_intersects_uppers_across_kinds() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let registry = registry(&context, &[alpha]);
    let a = registry.id(&Var::Free(0)).unwrap();
    let int = context.basic(Basic::Int);
    let bool_ = context.basic(Basic::Bool);
    let pair = context.product(&int, &bool_);
    let lower = context.union(&int, &pair);
    let upper1 = context.union(&lower, &bool_);
    let not_bool = context.not(&bool_);
    let mut merged = MergedConstraintSet::default();
    merged.extend(
        &mut context,
        &registry,
        &[
            Bound::Lower {
                variable: a,
                ty: int,
            },
            Bound::Lower {
                variable: a,
                ty: pair,
            },
            Bound::Upper {
                variable: a,
                ty: upper1,
            },
            Bound::Upper {
                variable: a,
                ty: not_bool,
            },
        ],
    );
    let row = merged.rows()[0];
    assert_semantically_equal(&mut context, &row.lower, &lower);
    assert_semantically_equal(&mut context, &row.upper, &lower);
    // Merging alone also permits an inconsistent interval.
    merged.extend(
        &mut context,
        &registry,
        &[Bound::Upper {
            variable: a,
            ty: bool_,
        }],
    );
    assert!(!context.is_subtype(&merged.rows()[0].lower, &merged.rows()[0].upper));
}

#[test]
fn merging_preserves_lazy_unions_and_skips_exact_duplicates() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let beta = context.var(Var::Free(1));
    let gamma = context.var(Var::Free(2));
    let registry = registry(&context, &[alpha, beta, gamma]);
    let a = registry.id(&Var::Free(0)).unwrap();
    let either = context.union(&beta, &gamma);
    let bounds = [
        Bound::Lower {
            variable: a,
            ty: either,
        },
        Bound::Upper {
            variable: a,
            ty: either,
        },
    ];
    let mut merged = MergedConstraintSet::default();
    merged.extend(&mut context, &registry, &bounds);
    let before = (
        context.basics.node_count(),
        context.products.node_count(),
        context.arrows.node_count(),
        context.records.node_count(),
    );
    merged.extend(&mut context, &registry, &bounds);
    assert_eq!(
        before,
        (
            context.basics.node_count(),
            context.products.node_count(),
            context.arrows.node_count(),
            context.records.node_count()
        )
    );
    assert_eq!(merged.rows()[0].lower, either);
    assert_eq!(merged.rows()[0].upper, either);
    assert_eq!(context.basics.lazy(either.basics), gamma.basics);
    assert_eq!(context.products.lazy(either.products), gamma.products);
    assert_eq!(context.arrows.lazy(either.arrows), gamma.arrows);
}

#[test]
fn merging_does_not_resolve_references() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let registry = registry(&context, &[alpha]);
    let variable = registry.id(&Var::Free(0)).unwrap();
    let def = context.new_def_id();
    let unresolved = context.reference(def, vec![]);
    let mut merged = MergedConstraintSet::default();
    merged.extend(
        &mut context,
        &registry,
        &[Bound::Upper {
            variable,
            ty: unresolved,
        }],
    );
    assert_eq!(merged.rows()[0].upper, unresolved);
}

#[test]
#[should_panic(expected = "cannot merge a bound on a protected variable")]
fn protected_variables_cannot_receive_bounds() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let constraints = [Constraint {
        subtype: alpha,
        supertype: context.top(),
    }];
    let registry = VariableRegistry::from_constraints(&context, &constraints, &[Var::Free(0)]);
    let variable = registry.id(&Var::Free(0)).unwrap();
    let bottom = context.bottom();
    MergedConstraintSet::default().extend(
        &mut context,
        &registry,
        &[Bound::Upper {
            variable,
            ty: bottom,
        }],
    );
}
