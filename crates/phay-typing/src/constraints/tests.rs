use super::*;
use crate::testing::{Basic, Ctx, Var, arb_expr};
use proptest::prelude::*;

fn node_counts(context: &Ctx) -> (usize, usize, usize, usize) {
    (
        context.basics.node_count(),
        context.products.node_count(),
        context.arrows.node_count(),
        context.records.node_count(),
    )
}

#[test]
fn fixed_subtype_checks_protect_both_variable_classes_and_reference_arguments() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    for variable in [Var::Free(0), Var::Bound(0)] {
        let alpha = ctx.var(variable.clone());
        let smaller = ctx.intersect(&alpha, &int);
        assert_eq!(
            poll_subtype(&mut ctx, &smaller, &alpha, 256),
            Poll::Ready(true)
        );
        assert_eq!(
            poll_subtype(&mut ctx, &alpha, &int, 256),
            Poll::Ready(false)
        );
        assert_eq!(
            poll_subtype(&mut ctx, &int, &alpha, 256),
            Poll::Ready(false)
        );
        let def = ctx.new_def_id();
        ctx.define(def.clone(), vec![variable], alpha);
        let reference = ctx.reference(def, vec![alpha]);
        assert_eq!(
            poll_subtype(&mut ctx, &reference, &int, 256),
            Poll::Ready(false)
        );
        assert_eq!(
            poll_subtype(&mut ctx, &int, &reference, 256),
            Poll::Ready(false)
        );
        assert_eq!(
            poll_subtype(&mut ctx, &reference, &alpha, 256),
            Poll::Ready(true)
        );
    }
}

#[test]
fn fixed_subtype_zero_fuel_is_unknown_except_for_identical_handles() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let alpha = ctx.var(Var::Bound(0));
    let before = node_counts(&ctx);
    assert_eq!(poll_subtype(&mut ctx, &alpha, &alpha, 0), Poll::Ready(true));
    assert_eq!(poll_subtype(&mut ctx, &alpha, &int, 0), Poll::Pending);
    assert_eq!(node_counts(&ctx), before);
}

#[test]
fn registry_collects_and_protects_variables_in_record_values_and_arguments() {
    use crate::types::{FieldType, RecordOpenness};
    let mut ctx = Ctx::new_test();
    let free = ctx.var(Var::Free(0));
    let bound = ctx.var(Var::Bound(1));
    let def = ctx.new_def_id();
    let reference = ctx.reference(def, vec![bound]);
    let body = ctx.record(
        [
            ("x", FieldType::required(free)),
            ("y", FieldType::optional(reference)),
        ],
        RecordOpenness::Open,
    );
    let before = node_counts(&ctx);
    let registry = VariableRegistry::from_constraints(
        &ctx,
        &[Constraint {
            subtype: body,
            supertype: ctx.bottom(),
        }],
        &[Var::Bound(1)],
    );
    assert_eq!(
        registry.role(registry.id(&Var::Free(0)).unwrap()),
        VariableRole::Substitutable
    );
    assert_eq!(
        registry.role(registry.id(&Var::Bound(1)).unwrap()),
        VariableRole::Protected
    );
    assert_eq!(node_counts(&ctx), before);
}

#[test]
fn factored_instance_requirements_share_one_substitution() {
    let mut context = Ctx::new_test();
    let int = context.basic(Basic::Int);
    let bool_ = context.basic(Basic::Bool);
    let alpha = context.var(Var::Bound(0));
    let product_current = context.product(&int, &int);
    let positive = context.product(&alpha, &context.top());
    let excluded = context.product(&alpha, &int);
    let negative = context.not(&excluded);
    let arrow_current = context.arrow(&int, &bool_);
    let domain = context.arrow(&alpha, &context.top());
    let codomain = context.arrow(&int, &alpha);
    for (current, requirements) in [
        (product_current, [positive, negative]),
        (arrow_current, [domain, codomain]),
    ] {
        let ancestor = context.intersect(&requirements[0], &requirements[1]);
        // Separate witnesses exist, but they conflict. Each occurrence of
        // alpha must use the same fresh variable and the same solution.
        for requirement in requirements {
            assert!(is_subtype_of_instance(&mut context, &current, &requirement));
        }
        assert!(!is_subtype_of_instance(&mut context, &current, &ancestor));
        assert!(!is_subtype_of_conjunction_instance(
            &mut context,
            &current,
            &ancestor,
            &requirements
        ));
    }
}

#[test]
fn factoring_keeps_registry_order_from_the_original_inequality() {
    let mut context = Ctx::new_test();
    let int = context.basic(Basic::Int);
    let alpha = context.var(Var::Free(0));
    let beta = context.var(Var::Bound(0));
    let fixed = context.var(Var::Bound(1));
    let first = context.product(&alpha, &int);
    let second = context.product(&beta, &int);
    let ancestor = context.intersect(&first, &second);
    assert_eq!(
        context.all_vars(&ancestor),
        vec![Var::Free(0), Var::Bound(0)]
    );
    let current = context.product(&fixed, &int);
    // Visit beta's requirement first, contrary to original ancestor order.
    let (constraints, registry) =
        instance_constraints(&mut context, &current, &ancestor, &[second, first]);
    let fresh_beta = context.all_vars(&constraints[0].supertype).pop().unwrap();
    let fresh_alpha = context.all_vars(&constraints[1].supertype).pop().unwrap();
    assert_eq!(registry.id(&fresh_alpha), Some(VariableId(0)));
    assert_eq!(registry.id(&fresh_beta), Some(VariableId(1)));
    assert_eq!(registry.id(&Var::Bound(1)), Some(VariableId(2)));
    assert_eq!(registry.role(VariableId(2)), VariableRole::Protected);
    assert_eq!(registry.variables.len(), 3);
}

#[test]
fn factored_requirements_keep_variables_erased_from_the_combined_renaming() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let beta = context.var(Var::Bound(0));
    let int = context.basic(Basic::Int);
    let either = context.union(&alpha, &int);
    let absorbed = context.intersect(&either, &int);
    let first = context.product(&beta, &int);
    let second = context.product(&absorbed, &int);
    let excluded = context.product(&int, &int);
    let negative = context.not(&excluded);
    let positive = context.intersect(&first, &second);
    let ancestor = context.intersect(&positive, &negative);
    let current = context.product(&int, &int);
    let (constraints, registry) = instance_constraints(
        &mut context,
        &current,
        &ancestor,
        &[first, second, negative],
    );
    let recombined = constraints.iter().fold(context.top(), |ty, constraint| {
        context.intersect(&ty, &constraint.supertype)
    });
    assert_eq!(recombined, context.bottom());
    let fresh_beta = context.all_vars(&constraints[0].supertype).pop().unwrap();
    assert_eq!(registry.id(&fresh_beta), Some(VariableId(0)));
    assert_eq!(registry.variables.len(), 2);
    let (reversed, registry) = instance_constraints(
        &mut context,
        &current,
        &ancestor,
        &[negative, second, first],
    );
    let fresh_beta = context.all_vars(&reversed[2].supertype).pop().unwrap();
    assert_eq!(registry.id(&fresh_beta), Some(VariableId(0)));
    assert!(!is_subtype_of_conjunction_instance(
        &mut context,
        &current,
        &ancestor,
        &[first, second, negative]
    ));
}

#[test]
fn instance_subtyping_accepts_exact_repeats_without_processing_bdds() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Bound(0));
    let before = node_counts(&context);
    assert!(is_subtype_of_instance(&mut context, &alpha, &alpha));
    assert_eq!(node_counts(&context), before);
}

#[test]
fn instance_subtyping_protects_every_current_variable() {
    let mut context = Ctx::new_test();
    let int = context.basic(Basic::Int);
    let ancestor = context.product(&int, &int);
    for variable in [Var::Free(0), Var::Bound(0)] {
        let alpha = context.var(variable);
        let current = context.product(&alpha, &int);
        // Instantiating the current alpha to bottom would incorrectly make
        // this succeed. It must remain arbitrary, even when non-free.
        assert!(!is_subtype_of_instance(&mut context, &current, &ancestor));
    }
}

#[test]
fn instance_subtyping_renames_shared_names_apart() {
    let mut context = Ctx::new_test();
    for variable in [Var::Free(0), Var::Bound(0)] {
        let alpha = context.var(variable);
        let ancestor = context.product(&alpha, &alpha);
        let current = context.product(&alpha, &context.top());
        // The ancestor's alpha can become top, independently of the
        // protected current alpha with the same original name.
        assert!(is_subtype_of_instance(&mut context, &current, &ancestor));
    }
}

#[test]
fn instance_subtyping_keeps_the_containment_direction() {
    let mut context = Ctx::new_test();
    let int = context.basic(Basic::Int);
    let bool_ = context.basic(Basic::Bool);
    let both = context.union(&int, &bool_);
    let narrow = context.product(&int, &int);
    let wide = context.product(&both, &int);
    assert!(is_subtype_of_instance(&mut context, &narrow, &wide));
    assert!(!is_subtype_of_instance(&mut context, &wide, &narrow));
}

#[test]
fn arrow_instance_subtyping_respects_variance_and_protects_current_variables() {
    let mut context = Ctx::new_test();
    let int = context.basic(Basic::Int);
    let bool_ = context.basic(Basic::Bool);
    let either = context.union(&int, &bool_);
    let alpha = context.var(Var::Bound(0));
    let domain = context.union(&int, &alpha);
    let ancestor = context.arrow(&domain, &alpha);
    // A solution requires Int <= alpha <= (Int | Bool).
    let current = context.arrow(&either, &int);
    assert!(is_subtype_of_instance(&mut context, &current, &ancestor));
    // This would require Bool <= alpha <= Int, which is inconsistent.
    let incompatible = context.arrow(&int, &bool_);
    assert!(!is_subtype_of_instance(
        &mut context,
        &incompatible,
        &ancestor
    ));
    let fixed = context.arrow(&int, &int);
    for variable in [Var::Free(0), Var::Bound(0)] {
        let beta = context.var(variable);
        let current = context.arrow(&beta, &int);
        assert!(!is_subtype_of_instance(&mut context, &current, &fixed));
        let extra = context.intersect(&fixed, &beta);
        assert!(is_subtype_of_instance(&mut context, &extra, &ancestor));
    }
}

#[test]
fn instance_subtyping_checks_conflicting_bounds_and_compound_instances() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Bound(0));
    let not_alpha = context.not(&alpha);
    let ancestor = context.product(&alpha, &not_alpha);
    let int = context.basic(Basic::Int);
    let bool_ = context.basic(Basic::Bool);
    let str_ = context.basic(Basic::Str);
    let good = context.product(&int, &bool_);
    let bad = context.product(&int, &int);
    assert!(is_subtype_of_instance(&mut context, &good, &ancestor));
    assert!(!is_subtype_of_instance(&mut context, &bad, &ancestor));
    let pair = context.product(&bool_, &str_);
    let replacement = context.union(&int, &pair);
    let complement = context.not(&replacement);
    let instance = context.product(&replacement, &complement);
    let extra = context.var(Var::Free(0));
    let extended = context.intersect(&instance, &extra);
    assert!(is_subtype_of_instance(&mut context, &instance, &ancestor));
    assert!(is_subtype_of_instance(&mut context, &extended, &ancestor));
}

#[test]
fn instance_subtyping_renames_reference_arguments_without_captures() {
    let mut context = Ctx::new_test();
    let def = context.new_def_id();
    let parameter = Var::Bound(1);
    let p = context.var(parameter.clone());
    let not_p = context.not(&p);
    let body = context.product(&p, &not_p);
    context.define(def.clone(), vec![parameter], body);
    let alpha = context.var(Var::Bound(0));
    let ancestor = context.reference(def, vec![alpha]);
    let int = context.basic(Basic::Int);
    let bool_ = context.basic(Basic::Bool);
    let good = context.product(&int, &bool_);
    let bad = context.product(&int, &int);
    assert!(is_subtype_of_instance(&mut context, &good, &ancestor));
    assert!(!is_subtype_of_instance(&mut context, &bad, &ancestor));
}

#[test]
fn instance_subtyping_uses_constructor_semantics_not_structural_equality() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let empty = context.product(&context.bottom(), &alpha);
    let ancestor = context.basic(Basic::Int);
    assert!(is_subtype_of_instance(&mut context, &empty, &ancestor));
}

#[test]
fn instance_subtyping_does_not_force_unneeded_lazy_unions() {
    let mut context = Ctx::new_test();
    let int = context.basic(Basic::Int);
    let mut component = int;
    let mut ancestor = context.bottom();
    for _ in 0..24 {
        let pair = context.product(&component, &int);
        ancestor = context.union(&ancestor, &pair);
        component = pair;
    }
    assert_ne!(
        context.products.lazy(ancestor.products),
        context.products.bottom()
    );
    let before = node_counts(&context);
    let bottom = context.bottom();
    assert!(is_subtype_of_instance(&mut context, &bottom, &ancestor));
    assert_eq!(node_counts(&context), before);
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 256, failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn instance_subtyping_accepts_substitution_witnesses_and_extra_intersections(
        ancestor in arb_expr(2), replacements in prop::array::uniform4(arb_expr(1)),
        extra in arb_expr(1),
    ) {
        let mut context = Ctx::new_test();
        let ancestor = ancestor.eval(&mut context);
        let mut sigma = Substitution::new();
        for (index, replacement) in replacements.iter().enumerate() {
            let ty = replacement.eval(&mut context);
            sigma.bind(Var::Free(index as u32), ty);
        }
        let instance = context.substitute(&sigma, &ancestor);
        let extra = extra.eval(&mut context);
        let current = context.intersect(&instance, &extra);
        prop_assert!(is_subtype_of_instance(&mut context, &current, &ancestor));
    }
}

#[test]
fn constraints_store_full_types_without_changing_lazy_bdds() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let beta = context.var(Var::Free(1));
    let either = context.union(&alpha, &beta);
    let before = node_counts(&context);

    let constraints: ConstraintSet = vec![
        Constraint {
            subtype: either,
            supertype: alpha,
        },
        Constraint {
            subtype: beta,
            supertype: either,
        },
    ];
    let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);

    assert_eq!(constraints[0].subtype, either);
    assert_eq!(constraints[0].supertype, alpha);
    assert_eq!(constraints[1].subtype, beta);
    assert_eq!(constraints[1].supertype, either);
    assert_eq!(registry.variables, vec![Var::Free(0), Var::Free(1)]);
    assert_eq!(context.basics.lazy(either.basics), beta.basics);
    assert_eq!(context.products.lazy(either.products), beta.products);
    assert_eq!(context.arrows.lazy(either.arrows), beta.arrows);
    assert_eq!(node_counts(&context), before);
}

#[test]
fn normalized_bounds_distinguish_lower_and_upper_directions() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let constraints = vec![Constraint {
        subtype: alpha,
        supertype: context.top(),
    }];
    let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);
    let variable = registry.id(&Var::Free(0)).unwrap();
    let int = context.basic(Basic::Int);
    let lower = Bound::Lower { variable, ty: int };
    let upper = Bound::Upper { variable, ty: int };
    let normalized: NormalizedConstraintSet = vec![lower, upper];

    assert_ne!(lower, upper);
    assert_eq!(normalized, vec![lower, upper]);
    assert!(matches!(normalized[0], Bound::Lower { ty, .. } if ty == int));
    assert!(matches!(normalized[1], Bound::Upper { ty, .. } if ty == int));
}

#[test]
fn bounds_rows_default_to_the_full_type_universe() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let constraints = vec![Constraint {
        subtype: alpha,
        supertype: context.top(),
    }];
    let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);
    let variable = registry.id(&Var::Free(0)).unwrap();
    let before = node_counts(&context);
    let row = BoundsRow::new(variable, &context);

    assert_eq!(row.variable, variable);
    assert_eq!(row.lower, context.bottom());
    assert_eq!(row.upper, context.top());
    assert_eq!(node_counts(&context), before);
}

#[test]
fn registry_orders_substitutable_variables_before_protected_ones() {
    let mut context = Ctx::new_test();
    let protected_free = context.var(Var::Free(0));
    let substitutable_free = context.var(Var::Free(1));
    let substitutable_bound = context.var(Var::Bound(0));
    let protected_bound = context.var(Var::Bound(1));
    let constraints = vec![
        Constraint {
            subtype: protected_free,
            supertype: substitutable_free,
        },
        Constraint {
            subtype: substitutable_bound,
            supertype: protected_bound,
        },
    ];
    // Protected-list order does not override first-encounter order.
    let registry =
        VariableRegistry::from_constraints(&context, &constraints, &[Var::Bound(1), Var::Free(0)]);
    let expected = [Var::Free(1), Var::Bound(0), Var::Free(0), Var::Bound(1)];

    for (index, variable) in expected.iter().enumerate() {
        let id = registry.id(variable).unwrap();
        assert_eq!(id, VariableId(index));
        assert_eq!(registry.variable(id), variable);
        assert_eq!(
            registry.role(id),
            if index < 2 {
                VariableRole::Substitutable
            } else {
                VariableRole::Protected
            }
        );
    }
    let ids = expected.map(|variable| registry.id(&variable).unwrap());
    assert!(ids.windows(2).all(|pair| pair[0] < pair[1]));
}

#[test]
fn registry_deduplicates_variables_across_constraints_and_fields() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let constraint = Constraint {
        subtype: alpha,
        supertype: alpha,
    };
    let registry = VariableRegistry::from_constraints(
        &context,
        &[constraint, constraint],
        &[Var::Free(0), Var::Free(0)],
    );

    assert_eq!(registry.variables, vec![Var::Free(0)]);
    let id = registry.id(&Var::Free(0)).unwrap();
    assert_eq!(registry.role(id), VariableRole::Protected);
    assert_eq!(registry.id(&Var::Bound(0)), None);
}

#[test]
fn registry_collects_non_free_variables_in_nested_reference_arguments() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Bound(0));
    let beta = context.var(Var::Bound(1));
    let gamma = context.var(Var::Free(0));
    let int = context.basic(Basic::Int);
    let pair = context.product(&int, &alpha);
    let arrow = context.arrow(&beta, &gamma);
    let def = context.new_def_id();
    let reference = context.reference(def, vec![pair, arrow]);
    let constraints = vec![Constraint {
        subtype: reference,
        supertype: context.bottom(),
    }];
    let before = node_counts(&context);
    let registry = VariableRegistry::from_constraints(&context, &constraints, &[Var::Bound(1)]);

    assert_eq!(
        registry.variables,
        vec![Var::Bound(0), Var::Free(0), Var::Bound(1)]
    );
    assert_eq!(node_counts(&context), before);
    // The referenced definition is intentionally not registered: collection
    // must only inspect its arguments, not attempt to unfold it.
}

#[test]
fn registry_ignores_protected_variables_absent_from_constraints() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let constraints = vec![Constraint {
        subtype: alpha,
        supertype: context.top(),
    }];
    let registry = VariableRegistry::from_constraints(&context, &constraints, &[Var::Free(9)]);

    assert_eq!(registry.variables, vec![Var::Free(0)]);
    assert_eq!(registry.id(&Var::Free(9)), None);
    assert_eq!(
        registry.role(registry.id(&Var::Free(0)).unwrap()),
        VariableRole::Substitutable
    );
}

#[test]
fn registry_of_an_empty_constraint_set_has_no_variables() {
    let context = Ctx::new_test();
    let constraints: ConstraintSet = Vec::new();
    let registry = VariableRegistry::from_constraints(&context, &constraints, &[Var::Bound(0)]);

    assert!(registry.variables.is_empty());
    assert_eq!(registry.id(&Var::Bound(0)), None);
}

#[test]
fn building_the_same_registry_reproduces_its_order() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(2));
    let beta = context.var(Var::Free(1));
    let constraints = vec![Constraint {
        subtype: alpha,
        supertype: beta,
    }];
    let first = VariableRegistry::from_constraints(&context, &constraints, &[]);
    let second = VariableRegistry::from_constraints(&context, &constraints, &[]);

    assert_eq!(first.variables, vec![Var::Free(2), Var::Free(1)]);
    assert_eq!(first.variables, second.variables);
    assert_eq!(first.id(&Var::Free(2)), second.id(&Var::Free(2)));
    assert_eq!(first.id(&Var::Free(1)), second.id(&Var::Free(1)));
}
