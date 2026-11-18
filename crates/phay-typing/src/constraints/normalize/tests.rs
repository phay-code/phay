use super::*;
use crate::poly::Substitution;
use crate::testing::{Basic, Ctx, Var, arb_expr, assert_semantically_equal};
use proptest::prelude::*;

fn constraint(subtype: Dnfs, supertype: Dnfs) -> Constraint {
    Constraint { subtype, supertype }
}

#[test]
fn normalization_prefixes_preserve_alternatives_bounds_and_scopes() {
    fn collect(
        ctx: &mut Ctx,
        cursor: &mut Normalizer<Var>,
        fuel: &mut usize,
        prefix: &mut Vec<Bound>,
        results: &mut Vec<Vec<Bound>>,
        prefixes: &mut usize,
    ) {
        loop {
            match cursor.poll_progress(ctx, fuel) {
                Poll::Pending => panic!("prefix traversal exceeded its work budget"),
                Poll::Ready(None) => return,
                Poll::Ready(Some(Normalization::Complete(bounds))) => {
                    results.push(prefix.iter().copied().chain(bounds).collect());
                }
                Poll::Ready(Some(Normalization::Progress {
                    bounds,
                    mut continuation,
                })) => {
                    *prefixes += 1;
                    assert!(matches!(
                        continuation.poll_progress(ctx, &mut 0),
                        Poll::Pending
                    ));
                    let length = prefix.len();
                    prefix.extend(bounds);
                    collect(ctx, &mut continuation, fuel, prefix, results, prefixes);
                    prefix.truncate(length);
                }
            }
        }
    }
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Free(1));
    let gamma = ctx.var(Var::Bound(0));
    let int = ctx.basic(Basic::Int);
    let pair = ctx.product(&beta, &gamma);
    let inputs = [
        constraint(int, alpha),
        constraint(pair, ctx.bottom()),
        constraint(alpha, int),
    ];
    let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[]);
    let expected = normalize(&mut ctx, &inputs, &[]);
    let mut cursor = Normalizer::new(&inputs, &registry);
    let mut results = Vec::new();
    let mut prefixes = 0;
    collect(
        &mut ctx,
        &mut cursor,
        &mut 1_024,
        &mut Vec::new(),
        &mut results,
        &mut prefixes,
    );
    assert!(prefixes > 0);
    assert_eq!(results, expected);
    assert!(matches!(
        cursor.poll_progress(&mut ctx, &mut 0),
        Poll::Ready(None)
    ));
}

#[test]
fn fixed_subtypes_run_first_without_changing_query_variable_order() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(0));
    let int = ctx.basic(Basic::Int);
    let inputs = [constraint(beta, alpha), constraint(int, alpha)];
    let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[]);
    let b = registry.id(&Var::Bound(0)).unwrap();
    let a = registry.id(&Var::Free(0)).unwrap();
    assert!(b < a);
    let results = normalize(&mut ctx, &inputs, &[]);
    assert_eq!(results.len(), 1);
    assert_eq!(
        results[0][0],
        Bound::Lower {
            variable: a,
            ty: int
        }
    );
    assert!(
        results[0][1..]
            .iter()
            .all(|bound| { matches!(bound, Bound::Upper { variable, .. } if *variable == b) })
    );
}

#[test]
fn target_factoring_preserves_kind_restrictions_and_stops_at_literals() {
    use crate::types::{FieldType, RecordOpenness};
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(0));
    let top = ctx.top();
    let pairs = [
        (ctx.product(&alpha, &top), ctx.product(&top, &alpha)),
        (ctx.arrow(&alpha, &top), ctx.arrow(&top, &alpha)),
        (
            ctx.record([("x", FieldType::required(alpha))], RecordOpenness::Open),
            ctx.record([("y", FieldType::optional(alpha))], RecordOpenness::Closed),
        ),
    ];
    for (positive, negative) in pairs {
        let constructors = ctx.diff(&positive, &negative);
        let target = ctx.intersect(&constructors, &alpha);
        let target = ctx.diff(&target, &beta);
        let requirements = factor_structured_target(&mut ctx, constraint(top, target)).unwrap();
        assert_eq!(requirements.len(), 4);
        assert_eq!(requirements[0].supertype, positive);
        let mut recombined = top;
        for requirement in requirements {
            assert_eq!(requirement.subtype, top);
            assert!(factor_structured_target(&mut ctx, requirement).is_none());
            recombined = ctx.intersect(&recombined, &requirement.supertype);
        }
        assert!(ctx.is_equivalent(&recombined, &target));
        let union = ctx.union(&positive, &negative);
        assert!(factor_structured_target(&mut ctx, constraint(top, union)).is_none());
    }
    assert!(factor_structured_target(&mut ctx, constraint(top, top)).is_none());
}

#[test]
fn target_factoring_ignores_absent_source_kinds_and_splits_exclusions() {
    use crate::types::{FieldType, RecordOpenness};
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(0));
    let top = ctx.top();
    let kinds = [
        (ctx.product(&top, &top), ctx.product(&alpha, &beta)),
        (ctx.arrow(&ctx.bottom(), &top), ctx.arrow(&alpha, &beta)),
        (
            ctx.record([], RecordOpenness::Open),
            ctx.record([("x", FieldType::required(alpha))], RecordOpenness::Closed),
        ),
    ];
    for (kind, excluded) in kinds {
        let target = ctx.diff(&alpha, &excluded);
        let source = ctx.intersect(&kind, &beta);
        // Without a source restriction, the other target kinds still matter.
        assert!(factor_structured_target(&mut ctx, constraint(top, target)).is_none());
        let int = ctx.basic(Basic::Int);
        let mixed_source = ctx.union(&source, &int);
        assert!(factor_structured_target(&mut ctx, constraint(mixed_source, target)).is_none());

        let requirements = factor_structured_target(&mut ctx, constraint(source, target)).unwrap();
        assert_eq!(requirements.len(), 2);
        let exclusion = ctx.diff(&kind, &excluded);
        assert!(ctx.is_equivalent(&requirements[0].supertype, &exclusion));
        let mut combined = top;
        for requirement in requirements {
            assert_eq!(requirement.subtype, source);
            assert!(factor_structured_target(&mut ctx, requirement).is_none());
            combined = ctx.intersect(&combined, &requirement.supertype);
        }
        // The conjunction need not equal the full target outside the source
        // kind. Only the source's violation set must remain equivalent.
        let original_difference = ctx.diff(&source, &target);
        let factored_difference = ctx.diff(&source, &combined);
        assert!(ctx.is_equivalent(&original_difference, &factored_difference));
    }
}

#[test]
fn variable_only_target_factoring_preserves_polarity_and_kind_restrictions() {
    use crate::types::RecordOpenness;
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(0));
    let top = ctx.top();
    let int = ctx.basic(Basic::Int);
    let kinds = [
        ctx.product(&top, &top),
        ctx.arrow(&ctx.bottom(), &top),
        ctx.record([], RecordOpenness::Open),
    ];
    let not_alpha = ctx.not(&alpha);
    let not_beta = ctx.not(&beta);
    let conjunctions = [
        ctx.intersect(&alpha, &beta),
        ctx.diff(&alpha, &beta),
        ctx.intersect(&not_alpha, &not_beta),
    ];
    for kind in kinds {
        for conjunction in conjunctions {
            let target = ctx.union(&conjunction, &int);
            let requirements =
                factor_structured_target(&mut ctx, constraint(kind, target)).unwrap();
            assert_eq!(requirements.len(), 2);
            let mut combined = top;
            for requirement in requirements {
                assert_eq!(requirement.subtype, kind);
                assert!(factor_structured_target(&mut ctx, requirement).is_none());
                combined = ctx.intersect(&combined, &requirement.supertype);
            }
            let expected = ctx.intersect(&kind, &conjunction);
            assert!(ctx.is_equivalent(&combined, &expected));
            // Unknown source kinds still need the full mixed-kind target.
            assert!(factor_structured_target(&mut ctx, constraint(top, target)).is_none());
        }
        let union = ctx.union(&alpha, &beta);
        assert!(factor_structured_target(&mut ctx, constraint(kind, union)).is_none());
        assert!(factor_structured_target(&mut ctx, constraint(kind, alpha)).is_none());
    }
}

#[test]
fn target_factoring_does_not_enumerate_exponential_paths_or_allocate_bdds() {
    for size in [8, 32, 128] {
        let mut ctx = BddContext::new();
        let constructor = ctx.atom(0);
        let groups: Vec<_> = (0..size)
            .map(|i| {
                let first = ctx.atom(2 * i + 1);
                let second = ctx.atom(2 * i + 2);
                ctx.union(first, second)
            })
            .collect();
        let conjunction = groups
            .into_iter()
            .rev()
            .fold(ctx.top(), |root, group| ctx.intersect(group, root));
        let target = ctx.intersect(constructor, conjunction);
        let before = ctx.node_count();
        assert!(ordered_conjuncts(&mut ctx, target, |atom| *atom == 0).is_none());
        assert_eq!(ctx.node_count(), before);
    }
}

#[test]
fn one_step_pulls_preserve_alternatives_bounds_and_assumption_scopes() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let beta = context.var(Var::Bound(0));
    let int = context.basic(Basic::Int);
    let pair = context.product(&alpha, &beta);
    let inputs = [constraint(pair, context.bottom()), constraint(alpha, int)];
    let registry = VariableRegistry::from_constraints(&context, &inputs, &[]);
    let expected = normalize(&mut context, &inputs, &[]);
    assert_eq!(expected.len(), 2);
    let mut cursor = Normalizer::new(&inputs, &registry);
    let before = node_counts(&context);
    assert_eq!(cursor.poll_next(&mut context, &mut 0), Poll::Pending);
    assert_eq!(node_counts(&context), before);
    let mut actual = Vec::new();
    let mut finished = false;
    for _ in 0..1_000 {
        match cursor.poll_next(&mut context, &mut 1) {
            Poll::Pending => {}
            Poll::Ready(Some(bounds)) => actual.push(bounds),
            Poll::Ready(None) => {
                finished = true;
                break;
            }
        }
    }
    assert!(finished, "one-step pulls must make progress");
    assert_eq!(actual, expected);
    assert_eq!(cursor.poll_next(&mut context, &mut 0), Poll::Ready(None));
}

fn normalize(
    context: &mut Ctx,
    constraints: &[Constraint],
    protected: &[Var],
) -> Vec<NormalizedConstraintSet> {
    let registry = VariableRegistry::from_constraints(context, constraints, protected);
    let mut normalizer = Normalizer::new(constraints, &registry);
    // Bound work between results too: shrinking must not hang while asking
    // for an alternative, before the result-count guard can run.
    normalizer.remaining_steps = Some(100_000);
    let mut results = Vec::new();
    while let Some(bounds) = normalizer.next(context) {
        assert!(results.len() < 4096, "unexpectedly many alternatives");
        results.push(bounds);
    }
    assert_eq!(normalizer.next(context), None);
    results
}

fn empty(context: &mut Ctx, ty: Dnfs, protected: &[Var]) -> Vec<NormalizedConstraintSet> {
    normalize(context, &[constraint(ty, context.bottom())], protected)
}

fn node_counts(context: &Ctx) -> (usize, usize, usize, usize) {
    (
        context.basics.node_count(),
        context.products.node_count(),
        context.arrows.node_count(),
        context.records.node_count(),
    )
}

#[test]
fn adversarial_large_product_unions_require_every_clause_without_expansion() {
    use crate::testing::{empty_product_union, type_node_count};
    for size in [32, 128, 512] {
        for witness in [None, Some(0), Some(size - 1)] {
            let mut context = Ctx::new_test();
            let (union, _) = empty_product_union(&mut context, size, witness);
            let inputs = [constraint(union, context.bottom())];
            let protected = context.all_vars(&union);
            let registry = VariableRegistry::from_constraints(&context, &inputs, &protected);
            let mut cursor = Normalizer::new(&inputs, &registry);
            cursor.remaining_steps = Some(64 * size + 128);
            let before = type_node_count(&context);
            let expected = witness.is_none().then(Vec::new);
            assert_eq!(cursor.next(&mut context), expected);
            assert_eq!(cursor.next(&mut context), None);
            assert!(type_node_count(&context) <= before + 8 * size);
        }
    }
}

#[test]
fn adversarial_large_components_do_not_defeat_product_and_arrow_partition_pruning() {
    use crate::testing::{paired_variable_union, type_node_count};
    for size in [32, 128, 256] {
        let mut context = Ctx::new_test();
        let (component, _) = paired_variable_union(&mut context, size);
        let int = context.basic(Basic::Int);
        let bottom = context.bottom();
        let mut product = context.product(&bottom, &component);
        let mut arrows = context.top();
        for i in 0..32 {
            let tag = context.var(Var::Bound((2 * size + i) as u32));
            let exclusion = context.product(&tag, &int);
            product = context.diff(&product, &exclusion);
            let codomain = context.product(&component, &tag);
            let arrow = context.arrow(&tag, &codomain);
            arrows = context.intersect(&arrows, &arrow);
        }
        let target = context.arrow(&bottom, &component);
        for input in [constraint(product, bottom), constraint(arrows, target)] {
            let protected = context.all_vars(&input.subtype);
            let registry = VariableRegistry::from_constraints(&context, &[input], &protected);
            let mut cursor = Normalizer::new(&[input], &registry);
            cursor.remaining_steps = Some(1_024);
            let before = type_node_count(&context);
            // There are 2^32 potential partitions/subsets, but an exact
            // bottom accumulator discharges them without stronger proofs.
            assert_eq!(cursor.next(&mut context), Some(vec![]));
            assert_eq!(cursor.next(&mut context), None);
            assert!(type_node_count(&context) <= before + 64 * size + 8_192);
        }
    }
}

#[test]
fn adversarial_product_distribution_handles_many_negative_pairs_and_missing_coverage() {
    use crate::testing::type_node_count;
    for size in [16, 64, 128] {
        for covered in [false, true] {
            let mut context = Ctx::new_test();
            let int = context.basic(Basic::Int);
            let tags: Vec<_> = (0..size)
                .map(|i| context.var(Var::Bound(i as u32)))
                .collect();
            let component = tags
                .iter()
                .rev()
                .fold(context.bottom(), |ty, tag| context.union(tag, &ty));
            let current = context.product(&component, &int);
            let arms: Vec<_> = tags.iter().map(|tag| context.product(tag, &int)).collect();
            let count = if covered { size } else { size - 1 };
            let target = arms[..count]
                .iter()
                .rev()
                .fold(context.bottom(), |ty, arm| context.union(arm, &ty));
            let inputs = [constraint(current, target)];
            let protected = context.all_vars(&current);
            let registry = VariableRegistry::from_constraints(&context, &inputs, &protected);
            let mut cursor = Normalizer::new(&inputs, &registry);
            cursor.remaining_steps = Some(128 * size + 256);
            let before = type_node_count(&context);
            assert_eq!(cursor.next(&mut context), covered.then(Vec::new));
            assert_eq!(cursor.next(&mut context), None);
            // Differences legitimately materialize portions of the lazy
            // union. Bound the polynomial baseline, not zero allocation.
            assert!(type_node_count(&context) <= before + 32 * size * size + 1_024);
        }
    }
}

/// Test-only oracle: interpret bounds under one candidate substitution. This
/// does not merge, saturate, or search for a substitution in production code.
fn satisfies(
    context: &mut Ctx,
    registry: &VariableRegistry<Var>,
    bounds: &[Bound],
    substitution: &Substitution<crate::testing::Cfg>,
) -> bool {
    bounds.iter().all(|bound| {
        let (variable, ty, lower) = match *bound {
            Bound::Lower { variable, ty } => (variable, ty, true),
            Bound::Upper { variable, ty } => (variable, ty, false),
        };
        let variable = context.var(registry.variable(variable).clone());
        let variable = context.substitute(substitution, &variable);
        let ty = context.substitute(substitution, &ty);
        if lower {
            context.is_subtype(&ty, &variable)
        } else {
            context.is_subtype(&variable, &ty)
        }
    })
}

#[test]
fn empty_and_unconditional_inputs_yield_one_empty_conjunction() {
    let mut context = Ctx::new_test();
    assert_eq!(normalize(&mut context, &[], &[]), vec![vec![]]);
    let int = context.basic(Basic::Int);
    let bottom = context.bottom();
    let top = context.top();
    assert_eq!(
        normalize(
            &mut context,
            &[constraint(bottom, int), constraint(int, top)],
            &[]
        ),
        vec![vec![]]
    );
    assert!(empty(&mut context, int, &[]).is_empty());
    assert!(empty(&mut context, top, &[]).is_empty());
}

#[test]
fn bound_directions_and_cross_kind_upper_bounds() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let int = context.basic(Basic::Int);
    let constraints = [constraint(int, alpha)];
    let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);
    let id = registry.id(&Var::Free(0)).unwrap();
    let lower = normalize(&mut context, &constraints, &[]);
    assert_eq!(
        lower,
        vec![vec![Bound::Lower {
            variable: id,
            ty: int
        }]]
    );

    let upper = normalize(&mut context, &[constraint(alpha, int)], &[]);
    assert_eq!(upper.len(), 1);
    assert_eq!(upper[0].len(), 4);
    let mut combined = context.top();
    for bound in &upper[0] {
        let Bound::Upper { variable, ty } = *bound else {
            panic!("expected upper bound")
        };
        assert_eq!(variable, id);
        combined = context.intersect(&combined, &ty);
    }
    assert_semantically_equal(&mut context, &combined, &int);
    // A product-field upper bound alone leaves every basic, arrow, and record value
    // available. No field-local bound can independently prohibit other kinds.
    let Bound::Upper { ty, .. } = upper[0][1] else {
        unreachable!()
    };
    assert_eq!(ty.basics, context.basics.top());
    assert_eq!(ty.arrows, context.arrows.top());
    assert_eq!(ty.records, context.records.top());
}

#[test]
fn record_shell_bounds_keep_full_complements_and_polarity() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let universe = Dnfs {
        records: ctx.records.top(),
        ..ctx.bottom()
    };
    let positive = ctx.intersect(&alpha, &universe);
    let upper = empty(&mut ctx, positive, &[]);
    let complement = ctx.not(&universe);
    assert!(
        matches!(upper.as_slice(), [bounds] if matches!(bounds.as_slice(), [Bound::Upper { ty, .. }] if *ty == complement))
    );
    let negative = ctx.diff(&universe, &alpha);
    let lower = empty(&mut ctx, negative, &[]);
    assert!(
        matches!(lower.as_slice(), [bounds] if matches!(bounds.as_slice(), [Bound::Lower { ty, .. }] if *ty == universe))
    );
    assert!(empty(&mut ctx, positive, &[Var::Free(0)]).is_empty());
    assert!(empty(&mut ctx, universe, &[]).is_empty());
}

#[test]
fn protected_record_normalization_agrees_with_independent_fixtures() {
    for case in crate::testing::records::subtyping_cases() {
        let mut ctx = Ctx::new_test();
        let left = case.subtype.eval(&mut ctx);
        let right = case.supertype.eval(&mut ctx);
        let results = normalize(
            &mut ctx,
            &[constraint(left, right)],
            &[Var::Free(0), Var::Free(1)],
        );
        assert_eq!(!results.is_empty(), case.expected, "{}", case.name);
        assert!(results.iter().all(Vec::is_empty));
    }
}

#[test]
fn record_fields_offer_lazy_bound_alternatives_and_one_step_pulls() {
    use crate::types::{FieldType, RecordOpenness};
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(0));
    let record = ctx.record(
        [
            ("x", FieldType::required(alpha)),
            ("y", FieldType::required(beta)),
        ],
        RecordOpenness::Open,
    );
    let inputs = [constraint(record, ctx.bottom())];
    let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[]);
    let expected = normalize(&mut ctx, &inputs, &[]);
    assert_eq!(expected.len(), 2);
    for (bounds, variable) in expected.iter().zip([Var::Free(0), Var::Bound(0)]) {
        assert_eq!(bounds.len(), 4);
        let id = registry.id(&variable).unwrap();
        assert!(
            bounds
                .iter()
                .all(|bound| matches!(bound, Bound::Upper { variable, .. } if *variable == id))
        );
    }
    let mut cursor = Normalizer::new(&inputs, &registry);
    let mut actual = Vec::new();
    let mut finished = false;
    for _ in 0..256 {
        match cursor.poll_next(&mut ctx, &mut 1) {
            Poll::Pending => {}
            Poll::Ready(Some(bounds)) => actual.push(bounds),
            Poll::Ready(None) => {
                finished = true;
                break;
            }
        }
    }
    assert!(finished);
    assert_eq!(actual, expected);
    let unknown = ctx.new_def_id();
    let unknown = ctx.reference(unknown, vec![]);
    let record = ctx.record(
        [
            ("x", FieldType::required(alpha)),
            ("y", FieldType::required(unknown)),
        ],
        RecordOpenness::Closed,
    );
    let inputs = [constraint(record, ctx.bottom())];
    let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[]);
    let before = node_counts(&ctx);
    let mut cursor = Normalizer::new(&inputs, &registry);
    assert_eq!(node_counts(&ctx), before);
    assert_eq!(cursor.next(&mut ctx).unwrap().len(), 4);
    // Only the next alternative enters the unresolved second field.
    assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| cursor.next(&mut ctx))).is_err()
    );
}

#[test]
fn record_isolation_embeds_constructor_bounds_before_complementing() {
    use crate::types::{FieldType, RecordOpenness};
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(0));
    let record = ctx.record([("x", FieldType::required(beta))], RecordOpenness::Closed);
    let positive = ctx.intersect(&alpha, &record);
    let bounds = empty(&mut ctx, positive, &[]);
    assert_eq!(bounds.len(), 1);
    let Bound::Upper { ty, .. } = bounds[0][0] else {
        panic!("expected upper bound")
    };
    let complement = ctx.not(&record);
    assert!(ctx.is_equivalent(&ty, &complement));
    assert_eq!(ty.products, ctx.products.top());
    assert_eq!(ty.basics, ctx.basics.top());
    assert_eq!(ty.arrows, ctx.arrows.top());
    let negative = ctx.diff(&record, &alpha);
    let bounds = empty(&mut ctx, negative, &[]);
    let Bound::Lower { ty, .. } = bounds[0][0] else {
        panic!("expected lower bound")
    };
    assert!(ctx.is_equivalent(&ty, &record));
    let protected = empty(&mut ctx, positive, &[Var::Free(0), Var::Bound(0)]);
    assert!(protected.is_empty()); // Nested beta was not replaced by bottom.
}

#[test]
fn record_partitions_defer_exponential_assignments_and_prune_bottom() {
    use crate::types::{FieldType, RecordOpenness};
    for size in [8, 16, 32] {
        let mut ctx = Ctx::new_test();
        let tags: Vec<_> = (0..size).map(|i| Var::Bound(i as u32)).collect();
        let excluded: Vec<_> = tags
            .iter()
            .map(|var| {
                let tag = ctx.var(var.clone());
                ctx.record(
                    [
                        ("x", FieldType::optional(tag)),
                        ("y", FieldType::optional(tag)),
                    ],
                    RecordOpenness::Open,
                )
            })
            .collect();
        let union = excluded
            .iter()
            .rev()
            .fold(ctx.bottom(), |acc, record| ctx.union(record, &acc));
        let all = ctx.record([], RecordOpenness::Open);
        let subject = ctx.diff(&all, &union);
        let inputs = [constraint(subject, ctx.bottom())];
        let registry = VariableRegistry::from_constraints(&ctx, &inputs, &tags);
        let mut cursor = Normalizer::new(&inputs, &registry);
        let before = crate::testing::type_node_count(&ctx);
        assert_eq!(
            cursor.poll_next(&mut ctx, &mut (16 * size + 64)),
            Poll::Ready(None)
        );
        assert!(crate::testing::type_node_count(&ctx) - before <= 8 * size * size + 64);
        let impossible = ctx.record(
            [("dead", FieldType::required(ctx.bottom()))],
            RecordOpenness::Open,
        );
        let subject = ctx.intersect(&subject, &impossible);
        let inputs = [constraint(subject, ctx.bottom())];
        let registry = VariableRegistry::from_constraints(&ctx, &inputs, &tags);
        let mut cursor = Normalizer::new(&inputs, &registry);
        assert_eq!(
            cursor.poll_next(&mut ctx, &mut 32),
            Poll::Ready(Some(vec![]))
        );
    }
}

#[test]
fn open_record_closed_exclusions_have_bounded_normalization() {
    use crate::types::{FieldType, RecordOpenness};
    // Reduced from record-bounds property seed 3333768596912134735. One
    // fresh extra field can violate all closed exclusions simultaneously.
    // Only alpha = bottom empties the open positive constructor; named-field
    // partitions merely repeat this proof or impose stronger redundant bounds.
    for size in [1, 4, 16, 64] {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let positive = ctx.record([("x", FieldType::required(alpha))], RecordOpenness::Open);
        let tags: Vec<_> = (0..size).map(|i| Var::Bound(i as u32)).collect();
        let mut excluded = ctx.bottom();
        for tag in &tags {
            let value = ctx.var(tag.clone());
            let record = ctx.record([("x", FieldType::required(value))], RecordOpenness::Closed);
            excluded = ctx.union(&excluded, &record);
        }
        let subject = ctx.diff(&positive, &excluded);
        let inputs = [constraint(subject, ctx.bottom())];
        let registry = VariableRegistry::from_constraints(&ctx, &inputs, &tags);
        let mut cursor = Normalizer::new(&inputs, &registry);
        cursor.remaining_steps = Some(16 * size + 128);
        let before = crate::testing::type_node_count(&ctx);
        let result = cursor.next(&mut ctx).expect("alpha = bottom is a solution");
        assert_eq!(cursor.next(&mut ctx), None);
        assert!(crate::testing::type_node_count(&ctx) - before <= 32 * size + 128);
        assert_eq!(result.len(), 4);
        let variable = registry.id(&Var::Free(0)).unwrap();
        assert!(result.iter().all(|bound| {
            matches!(bound, Bound::Upper { variable: found, .. } if *found == variable)
        }));
        let mut empty = Substitution::new();
        empty.bind(Var::Free(0), ctx.bottom());
        assert!(satisfies(&mut ctx, &registry, &result, &empty));
        let mut inhabited = Substitution::new();
        inhabited.bind(Var::Free(0), ctx.top());
        assert!(!satisfies(&mut ctx, &registry, &result, &inhabited));
    }
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 128, failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn protected_flat_record_normalization_agrees_with_exhaustive_membership(
        left in crate::testing::records::arb_flat_type(),
        right in crate::testing::records::arb_flat_type(),
    ) {
        let expected = left.is_subtype_on(&right, crate::testing::records::flat_values());
        let mut ctx = Ctx::new_test();
        let left = left.eval(&mut ctx);
        let right = right.eval(&mut ctx);
        let results = normalize(&mut ctx, &[constraint(left, right)], &[Var::Free(0), Var::Free(1)]);
        prop_assert_eq!(!results.is_empty(), expected);
        prop_assert!(results.iter().all(Vec::is_empty));
    }

    #[test]
    fn record_bounds_preserve_shared_substitutions_and_protection(
        left in crate::testing::records::arb_flat_type(),
        right in crate::testing::records::arb_flat_type(),
        replacements in prop::array::uniform2(crate::testing::records::arb_flat_type()),
        protected_mask in 0u8..4,
    ) {
        let mut ctx = Ctx::new_test();
        let left = left.eval(&mut ctx);
        let right = right.eval(&mut ctx);
        let protected: Vec<_> = (0..2).filter(|i| protected_mask & (1 << i) != 0).map(Var::Free).collect();
        let constraints = [constraint(left, right)];
        let registry = VariableRegistry::from_constraints(&ctx, &constraints, &protected);
        let mut substitution = Substitution::new();
        for (i, replacement) in replacements.iter().enumerate() {
            let variable = Var::Free(i as u32);
            if !protected.contains(&variable) {
                let replacement = replacement.eval(&mut ctx);
                substitution.bind(variable, replacement);
            }
        }
        let l = ctx.substitute(&substitution, &left);
        let r = ctx.substitute(&substitution, &right);
        let expected = ctx.is_subtype(&l, &r);
        let results = normalize(&mut ctx, &constraints, &protected);
        prop_assert_eq!(results.iter().any(|bounds| satisfies(&mut ctx, &registry, bounds, &substitution)), expected);
    }
}

#[test]
fn registry_order_not_bdd_order_selects_the_variable() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0)); // Earlier BDD atom.
    let beta = context.var(Var::Bound(0)); // Non-free still substitutable.
    let constraints = [constraint(beta, alpha)]; // Earlier registry ID.
    let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);
    let selected = registry.id(&Var::Bound(0)).unwrap();
    let results = normalize(&mut context, &constraints, &[]);
    assert_eq!(results.len(), 1);
    assert_eq!(results[0].len(), 4);
    for bound in &results[0] {
        let Bound::Upper { variable, ty } = *bound else {
            panic!("expected upper bound")
        };
        assert_eq!(variable, selected);
        assert_eq!(context.all_vars(&ty), vec![Var::Free(0)]);
    }
}

#[test]
fn protected_variables_are_never_isolated() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let beta = context.var(Var::Bound(0));
    let constraints = [constraint(alpha, beta)];
    let registry = VariableRegistry::from_constraints(&context, &constraints, &[Var::Free(0)]);
    let selected = registry.id(&Var::Bound(0)).unwrap();
    let results = normalize(&mut context, &constraints, &[Var::Free(0)]);
    assert_eq!(results.len(), 1);
    assert_eq!(results[0].len(), 4);
    assert!(
        results[0]
            .iter()
            .all(|b| matches!(b, Bound::Lower { variable, .. } if *variable == selected))
    );
    assert!(normalize(&mut context, &constraints, &[Var::Free(0), Var::Bound(0)]).is_empty());
    assert!(empty(&mut context, alpha, &[Var::Free(0)]).is_empty());
    let int = context.basic(Basic::Int);
    let bool_ = context.basic(Basic::Bool);
    let disjoint = context.intersect(&int, &bool_);
    let ty = context.intersect(&alpha, &disjoint);
    assert_eq!(empty(&mut context, ty, &[Var::Free(0)]), vec![vec![]]);
    let without_alpha = context.not(&alpha);
    let ty = context.intersect(&int, &without_alpha);
    assert!(empty(&mut context, ty, &[Var::Free(0)]).is_empty());
}

#[test]
fn conjunctive_inputs_keep_conflicting_bounds_for_saturation() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let int = context.basic(Basic::Int);
    let bool_ = context.basic(Basic::Bool);
    let constraints = [constraint(int, alpha), constraint(alpha, bool_)];
    let results = normalize(&mut context, &constraints, &[]);
    assert_eq!(results.len(), 1);
    assert_eq!(results[0].len(), 5); // One lower and four field-local uppers.
    let failing = constraint(bool_, int);
    assert!(normalize(&mut context, &[constraints[0], failing], &[]).is_empty());
}

#[test]
fn a_product_offers_independent_component_alternatives() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let beta = context.var(Var::Free(1));
    let pair = context.product(&alpha, &beta);
    let constraints = [constraint(pair, context.bottom())];
    let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);
    let results = normalize(&mut context, &constraints, &[]);
    assert_eq!(results.len(), 2);
    for (result, variable) in results.iter().zip([Var::Free(0), Var::Free(1)]) {
        let id = registry.id(&variable).unwrap();
        assert_eq!(result.len(), 4);
        assert!(
            result
                .iter()
                .all(|b| matches!(b, Bound::Upper { variable, .. } if *variable == id))
        );
    }
}

#[test]
fn empty_product_components_yield_only_the_unrestricted_alternative() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let bottom = context.bottom();
    for (first, second) in [(bottom, alpha), (alpha, bottom)] {
        let pair = context.product(&first, &second);
        assert_eq!(empty(&mut context, pair, &[]), vec![vec![]]);
    }
}

#[test]
fn empty_product_subtrees_skip_remaining_partitions_without_changing_scope() {
    let mut context = Ctx::new_test();
    let def = context.new_def_id();
    let unresolved = context.reference(def, vec![]);
    let int = context.basic(Basic::Int);
    let alpha = context.var(Var::Free(0));
    let inputs = [constraint(alpha, int)];
    let registry = VariableRegistry::from_constraints(&context, &inputs, &[]);
    let existing = Bound::Upper {
        variable: registry.id(&Var::Free(0)).unwrap(),
        ty: int,
    };
    let bottom = context.bottom();
    for (first, second) in [(bottom, unresolved), (unresolved, bottom)] {
        let mut normalizer = Normalizer::new(&inputs, &registry);
        let mut branch = normalizer.alternatives.pop().unwrap();
        branch.bounds.push(existing);
        let ancestor = Assumption {
            kind: Kind::Product,
            root: context.products.top(),
        };
        branch.assumptions.push(ancestor);
        let pending = branch.pending.len();
        let before = node_counts(&context);
        assert!(normalizer.step(
            &mut context,
            &mut branch,
            Task::Product {
                first,
                second,
                negative: vec![(unresolved, unresolved); 16].into(),
                index: 0,
            }
        ));
        assert_eq!(branch.pending.len(), pending);
        assert_eq!(branch.bounds, vec![existing]);
        assert_eq!(branch.assumptions, vec![ancestor]);
        assert!(normalizer.alternatives.is_empty());
        assert_eq!(node_counts(&context), before);
    }
}

#[test]
fn product_tautologies_preserve_other_constraints_and_their_bounds() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let beta = context.var(Var::Bound(0));
    let int = context.basic(Basic::Int);
    let bool_ = context.basic(Basic::Bool);
    let upper = constraint(alpha, int);
    let lower = constraint(int, alpha);
    let expected = normalize(&mut context, &[upper, lower], &[]);
    let bottom = context.bottom();
    for (first, second) in [(bottom, beta), (beta, bottom)] {
        let pair = context.product(&first, &second);
        let tautology = constraint(pair, bottom);
        assert_eq!(
            normalize(&mut context, &[upper, tautology, lower], &[]),
            expected
        );
        // Solving the empty product must not bypass a conflicting sibling.
        assert!(!crate::constraints::is_solvable(
            &mut context,
            &[upper, tautology, constraint(bool_, alpha)],
            &[],
        ));
    }
}

#[test]
fn products_require_every_negative_partition_including_mixed_ones() {
    let mut context = Ctx::new_test();
    let int = context.basic(Basic::Int);
    let bool_ = context.basic(Basic::Bool);
    let both = context.union(&int, &bool_);
    let square = context.product(&both, &both);
    let diagonal1 = context.product(&int, &int);
    let diagonal2 = context.product(&bool_, &bool_);
    let diagonal = context.union(&diagonal1, &diagonal2);
    // Pure partitions pass but the two off-diagonal rectangles survive.
    assert!(normalize(&mut context, &[constraint(square, diagonal)], &[]).is_empty());
    let column1 = context.product(&int, &both);
    let column2 = context.product(&bool_, &both);
    let columns = context.union(&column1, &column2);
    assert!(!normalize(&mut context, &[constraint(square, columns)], &[]).is_empty());
}

#[test]
fn arrow_negative_choices_are_disjunctive_and_domains_must_be_covered() {
    let mut context = Ctx::new_test();
    let int = context.basic(Basic::Int);
    let bool_ = context.basic(Basic::Bool);
    let top = context.top();
    let positive = context.arrow(&int, &bool_);
    assert!(empty(&mut context, positive, &[]).is_empty()); // No negative arrow.
    let wrong_domain = context.arrow(&top, &top);
    let right = context.arrow(&int, &top);
    // A codomain-only shortcut would wrongly accept the first negative arrow.
    assert!(normalize(&mut context, &[constraint(positive, wrong_domain)], &[]).is_empty());
    let choice = context.union(&wrong_domain, &right);
    assert!(!normalize(&mut context, &[constraint(positive, choice)], &[]).is_empty());
    // The empty positive subset still requires domain coverage, even with a
    // universal target codomain. But an empty target domain is always covered.
    let arrow_universe = Kind::Arrow.embed(&context, context.arrows.top());
    assert!(
        normalize(
            &mut context,
            &[constraint(arrow_universe, wrong_domain)],
            &[]
        )
        .is_empty()
    );
    let vacuous = context.arrow(&context.bottom(), &int);
    assert!(!normalize(&mut context, &[constraint(arrow_universe, vacuous)], &[]).is_empty());
}

#[test]
fn arrow_strict_subsets_can_use_codomain_alternatives() {
    let mut context = Ctx::new_test();
    let int = context.basic(Basic::Int);
    let bool_ = context.basic(Basic::Bool);
    let top = context.top();
    let alpha = context.var(Var::Free(0));
    let source = context.arrow(&top, &alpha);
    let target = context.arrow(&int, &bool_);
    let results = normalize(&mut context, &[constraint(source, target)], &[]);
    assert_eq!(results.len(), 1);
    assert_eq!(results[0].len(), 4);
    let mut upper = top;
    for bound in &results[0] {
        let Bound::Upper { ty, .. } = bound else {
            panic!("expected upper bound")
        };
        upper = context.intersect(&upper, ty);
    }
    assert_semantically_equal(&mut context, &upper, &bool_);
}

#[test]
fn empty_arrow_domains_yield_only_the_unrestricted_alternative() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let int = context.basic(Basic::Int);
    let source = context.arrow(&context.top(), &int);
    let target = context.arrow(&context.bottom(), &alpha);
    // The target is the arrow universe for every alpha. Further codomain
    // alternatives would add needless bounds to an unconditional success.
    assert_eq!(
        normalize(&mut context, &[constraint(source, target)], &[]),
        vec![vec![]]
    );
}

#[test]
fn empty_codomain_accumulators_do_not_bypass_full_subset_domain_bounds() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let int = context.basic(Basic::Int);
    let top = context.top();
    let source = context.arrow(&alpha, &int);
    let target = context.arrow(&top, &top);
    // Negating the target codomain gives bottom. Strict subsets are then
    // trivial, but the full subset still requires top <= alpha.
    let inputs = [constraint(source, target)];
    let registry = VariableRegistry::from_constraints(&context, &inputs, &[]);
    let results = normalize(&mut context, &inputs, &[]);
    assert_eq!(results.len(), 1);
    let mut lower = context.bottom();
    for bound in &results[0] {
        let Bound::Lower { variable, ty } = *bound else {
            panic!("expected a domain lower bound");
        };
        assert_eq!(registry.variable(variable), &Var::Free(0));
        lower = context.union(&lower, &ty);
    }
    assert_eq!(lower, top);
}

#[test]
fn arrows_require_all_positive_subsets_not_just_domain_and_codomain_intersections() {
    let mut context = Ctx::new_test();
    let int = context.basic(Basic::Int);
    let bool_ = context.basic(Basic::Bool);
    let both = context.union(&int, &bool_);
    let first = context.arrow(&int, &bool_);
    let second = context.arrow(&bool_, &int);
    let source = context.intersect(&first, &second);
    let covered = context.arrow(&both, &both);
    let uncovered = context.arrow(&both, &bool_);
    assert!(!normalize(&mut context, &[constraint(source, covered)], &[]).is_empty());
    // Domains are covered and the intersection of all positive codomains is
    // empty, but the Bool inputs can still return Int. A strict subset catches it.
    assert!(normalize(&mut context, &[constraint(source, uncovered)], &[]).is_empty());
}

#[test]
fn cursor_construction_does_not_process_bdds_and_preserves_lazy_branches() {
    let mut context = Ctx::new_test();
    let alpha = context.var(Var::Free(0));
    let beta = context.var(Var::Free(1));
    let ty = context.union(&alpha, &beta);
    let constraints = [constraint(ty, context.bottom())];
    let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);
    let before = node_counts(&context);
    let mut normalizer = Normalizer::new(&constraints, &registry);
    assert_eq!(node_counts(&context), before);
    assert_eq!(normalizer.alternatives.len(), 1);
    assert!(normalizer.next(&mut context).is_some());
    assert_eq!(context.basics.lazy(ty.basics), beta.basics);
    assert_eq!(context.products.lazy(ty.products), beta.products);
    assert_eq!(context.arrows.lazy(ty.arrows), beta.arrows);
}

#[test]
fn deferred_components_are_not_unfolded_until_pulled() {
    let mut context = Ctx::new_test();
    let def = context.new_def_id();
    let unresolved = context.reference(def.clone(), vec![]);
    let alpha = context.var(Var::Free(0));
    let pair = context.product(&alpha, &unresolved);
    let constraints = [constraint(pair, context.bottom())];
    let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);
    let mut normalizer = Normalizer::new(&constraints, &registry);
    let bounds = normalizer.next(&mut context).unwrap();
    let variable = registry.id(&Var::Free(0)).unwrap();
    assert_eq!(bounds.len(), 4);
    assert!(
        bounds
            .iter()
            .all(|bound| matches!(bound, Bound::Upper { variable: id, .. } if *id == variable))
    );
    assert_eq!(normalizer.alternatives.len(), 1);
    // The first pull bounded alpha without reaching the undefined reference.
    // Define it before that suspended component is actually reached.
    let int = context.basic(Basic::Int);
    context.define(def, vec![], int);
    assert_eq!(normalizer.next(&mut context), None);
}

#[test]
fn empty_product_components_never_unfold_the_unused_component() {
    let mut context = Ctx::new_test();
    let def = context.new_def_id();
    let unresolved = context.reference(def, vec![]);
    let bottom = context.bottom();
    for (first, second) in [(bottom, unresolved), (unresolved, bottom)] {
        let pair = context.product(&first, &second);
        // Even exhausting the alternatives must not reach this undefined
        // reference: no other proof of an unconditional truth is needed.
        assert_eq!(empty(&mut context, pair, &[]), vec![vec![]]);
    }
}

#[test]
fn exact_guarded_product_cycles_and_alias_chains_terminate() {
    let mut context = Ctx::new_test();
    let def = context.new_def_id();
    let alias = context.new_def_id();
    let int = context.basic(Basic::Int);
    let x = context.reference(def.clone(), vec![]);
    let a = context.reference(alias.clone(), vec![]);
    let body = context.product(&a, &int);
    context.define(def, vec![], body);
    context.define(alias, vec![], x);
    assert_eq!(empty(&mut context, a, &[]), vec![vec![]]);
}

#[test]
fn record_cycles_aliases_and_finite_bases_use_independent_guarded_assumptions() {
    use crate::types::RecordOpenness;
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let alias = ctx.new_def_id();
    let recursive = ctx.reference(def.clone(), vec![]);
    let aliased = ctx.reference(alias.clone(), vec![]);
    let body = ctx.record(
        [("next", FieldType::required(aliased))],
        RecordOpenness::Closed,
    );
    ctx.define(def.clone(), vec![], body);
    ctx.define(alias, vec![], recursive);
    let inputs = [constraint(aliased, ctx.bottom())];
    let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[]);
    let mut cursor = Normalizer::new(&inputs, &registry);
    cursor.remaining_steps = Some(256);
    assert_eq!(cursor.next(&mut ctx), Some(vec![]));
    assert_eq!(cursor.next(&mut ctx), None);
    let empty = ctx.record([], RecordOpenness::Closed);
    let with_base = ctx.union(&body, &empty);
    ctx.define(def, vec![], with_base);
    let mut cursor = Normalizer::new(&inputs, &registry);
    cursor.remaining_steps = Some(256);
    assert_eq!(cursor.next(&mut ctx), None);
}

#[test]
fn record_assumptions_resume_and_do_not_leak_across_paths_or_field_alternatives() {
    use crate::types::RecordOpenness;
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let recursive = ctx.reference(def.clone(), vec![]);
    let body = ctx.record(
        [("next", FieldType::required(recursive))],
        RecordOpenness::Closed,
    );
    ctx.define(def, vec![], body);
    let alpha = ctx.var(Var::Free(0));
    let outer = ctx.record(
        [
            ("loop", FieldType::required(recursive)),
            ("value", FieldType::required(alpha)),
        ],
        RecordOpenness::Open,
    );
    let inputs = [constraint(outer, ctx.bottom())];
    let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[]);
    let expected = normalize(&mut ctx, &inputs, &[]);
    assert_eq!(expected.len(), 2);
    assert!(expected[0].is_empty());
    assert_eq!(expected[1].len(), 4);
    let mut cursor = Normalizer::new(&inputs, &registry);
    let mut actual = Vec::new();
    let mut suspended_in_record = false;
    let mut exhausted = false;
    for _ in 0..512 {
        match cursor.poll_next(&mut ctx, &mut 1) {
            Poll::Pending => {
                suspended_in_record |= cursor.alternatives.iter().any(|branch| {
                    branch
                        .assumptions
                        .iter()
                        .any(|assumption| assumption.kind == Kind::Record)
                })
            }
            Poll::Ready(Some(bounds)) => actual.push(bounds),
            Poll::Ready(None) => {
                exhausted = true;
                break;
            }
        }
    }
    assert!(suspended_in_record);
    assert!(exhausted);
    assert_eq!(actual, expected);
    let int = ctx.basic(Basic::Int);
    let inhabited = ctx.record([("next", FieldType::required(int))], RecordOpenness::Closed);
    let union = ctx.union(&body, &inhabited);
    let inputs = [constraint(union, ctx.bottom())];
    let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[]);
    let mut cursor = Normalizer::new(&inputs, &registry);
    cursor.remaining_steps = Some(256);
    assert_eq!(cursor.next(&mut ctx), None);
}

#[test]
fn recursive_record_arguments_and_nested_protection_remain_shared() {
    use crate::types::RecordOpenness;
    let mut ctx = Ctx::new_test();
    let first = ctx.new_def_id();
    let second = ctx.new_def_id();
    let p = ctx.var(Var::Bound(0));
    let r = ctx.reference(first.clone(), vec![p]);
    let s = ctx.reference(second.clone(), vec![p]);
    let empty = ctx.record([], RecordOpenness::Closed);
    let narrow = ctx.record(
        [
            ("head", FieldType::required(p)),
            ("tail", FieldType::required(r)),
        ],
        RecordOpenness::Closed,
    );
    let wide = ctx.record(
        [
            ("head", FieldType::required(ctx.top())),
            ("tail", FieldType::required(s)),
        ],
        RecordOpenness::Closed,
    );
    let narrow = ctx.union(&empty, &narrow);
    let wide = ctx.union(&empty, &wide);
    ctx.define(first.clone(), vec![Var::Bound(0)], narrow);
    ctx.define(second.clone(), vec![Var::Bound(0)], wide);
    let free = ctx.var(Var::Free(0));
    let r = ctx.reference(first, vec![free]);
    let s = ctx.reference(second, vec![free]);
    for (left, right, expected) in [(r, s, true), (s, r, false)] {
        let inputs = [constraint(left, right)];
        let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[Var::Free(0)]);
        let mut cursor = Normalizer::new(&inputs, &registry);
        cursor.remaining_steps = Some(4096);
        assert_eq!(cursor.next(&mut ctx).is_some(), expected);
        while let Some(bounds) = cursor.next(&mut ctx) {
            assert!(bounds.is_empty());
        }
    }
    // An outer protected variable can be dropped for emptiness, but the
    // same nested occurrence remains an ordinary universally shared type.
    let signed = ctx.intersect(&free, &r);
    let inputs = [constraint(signed, ctx.bottom())];
    let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[Var::Free(0)]);
    let mut cursor = Normalizer::new(&inputs, &registry);
    cursor.remaining_steps = Some(4096);
    assert_eq!(cursor.next(&mut ctx), None); // The empty-list base survives.
}

#[test]
fn recursive_base_cases_cannot_be_discharged_by_the_cycle() {
    let mut context = Ctx::new_test();
    let def = context.new_def_id();
    let int = context.basic(Basic::Int);
    let x = context.reference(def.clone(), vec![]);
    let recursive = context.product(&x, &int);
    let body = context.union(&recursive, &int);
    context.define(def, vec![], body);
    assert!(empty(&mut context, x, &[]).is_empty());
}

#[test]
fn explicit_parameters_and_protected_compound_repro() {
    let mut context = Ctx::new_test();
    let def = context.new_def_id();
    let param = Var::Bound(0);
    let parameter = context.var(param.clone());
    let recursive = context.reference(def.clone(), vec![parameter]);
    let body = context.product(&parameter, &recursive);
    context.define(def.clone(), vec![param], body);
    let alpha = context.var(Var::Free(0));
    let x = context.reference(def.clone(), vec![alpha]);
    let ty = context.intersect(&alpha, &x);
    assert_eq!(empty(&mut context, ty, &[Var::Free(0)]), vec![vec![]]);
    let int = context.basic(Basic::Int);
    let closed = context.reference(def, vec![int]);
    assert_eq!(empty(&mut context, closed, &[]), vec![vec![]]);
}

#[test]
fn recursive_assumptions_do_not_leak_to_siblings_or_alternatives() {
    let mut context = Ctx::new_test();
    let def = context.new_def_id();
    let param = Var::Bound(0);
    let parameter = context.var(param.clone());
    let recursive = context.reference(def.clone(), vec![parameter]);
    let int = context.basic(Basic::Int);
    let pair = context.product(&recursive, &int);
    let body = context.union(&pair, &parameter);
    context.define(def.clone(), vec![param], body);
    let alpha = context.var(Var::Free(0));
    let x = context.reference(def, vec![alpha]);
    let one = empty(&mut context, x, &[]);
    assert_eq!(one.len(), 1);
    assert!(!one[0].is_empty());
    let c = constraint(x, context.bottom());
    let twice = normalize(&mut context, &[c, c], &[]);
    assert_eq!(twice.len(), 1);
    let mut expected = one[0].clone();
    expected.extend_from_slice(&one[0]);
    assert_eq!(twice[0], expected);
    let both = context.product(&x, &x);
    let choices = empty(&mut context, both, &[]);
    assert_eq!(choices, vec![one[0].clone(), one[0].clone()]);
}

#[test]
fn recursive_arrow_components_use_guarded_assumptions() {
    let mut context = Ctx::new_test();
    // R = Int -> R. Comparing separately named copies
    // forces guarded recursion through arrow codomains rather than handle equality.
    let r = context.new_def_id();
    let s = context.new_def_id();
    let rr = context.reference(r.clone(), vec![]);
    let sr = context.reference(s.clone(), vec![]);
    let int = context.basic(Basic::Int);
    let rb = context.arrow(&int, &rr);
    let sb = context.arrow(&int, &sr);
    context.define(r, vec![], rb);
    context.define(s, vec![], sb);
    assert!(!normalize(&mut context, &[constraint(rr, sr)], &[]).is_empty());
}

#[test]
fn mutual_arrow_containment_does_not_enumerate_redundant_tautology_proofs() {
    let mut context = Ctx::new_test();
    let ld = context.new_def_id();
    let md = context.new_def_id();
    let rd = context.new_def_id();
    let sd = context.new_def_id();
    let l = context.reference(ld.clone(), vec![]);
    let m = context.reference(md.clone(), vec![]);
    let r = context.reference(rd.clone(), vec![]);
    let s = context.reference(sd.clone(), vec![]);
    let int = context.basic(Basic::Int);
    // L = Int -> M; M = (Int -> L) | (Int -> Int).
    // R = Int -> S; S = Int -> R.
    let lb = context.arrow(&int, &m);
    let recursive = context.arrow(&int, &l);
    let base = context.arrow(&int, &int);
    let mb = context.union(&recursive, &base);
    let rb = context.arrow(&int, &s);
    let sb = context.arrow(&int, &r);
    context.define(ld, vec![], lb);
    context.define(md, vec![], mb);
    context.define(rd, vec![], rb);
    context.define(sd, vec![], sb);
    let current = context.diff(&recursive, &sb);
    let ancestor = context.diff(&lb, &rb);
    // The first query is the original subtype check. The second is the
    // different containment query generated while matching its ancestors:
    // ((Int -> L) \ (Int -> R)) <= ((Int -> M) \ (Int -> S)).
    // Without pruning, the original takes 51 steps, but the containment
    // query exceeds two million while revisiting already guarded cycles.
    for inputs in [[constraint(l, r)], [constraint(current, ancestor)]] {
        let registry = VariableRegistry::from_constraints(&context, &inputs, &[]);
        let mut normalizer = Normalizer::new(&inputs, &registry);
        normalizer.remaining_steps = Some(512);
        assert_eq!(normalizer.next(&mut context), None);
        assert_eq!(normalizer.next(&mut context), None);
    }
}

#[test]
fn product_ancestor_containment_from_slow_seed_has_bounded_normalization() {
    let mut context = Ctx::new_test();
    // Case 883 from seed 12360164371361046317 of the componentwise product
    // intersection property. Preserve construction order and the opaque
    // negated empty product that caused the redundant proof search.
    let alpha = context.var(Var::Free(0));
    let bool_ = context.basic(Basic::Bool);
    let alpha_or_bool = context.union(&alpha, &bool_);
    let delta = context.var(Var::Free(3));
    let not_delta = context.not(&delta);
    let a = context.union(&alpha_or_bool, &not_delta);
    let int = context.basic(Basic::Int);
    let beta = context.var(Var::Free(1));
    let beta_or_delta = context.union(&beta, &delta);
    let b = context.product(&int, &beta_or_delta);
    let str_ = context.basic(Basic::Str);
    let domain = context.arrow(&bool_, &str_);
    let f = context.arrow(&domain, &context.bottom());
    let empty_pair = context.product(&delta, &context.bottom());
    let u = context.not(&empty_pair);
    let first = context.product(&a, &b);
    let second = context.product(&f, &u);
    let both_a = context.intersect(&a, &f);
    let both_b = context.intersect(&b, &u);
    let right = context.product(&both_a, &both_b);
    let positive = context.intersect(&first, &right);
    let ancestor = context.diff(&positive, &second);

    // Reproduce the matcher's variable roles: current B & U is protected,
    // and every variable of the product ancestor is renamed apart.
    let protected = context.all_vars(&both_b);
    let mut renaming = Substitution::new();
    for variable in context.all_vars(&ancestor) {
        let fresh = context.fresh_var();
        let ty = context.var(fresh);
        renaming.bind(variable, ty);
    }
    let ancestor = context.substitute(&renaming, &ancestor);
    let inputs = [constraint(both_b, ancestor)];
    let registry = VariableRegistry::from_constraints(&context, &inputs, &protected);
    let mut normalizer = Normalizer::new(&inputs, &registry);
    // This failed match took ~49 million steps before product pruning.
    // Use a generous deterministic budget, not a timing assertion.
    normalizer.remaining_steps = Some(50_000);
    assert_eq!(normalizer.next(&mut context), None);
    assert_eq!(normalizer.next(&mut context), None);
}

#[test]
fn ordered_product_ancestor_requirements_reject_the_slow_seed_without_branch_explosion() {
    let mut context = Ctx::new_test();
    // Fresh case 556 of seed 5572990300151731535. The unfactored match
    // needed 1,874,892 continuation steps and returned no normalized branch.
    let delta = context.var(Var::Free(3));
    let gamma = context.var(Var::Free(2));
    let beta = context.var(Var::Free(1));
    let gamma_or_beta = context.union(&gamma, &beta);
    let a = context.product(&delta, &gamma_or_beta);
    let int = context.basic(Basic::Int);
    let str_ = context.basic(Basic::Str);
    let excluded = context.product(&gamma, &str_);
    let b = context.not(&excluded);
    let first = context.product(&a, &int);
    let second = context.product(&b, &beta);
    let both_s = context.intersect(&a, &b);
    let both_t = context.intersect(&int, &beta);
    let right = context.product(&both_s, &both_t);
    let positive = context.intersect(&first, &right);
    let ancestor = context.diff(&positive, &second);
    let mut universe = context.bottom();
    universe.products = context.products.top();
    let not_second = context.not(&second);
    let requirements = [universe, first, right, not_second];
    let (inputs, registry) =
        super::super::instance_constraints(&mut context, &both_s, &ancestor, &requirements);
    let mut normalizer = Normalizer::new(&inputs, &registry);
    normalizer.remaining_steps = Some(1_000);
    assert_eq!(normalizer.next(&mut context), None);
    assert_eq!(normalizer.next(&mut context), None);
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 1024, failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn protected_finite_normalization_agrees_with_subtyping(left in arb_expr(3), right in arb_expr(3)) {
        let mut context = Ctx::new_test();
        let left = left.eval(&mut context);
        let right = right.eval(&mut context);
        let constraints = [constraint(left, right)];
        let expected = context.is_subtype(&left, &right);
        let protected: Vec<_> = (0..4).map(Var::Free).collect();
        let registry = VariableRegistry::from_constraints(&context, &constraints, &protected);
        let mut normalizer = Normalizer::new(&constraints, &registry);
        let result = normalizer.next(&mut context);
        prop_assert_eq!(result.is_some(), expected);
        if let Some(bounds) = result { prop_assert!(bounds.is_empty()); }
    }

    #[test]
    fn finite_bounds_preserve_solutions_under_sample_substitutions(
        left in arb_expr(2), right in arb_expr(2), replacements in prop::array::uniform4(arb_expr(1)),
        protected_mask in 0u8..16,
    ) {
        let mut context = Ctx::new_test();
        let left = left.eval(&mut context);
        let right = right.eval(&mut context);
        let constraints = [constraint(left, right)];
        let protected: Vec<_> = (0..4).filter(|i| protected_mask & (1 << i) != 0).map(Var::Free).collect();
        let registry = VariableRegistry::from_constraints(&context, &constraints, &protected);
        let mut substitution = Substitution::new();
        for (index, replacement) in replacements.iter().enumerate() {
            let variable = Var::Free(index as u32);
            if !protected.contains(&variable) {
                let replacement = replacement.eval(&mut context);
                substitution.bind(variable, replacement);
            }
        }
        let l = context.substitute(&substitution, &left);
        let r = context.substitute(&substitution, &right);
        let expected = context.is_subtype(&l, &r);
        let results = normalize(&mut context, &constraints, &protected);
        let actual = results.iter().any(|bounds| satisfies(&mut context, &registry, bounds, &substitution));
        prop_assert_eq!(actual, expected);
    }
}
