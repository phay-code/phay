use super::*;
use crate::constraints::{Constraint, is_solvable, is_subtype_of_conjunction_instance};
use crate::testing::{
    Basic, Ctx, Var, arb_expr, assert_structurally_equal, basic_from, structurally_equal,
};
use crate::types::TypeVar;
use proptest::prelude::*;

impl Decision {
    fn expect_decided(self) -> bool {
        match self {
            Self::Proven => true,
            Self::Refuted => false,
            Self::Pending => panic!("expected a completed emptiness decision"),
        }
    }
}

impl<C, V> PreparedSingleNormalForm<C, V> {
    fn into_parts(self) -> (Vec<C>, Vec<C>, Vec<V>) {
        (
            self.positive_constructors,
            self.negative_constructors,
            self.positive_variables,
        )
    }
}

#[test]
fn product_exclusions_prevent_speculative_recursive_argument_expansion() {
    // Reduced from public witness seed 14872950115057103465. With B = Int x
    // top and X(S) = top x S, R(t) = B & ((t & X(R(t))) |
    // (~X(B) & t & ~X(R(t)))). R(t) <= B independently of t, so
    // P & X(R(P)) & ~X(B) is empty. Testing the positive components before
    // applying ~X(B) instead expands R's argument variables through Step 4/5.
    let mut ctx = Ctx::new_test();
    let parameter = Var::Bound(0);
    let t = ctx.var(parameter.clone());
    let int = ctx.basic(Basic::Int);
    let basic_pair = ctx.product(&int, &ctx.top());
    let id = ctx.new_def_id();
    let recursive = ctx.reference(id.clone(), vec![t]);
    let recursive_tail = ctx.product(&ctx.top(), &recursive);
    let basic_tail = ctx.product(&ctx.top(), &basic_pair);
    let inside = ctx.intersect(&t, &recursive_tail);
    let outside = ctx.diff(&t, &basic_tail);
    let outside = ctx.diff(&outside, &recursive_tail);
    let alternatives = ctx.union(&inside, &outside);
    let body = ctx.intersect(&basic_pair, &alternatives);
    ctx.define(id.clone(), vec![parameter], body);
    let p = ctx.var(Var::Bound(129));
    let q = ctx.var(Var::Bound(132));
    let pair = ctx.product(&p, &q);
    let instance = ctx.reference(id.clone(), vec![pair]);
    let tail = ctx.product(&ctx.top(), &instance);
    let positive = ctx.intersect(&pair, &tail);
    let clause = ctx.diff(&positive, &basic_tail);

    let mut pending = Query::new();
    pending.exploration_limit = 1;
    pending.matching_steps = 0;
    assert_eq!(ctx.empty_at_depth(&mut pending, &clause), Decision::Pending);
    assert_eq!(pending.depth, 0);
    assert!(pending.products.is_empty());

    let mut query = Query::new();
    query.exploration_limit = 1;
    query.matching_steps = 128;
    let before = crate::testing::type_node_count(&ctx);
    assert_eq!(ctx.empty_at_depth(&mut query, &clause), Decision::Proven);
    assert!(crate::testing::type_node_count(&ctx) - before <= 512);
    assert_eq!(query.depth_cutoffs, 0);
    assert_eq!(query.depth, 0);
    assert!(query.products.is_empty());

    // A different exclusion does not cover the recursive tail. Failure of
    // the independent proof must leave ordinary decomposition available.
    let str_ = ctx.basic(Basic::Str);
    let other = ctx.product(&str_, &ctx.top());
    let other_tail = ctx.product(&ctx.top(), &other);
    let instance = ctx.reference(id, vec![basic_pair]);
    let tail = ctx.product(&ctx.top(), &instance);
    let positive = ctx.intersect(&basic_pair, &tail);
    let nonempty = ctx.diff(&positive, &other_tail);
    assert!(!ctx.is_subtype(&nonempty, &ctx.bottom()));
}

#[test]
fn recursive_product_cleanup_has_bounded_work() {
    // Reduced from public solver seed 3799983973346383573. With
    // P = top x R(A, B), these definitions say:
    // R(A, B) = (A \ P) | (S(A, B) & P), S(A, B) = B | P.
    // Substituting S cancels B: R(A, B) = A | P. Matching against
    // transformed ancestors instead of proving current emptiness needlessly
    // expands variables in recursive arguments when checking B's relevance.
    let mut ctx = Ctx::new_test();
    let a = Var::Bound(0);
    let b = Var::Bound(1);
    let alpha = ctx.var(a.clone());
    let beta = ctx.var(b.clone());
    let first = ctx.new_def_id();
    let second = ctx.new_def_id();
    let r = ctx.reference(first.clone(), vec![alpha, beta]);
    let s = ctx.reference(second.clone(), vec![alpha, beta]);
    let p = ctx.product(&ctx.top(), &r);
    let outside = ctx.diff(&alpha, &p);
    let inside = ctx.intersect(&s, &p);
    let body = ctx.union(&outside, &inside);
    ctx.define(first, vec![a.clone(), b.clone()], body);
    let body = ctx.union(&beta, &p);
    ctx.define(second, vec![a.clone(), b.clone()], body);
    let mut sigma = Substitution::new();
    sigma.bind(b.clone(), ctx.bottom());
    let without = ctx.substitute(&sigma, &r);
    // With no independent-check fuel, retain the undecided obligation and
    // restore scopes rather than treating suspension as emptiness/nonemptiness.
    let difference = ctx.diff(&r, &without);
    let mut pending = Query::new();
    pending.exploration_limit = 1;
    pending.matching_steps = 0;
    assert_eq!(
        ctx.empty_at_depth(&mut pending, &difference),
        Decision::Pending
    );
    assert_eq!(pending.depth, 0);
    assert!(pending.products.is_empty() && pending.arrows.is_empty() && pending.records.is_empty());
    for (left, right) in [(r, without), (without, r)] {
        let difference = ctx.diff(&left, &right);
        let mut q = Query::new();
        q.exploration_limit = 2;
        q.matching_steps = 1_024;
        let before = crate::testing::type_node_count(&ctx);
        assert_eq!(ctx.empty_at_depth(&mut q, &difference), Decision::Proven);
        assert!(crate::testing::type_node_count(&ctx) - before <= 1_024);
        assert_eq!(q.depth_cutoffs, 0);
        assert_eq!(q.depth, 0);
        assert!(q.products.is_empty() && q.arrows.is_empty() && q.records.is_empty());
    }
    assert!(!ctx.is_meaningful(&r, &b));
    assert!(ctx.is_meaningful(&r, &a));
}

fn captured_arrow_agreement(ctx: &mut Ctx, parameter: Var) -> (Dnfs, Dnfs) {
    let p = ctx.var(parameter.clone());
    let u = ctx.not(&p);
    let id = ctx.new_def_id();
    let r = ctx.reference(id.clone(), vec![p]);
    let a = ctx.basic(Basic::Int);
    let f = ctx.arrow(&a, &u);
    let g = ctx.arrow(&a, &r);
    let both = ctx.intersect(&f, &g);
    let not_f = ctx.not(&f);
    let not_g = ctx.not(&g);
    let neither = ctx.intersect(&not_f, &not_g);
    let agreement = ctx.union(&both, &neither);
    let body = ctx.intersect(&u, &agreement);
    ctx.define(id, vec![parameter], body);
    (ctx.intersect(&u, &f), ctx.intersect(&r, &g))
}

#[test]
fn recursive_arrow_agreement_reuses_known_instances_with_bounded_work() {
    for parameter in [Var::Free(129), Var::Bound(129)] {
        let mut ctx = Ctx::new_test();
        let (left, right) = captured_arrow_agreement(&mut ctx, parameter);
        let difference = ctx.diff(&left, &right);
        let mut query = Query::new();
        query.exploration_limit = 2;
        query.matching_steps = 64;
        let before = node_counts(&ctx);
        assert_eq!(
            ctx.empty_at_depth(&mut query, &difference),
            Decision::Proven
        );
        assert_eq!(query.depth_cutoffs, 0);
        assert_eq!(query.depth, 0);
        assert!(query.products.is_empty() && query.arrows.is_empty() && query.records.is_empty());
        let after = node_counts(&ctx);
        assert!(
            after.0 + after.1 + after.2 + after.3 - before.0 - before.1 - before.2 - before.3
                <= 512
        );
    }
}

#[test]
fn captured_existential_instance_match_finishes_with_sufficient_work() {
    let mut ctx = Ctx::new_test();
    let (left, right) = captured_arrow_agreement(&mut ctx, Var::Bound(129));
    let difference = ctx.diff(&left, &right);
    let unfolded = ctx.unfold_references(&difference);
    let mut paths = ctx.arrows.paths(unfolded.arrows);
    let normal = Ctx::arrow_clause(ctx.arrows.next_path(&mut paths).unwrap());
    let ancestor = ctx.arrow_clause_type(&normal);
    let requirements = ctx.clause_requirements(ClauseKind::Arrow, &normal);
    let mut query = Query::new();
    let prepared = ctx.prepare_structured_path(&mut query, normal);
    let form = ctx.eliminate_positive_arrow_variable(
        &mut query,
        &prepared.positive_constructors,
        &prepared.negative_constructors,
        &prepared.positive_variables[0],
        ArrowBranch::Plain,
    );
    let component = ctx.diff(
        &form.positive_constructors[0].1,
        &form.negative_constructors[0].1,
    );
    let unfolded = ctx.unfold_references(&component);
    let mut paths = ctx.arrows.paths(unfolded.arrows);
    let current = loop {
        let path = ctx
            .arrows
            .next_path(&mut paths)
            .expect("captured constructor-only clause");
        let normal = Ctx::arrow_clause(path);
        if !normal.positive_variables.is_empty() || !normal.negative_variables.is_empty() {
            continue;
        }
        break ctx.arrow_clause_type(&normal);
    };
    assert_eq!(
        poll_subtype_of_conjunction_instance(&mut ctx, &current, &ancestor, &requirements, 4096),
        Poll::Ready(true)
    );
}

#[test]
fn known_instances_compose_simultaneously_and_restore_all_kind_stacks() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(0));
    let int = ctx.basic(Basic::Int);
    let product = ctx.product(&alpha, &int);
    let arrow = ctx.arrow(&int, &alpha);
    let record = ctx.record(
        [("x", FieldType::required(alpha))],
        crate::types::RecordOpenness::Closed,
    );
    let mut query = Query::new();
    query
        .products
        .push(assumption(&mut ctx, ClauseKind::Product, product, 0));
    query
        .arrows
        .push(assumption(&mut ctx, ClauseKind::Arrow, arrow, 0));
    query
        .records
        .push(assumption(&mut ctx, ClauseKind::Record, record, 0));
    let original = query.instance_snapshot();
    let mut first = Substitution::new();
    first.bind(Var::Free(0), beta);
    first.bind(Var::Bound(0), alpha);
    query.instantiate_assumptions(&mut ctx, &first);
    let renamed = query.instance_snapshot();
    assert_eq!(
        renamed,
        original
            .iter()
            .map(|ty| ctx.substitute(&first, ty))
            .collect::<Vec<_>>()
    );
    assert_eq!(query.products[0].clause, product);
    assert_eq!(query.arrows[0].clause, arrow);
    assert_eq!(query.records[0].clause, record);
    // Rewriting alone cannot establish a constructor guard.
    assert!(!query.assumes_product_empty(&mut ctx, &renamed[0]));
    query.depth = 1;
    query.matching_steps = 64;
    assert!(query.assumes_product_empty(&mut ctx, &renamed[0]));
    let mut second = Substitution::new();
    second.bind(Var::Bound(0), int);
    query.instantiate_assumptions(&mut ctx, &second);
    assert_eq!(
        query.instance_snapshot(),
        renamed
            .iter()
            .map(|ty| ctx.substitute(&second, ty))
            .collect::<Vec<_>>()
    );
    query.restore_instances(&renamed);
    assert_eq!(query.instance_snapshot(), renamed);
    query.restore_instances(&original);
    assert_eq!(query.instance_snapshot(), original);
}

#[test]
fn pending_variable_branches_restore_outer_known_instances() {
    for limit in [0, 1] {
        let mut ctx = Ctx::new_test();
        let (left, right) = captured_arrow_agreement(&mut ctx, Var::Bound(129));
        let difference = ctx.diff(&left, &right);
        let alpha = ctx.var(Var::Bound(129));
        let outer = ctx.record(
            [("x", FieldType::required(alpha))],
            crate::types::RecordOpenness::Closed,
        );
        let mut query = Query::new();
        query.exploration_limit = limit;
        query.matching_steps = 0;
        query
            .records
            .push(assumption(&mut ctx, ClauseKind::Record, outer, 0));
        let before = query.instance_snapshot();
        assert_eq!(
            ctx.empty_at_depth(&mut query, &difference),
            Decision::Pending
        );
        assert_eq!(query.instance_snapshot(), before);
        assert_eq!(query.depth, 0);
        assert!(query.arrows.is_empty() && query.products.is_empty());
        assert_eq!(query.records.len(), 1);
    }
}

#[test]
fn failed_known_instance_does_not_reject_other_instances_or_cache_pending() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let ancestor = ctx.product(&alpha, &int);
    let current = ctx.product(&int, &int);
    let mut entry = assumption(&mut ctx, ClauseKind::Product, ancestor, 0);
    entry.instance = ctx.product(&str_, &int);
    let mut query = Query::new();
    query.depth = 1;
    query.matching_steps = 0;
    query.products.push(entry);
    assert!(!query.assumes_product_empty(&mut ctx, &current));
    assert!(query.containment.is_empty());
    query.matching_steps = 64;
    // The known Str instance fails, but the original ancestor still has an
    // Int instance. Only the general answer belongs in this cache.
    assert!(query.assumes_product_empty(&mut ctx, &current));
    assert_eq!(query.containment.get(&(current, ancestor)), Some(&true));
}

#[test]
fn decided_arrow_variable_branches_restore_outer_known_instances() {
    for empty in [false, true] {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let outer = ctx.record(
            [("x", FieldType::required(alpha))],
            crate::types::RecordOpenness::Closed,
        );
        let mut query = Query::new();
        query
            .records
            .push(assumption(&mut ctx, ClauseKind::Record, outer, 0));
        let before = query.instance_snapshot();
        let negative = if empty {
            vec![(ctx.bottom(), ctx.top())]
        } else {
            vec![]
        };
        assert_eq!(
            ctx.arrow_normal_form_is_empty(&mut query, vec![], negative, vec![Var::Free(0)]),
            Decision::from(empty)
        );
        assert_eq!(query.instance_snapshot(), before);
        assert_eq!(query.depth, 0);
        assert!(query.arrows.is_empty() && query.products.is_empty());
    }
}

#[test]
fn record_boolean_shell_is_not_silently_dropped_by_semantic_checks() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Free(1));
    let alpha = Dnfs {
        records: alpha.records,
        ..ctx.bottom()
    };
    let beta = Dnfs {
        records: beta.records,
        ..ctx.bottom()
    };
    let universe = Dnfs {
        records: ctx.records.top(),
        ..ctx.bottom()
    };
    let bottom = ctx.bottom();
    assert!(!ctx.is_subtype(&universe, &bottom));
    assert!(!ctx.is_subtype(&alpha, &bottom));
    assert!(!ctx.is_subtype(&alpha, &beta));
    assert!(ctx.is_subtype(&alpha, &universe));
    let contradiction = ctx.diff(&alpha, &alpha);
    assert!(ctx.is_subtype(&contradiction, &bottom));
}

#[test]
fn record_subtyping_agrees_with_independent_semantic_fixtures() {
    for case in crate::testing::records::subtyping_cases() {
        let mut ctx = Ctx::new_test();
        let left = case.subtype.eval(&mut ctx);
        let right = case.supertype.eval(&mut ctx);
        assert_eq!(
            ctx.is_subtype(&left, &right),
            case.expected,
            "{}",
            case.name
        );
    }
}

#[test]
fn nested_records_keep_full_value_kinds_and_shared_variable_meaning() {
    use crate::types::{FieldType, RecordOpenness};
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let alpha = ctx.var(Var::Free(0));
    let pair = ctx.product(&alpha, &int);
    let function = ctx.arrow(&ctx.top(), &int);
    let inner = ctx.record(
        [
            ("pair", FieldType::required(pair)),
            ("function", FieldType::optional(function)),
        ],
        RecordOpenness::Closed,
    );
    let outer = ctx.record(
        [("inner", FieldType::required(inner))],
        RecordOpenness::Open,
    );
    let wide = ctx.record(
        [("pair", FieldType::required(ctx.top()))],
        RecordOpenness::Open,
    );
    let wide = ctx.record([("inner", FieldType::required(wide))], RecordOpenness::Open);
    assert!(ctx.is_subtype(&outer, &wide));
    let wrong = ctx.record([("inner", FieldType::required(str_))], RecordOpenness::Open);
    assert!(!ctx.is_subtype(&outer, &wrong));
    assert_eq!(ctx.meaningful_vars(&outer), vec![Var::Free(0)]);
    let not_alpha = ctx.not(&alpha);
    let negative = ctx.record(
        [("x", FieldType::required(not_alpha))],
        RecordOpenness::Open,
    );
    let constrained = ctx.intersect(&alpha, &negative);
    // Erasing only the outer literal decides emptiness, not equivalence.
    assert!(!ctx.is_subtype(&constrained, &ctx.bottom()));
    assert!(!ctx.is_equivalent(&constrained, &negative));
}

#[test]
fn record_defaults_preserve_additional_field_existence() {
    use crate::types::{FieldType, RecordOpenness};
    let mut ctx = Ctx::new_test();
    let empty = ctx.record([], RecordOpenness::Closed);
    let all = ctx.record([], RecordOpenness::Open);
    let absent = ctx.record([("x", ctx.absent_field())], RecordOpenness::Open);
    let nonempty = ctx.diff(&all, &empty);
    let outside_x = ctx.intersect(&nonempty, &absent);
    assert!(!ctx.is_subtype(&outside_x, &ctx.bottom()));
    assert!(!ctx.is_subtype(&outside_x, &empty));
    let closed_absent = ctx.record([("x", ctx.absent_field())], RecordOpenness::Closed);
    assert!(ctx.is_equivalent(&closed_absent, &empty));
    // Interning more labels must not change any of these answers or bound
    // open records to the finite registry. No new label is needed as a witness.
    ctx.record(
        [("already_known", FieldType::required(ctx.top()))],
        RecordOpenness::Closed,
    );
    assert!(!ctx.is_subtype(&outside_x, &ctx.bottom()));
    assert!(ctx.is_subtype(&outside_x, &absent));
    let required = ctx.record(
        [("x", FieldType::required(ctx.top()))],
        RecordOpenness::Open,
    );
    let optional = ctx.record(
        [("x", FieldType::optional(ctx.top()))],
        RecordOpenness::Open,
    );
    let missing = ctx.diff(&optional, &required);
    assert!(ctx.is_equivalent(&missing, &absent));
}

#[test]
fn optional_fields_need_no_value_emptiness_checks() {
    use crate::types::{FieldType, RecordOpenness};
    let mut ctx = Ctx::new_test();
    let unknown = ctx.new_def_id();
    let unknown = ctx.reference(unknown, vec![]);
    let optional = ctx.record(
        [("x", FieldType::optional(unknown))],
        RecordOpenness::Closed,
    );
    assert!(!ctx.is_subtype(&optional, &ctx.bottom())); // The field can be absent.
    let impossible = ctx.record(
        [
            ("x", FieldType::optional(unknown)),
            ("y", FieldType::required(ctx.bottom())),
        ],
        RecordOpenness::Closed,
    );
    assert!(ctx.is_subtype(&impossible, &ctx.bottom()));
}

#[test]
fn record_partition_counterexample_stops_before_exponential_siblings() {
    use crate::types::{FieldType, RecordOpenness};
    for size in [8, 16, 32] {
        let mut ctx = Ctx::new_test();
        let excluded: Vec<_> = (0..size)
            .map(|i| {
                let tag = ctx.var(Var::Bound(i as u32));
                ctx.record(
                    [
                        ("x", FieldType::optional(tag)),
                        ("y", FieldType::optional(tag)),
                    ],
                    RecordOpenness::Open,
                )
            })
            .collect();
        let union = ctx.union_all(excluded);
        let all = ctx.record([], RecordOpenness::Open);
        let subject = ctx.diff(&all, &union);
        let before = crate::testing::type_node_count(&ctx);
        let mut query = Query::new();
        assert_eq!(ctx.empty_at_depth(&mut query, &subject), Decision::Refuted);
        // Two explicit-field choices per negative already give 2^size
        // assignments. Only the first path to an inhabited leaf is needed.
        assert_eq!(query.record_partitions, size + 1);
        assert!(crate::testing::type_node_count(&ctx) - before <= 64 * size * size + 128);
    }
}

#[test]
fn record_field_and_partition_siblings_can_decide_after_pending() {
    use crate::types::{FieldType, RecordOpenness};
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let deep = ctx.product(&int, &int);
    let dead_sibling = ctx.record(
        [
            ("x", FieldType::required(deep)),
            ("y", FieldType::required(ctx.bottom())),
        ],
        RecordOpenness::Open,
    );
    let mut query = Query::new();
    query.exploration_limit = 2;
    assert_eq!(
        ctx.empty_at_depth(&mut query, &dead_sibling),
        Decision::Proven
    );
    assert!(query.depth_cutoffs > 0);
    assert_eq!(query.depth, 0);
    let either = ctx.union(&deep, &int);
    let positive = ctx.record(
        [
            ("x", FieldType::required(either)),
            ("y", FieldType::required(int)),
        ],
        RecordOpenness::Closed,
    );
    let negative = ctx.record(
        [
            ("x", FieldType::required(int)),
            ("y", FieldType::required(str_)),
        ],
        RecordOpenness::Open,
    );
    let subject = ctx.diff(&positive, &negative);
    let mut query = Query::new();
    query.exploration_limit = 2;
    // Violating the negative at x leaves the deep product (Pending).
    // Violating it at y leaves an immediate inhabited Int witness.
    assert_eq!(ctx.empty_at_depth(&mut query, &subject), Decision::Refuted);
    assert!(query.depth_cutoffs > 0);
    assert_eq!(query.depth, 0);
}

fn record_list(ctx: &mut Ctx, element: Dnfs) -> Dnfs {
    use crate::types::RecordOpenness;
    let def = ctx.new_def_id();
    let parameter = ctx.fresh_var();
    let p = ctx.var(parameter.clone());
    let recursive = ctx.reference(def.clone(), vec![p]);
    let empty = ctx.record([], RecordOpenness::Closed);
    let cons = ctx.record(
        [
            ("head", FieldType::required(p)),
            ("tail", FieldType::required(recursive)),
        ],
        RecordOpenness::Closed,
    );
    let body = ctx.union(&empty, &cons);
    ctx.define(def.clone(), vec![parameter], body);
    ctx.reference(def, vec![element])
}

fn assert_record_decision(ctx: &mut Ctx, ty: Dnfs, empty: bool) {
    let mut query = Query::new();
    query.exploration_limit = 32;
    query.matching_steps = 16_384;
    assert_eq!(ctx.empty_at_depth(&mut query, &ty), Decision::from(empty));
    assert_eq!(query.depth, 0);
    assert!(query.records.is_empty());
    assert!(query.products.is_empty());
    assert!(query.arrows.is_empty());
}

#[test]
fn recursive_record_lists_have_the_expected_finite_witnesses_and_variance() {
    use crate::types::RecordOpenness;
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let both = ctx.union(&int, &str_);
    let narrow = record_list(&mut ctx, int);
    let wide = record_list(&mut ctx, both);
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Free(1));
    let alpha_list = record_list(&mut ctx, alpha);
    let alpha_beta = ctx.intersect(&alpha, &beta);
    let narrow_variables = record_list(&mut ctx, alpha_beta);
    for (left, right, expected) in [
        (narrow, wide, true),
        (wide, narrow, false),
        (narrow_variables, alpha_list, true),
        (alpha_list, narrow_variables, false),
    ] {
        let difference = ctx.diff(&left, &right);
        assert_record_decision(&mut ctx, difference, expected);
    }
    let empty = ctx.record([], RecordOpenness::Closed);
    let mut witness = empty;
    // The expected language is empty or a finite chain of Int heads.
    // These concrete witnesses do not use the production recursion cache.
    for _ in 0..6 {
        let difference = ctx.diff(&witness, &narrow);
        assert_record_decision(&mut ctx, difference, true);
        let wrong = ctx.record(
            [
                ("head", FieldType::required(str_)),
                ("tail", FieldType::required(witness)),
            ],
            RecordOpenness::Closed,
        );
        let difference = ctx.diff(&wrong, &narrow);
        assert_record_decision(&mut ctx, difference, false);
        witness = ctx.record(
            [
                ("head", FieldType::required(int)),
                ("tail", FieldType::required(witness)),
            ],
            RecordOpenness::Closed,
        );
    }
    let a = ctx.new_def_id();
    let alias = ctx.reference(a.clone(), vec![]);
    ctx.define(a, vec![], narrow);
    let difference = ctx.diff(&narrow, &alias);
    assert_record_decision(&mut ctx, difference, true);
    let difference = ctx.diff(&alias, &narrow);
    assert_record_decision(&mut ctx, difference, true);
}

#[test]
fn record_field_guards_close_required_cycles_but_not_optional_or_finite_bases() {
    use crate::types::RecordOpenness;
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let recursive = ctx.reference(def.clone(), vec![]);
    let required = ctx.record(
        [("next", FieldType::required(recursive))],
        RecordOpenness::Closed,
    );
    ctx.define(def.clone(), vec![], required);
    assert_record_decision(&mut ctx, recursive, true); // No finite well-founded value.
    let optional = ctx.record(
        [("next", FieldType::optional(recursive))],
        RecordOpenness::Closed,
    );
    ctx.define(def.clone(), vec![], optional);
    assert_record_decision(&mut ctx, recursive, false); // Missing next is a base.
    let empty = ctx.record([], RecordOpenness::Closed);
    let body = ctx.union(&required, &empty);
    ctx.define(def.clone(), vec![], body);
    assert_record_decision(&mut ctx, recursive, false);
    // A new public query must not retain conditional proofs from an older definition.
    ctx.define(def, vec![], required);
    assert_record_decision(&mut ctx, recursive, true);
    assert!(ctx.is_subtype(&recursive, &ctx.bottom()));
}

#[test]
fn mutual_records_and_mixed_constructor_cycles_are_guarded() {
    use crate::types::RecordOpenness;
    let mut ctx = Ctx::new_test();
    let first = ctx.new_def_id();
    let second = ctx.new_def_id();
    let a = ctx.reference(first.clone(), vec![]);
    let b = ctx.reference(second.clone(), vec![]);
    let int = ctx.basic(Basic::Int);
    let pair = ctx.product(&int, &b);
    let body = ctx.record([("pair", FieldType::required(pair))], RecordOpenness::Open);
    ctx.define(first, vec![], body);
    let back = ctx.record([("back", FieldType::required(a))], RecordOpenness::Closed);
    ctx.define(second.clone(), vec![], back);
    assert_record_decision(&mut ctx, a, true);
    assert_record_decision(&mut ctx, b, true);
    let empty = ctx.record([], RecordOpenness::Closed);
    let with_base = ctx.union(&back, &empty);
    ctx.define(second, vec![], with_base);
    assert_record_decision(&mut ctx, a, false);
    assert_record_decision(&mut ctx, b, false);
    // A function-valued field can be inhabited even with an empty result
    // type: the existing arrow semantics include diverging functions.
    let function = ctx.arrow(&int, &ctx.bottom());
    let record = ctx.record(
        [("f", FieldType::required(function))],
        RecordOpenness::Closed,
    );
    assert_record_decision(&mut ctx, record, false);
}

#[test]
fn alternating_record_arrow_cycles_use_separate_guarded_scopes() {
    use crate::types::RecordOpenness;
    let mut ctx = Ctx::new_test();
    let left_id = ctx.new_def_id();
    let right_id = ctx.new_def_id();
    let left = ctx.reference(left_id.clone(), vec![]);
    let right = ctx.reference(right_id.clone(), vec![]);
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let left_arrow = ctx.arrow(&int, &left);
    let right_arrow = ctx.arrow(&int, &right);
    let left_body = ctx.record(
        [("f", FieldType::required(left_arrow))],
        RecordOpenness::Closed,
    );
    let right_body = ctx.record(
        [("f", FieldType::required(right_arrow))],
        RecordOpenness::Closed,
    );
    ctx.define(left_id, vec![], left_body);
    ctx.define(right_id.clone(), vec![], right_body);
    let difference = ctx.diff(&left, &right);
    assert_record_decision(&mut ctx, difference, true);
    let difference = ctx.diff(&right, &left);
    assert_record_decision(&mut ctx, difference, true);
    assert_record_decision(&mut ctx, left, false);
    let changed = ctx.arrow(&str_, &right);
    let changed = ctx.record(
        [("f", FieldType::required(changed))],
        RecordOpenness::Closed,
    );
    ctx.define(right_id, vec![], changed);
    let difference = ctx.diff(&left, &right);
    assert_record_decision(&mut ctx, difference, false);
}

#[test]
fn record_descendant_assumptions_do_not_escape_failed_ancestors() {
    use crate::types::RecordOpenness;
    let mut ctx = Ctx::new_test();
    let first = ctx.new_def_id();
    let second = ctx.new_def_id();
    let a = ctx.reference(first.clone(), vec![]);
    let b = ctx.reference(second.clone(), vec![]);
    let wrapped_b = ctx.record([("next", FieldType::required(b))], RecordOpenness::Closed);
    let wrapped_a = ctx.record([("next", FieldType::required(a))], RecordOpenness::Closed);
    let int = ctx.basic(Basic::Int);
    let with_base = ctx.union(&wrapped_b, &int);
    ctx.define(first, vec![], with_base);
    ctx.define(second, vec![], wrapped_a);
    let mut query = Query::new();
    query.exploration_limit = 16;
    for ty in [wrapped_b, a, b, wrapped_a, wrapped_b] {
        assert_eq!(ctx.empty_at_depth(&mut query, &ty), Decision::Refuted);
        assert!(query.records.is_empty());
        assert_eq!(query.depth, 0);
    }
}

#[test]
fn record_original_literals_kind_and_guards_survive_factoring() {
    use crate::types::RecordOpenness;
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(0));
    let positive = ctx.record([("x", FieldType::required(alpha))], RecordOpenness::Open);
    let negative = ctx.record([("x", FieldType::optional(int))], RecordOpenness::Closed);
    let constructors = ctx.diff(&positive, &negative);
    let signed = ctx.intersect(&constructors, &alpha);
    let signed = ctx.diff(&signed, &beta);
    let mut paths = ctx.records.paths(signed.records);
    let clause = Ctx::record_clause(ctx.records.next_path(&mut paths).unwrap());
    assert!(ctx.records.next_path(&mut paths).is_none());
    let original = ctx.record_clause_type(&clause);
    assert_eq!(original, signed);
    let requirements = ctx.record_clause_requirements(&clause);
    assert_eq!(requirements.len(), 5);
    let combined = requirements
        .iter()
        .fold(ctx.top(), |ty, next| ctx.intersect(&ty, next));
    assert_eq!(combined, original);
    assert_eq!(requirements[0].basics, ctx.basics.bottom());
    assert_eq!(requirements[0].records, ctx.records.top());
    let mut query = Query::new();
    query
        .records
        .push(assumption(&mut ctx, ClauseKind::Record, original, 1));
    query.depth = 1;
    assert!(!query.assumes_record_empty(&mut ctx, &original));
    assert!(query.containment.is_empty());
    query.depth = 2;
    assert!(query.assumes_record_empty(&mut ctx, &original));
    assert!(!query.assumes_product_empty(&mut ctx, &original));
    query.records.pop();
    assert!(!query.assumes_record_empty(&mut ctx, &original));
}

#[test]
fn pending_recursive_records_do_not_starve_field_partition_or_path_siblings() {
    use crate::types::RecordOpenness;
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let recursive = ctx.reference(def.clone(), vec![]);
    let loop_body = ctx.record(
        [("next", FieldType::required(recursive))],
        RecordOpenness::Closed,
    );
    ctx.define(def, vec![], loop_body);
    let impossible = ctx.record(
        [
            ("x", FieldType::required(recursive)),
            ("y", FieldType::required(ctx.bottom())),
        ],
        RecordOpenness::Open,
    );
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let either = ctx.union(&recursive, &int);
    let positive = ctx.record(
        [
            ("x", FieldType::required(either)),
            ("y", FieldType::required(int)),
        ],
        RecordOpenness::Closed,
    );
    let negative = ctx.record(
        [
            ("x", FieldType::required(int)),
            ("y", FieldType::required(str_)),
        ],
        RecordOpenness::Open,
    );
    let difference = ctx.diff(&positive, &negative);
    let empty = ctx.record([], RecordOpenness::Closed);
    let union = ctx.union(&loop_body, &empty);
    for (ty, expected) in [
        (recursive, Decision::Pending),
        (impossible, Decision::Proven),
        (difference, Decision::Refuted),
        (union, Decision::Refuted),
    ] {
        let mut query = Query::new();
        query.use_memo = false;
        query.exploration_limit = 4;
        assert_eq!(ctx.empty_at_depth(&mut query, &ty), expected);
        assert!(query.depth_cutoffs > 0);
        assert!(query.records.is_empty());
        assert_eq!(query.depth, 0);
    }
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 256, failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn flat_record_subtyping_agrees_with_exhaustive_tagged_membership(
        left in crate::testing::records::arb_flat_type(),
        right in crate::testing::records::arb_flat_type(),
    ) {
        let expected = left.is_subtype_on(&right, crate::testing::records::flat_values());
        let mut ctx = Ctx::new_test();
        let left = left.eval(&mut ctx);
        let right = right.eval(&mut ctx);
        prop_assert_eq!(ctx.is_subtype(&left, &right), expected);
        let difference = ctx.diff(&left, &right);
        let mut independent = Query::new();
        independent.use_memo = false;
        prop_assert_eq!(ctx.empty_at_depth(&mut independent, &difference), Decision::from(expected));
        prop_assert!(independent.records.is_empty());
    }
}

fn node_counts(ctx: &Ctx) -> (usize, usize, usize, usize) {
    (
        ctx.basics.node_count(),
        ctx.products.node_count(),
        ctx.arrows.node_count(),
        ctx.records.node_count(),
    )
}

#[test]
fn published_outer_variable_rule_agrees_with_existing_constructor_elimination() {
    // The 2026 row paper, Section 3.2, drops noncontradictory outer variable
    // literals for emptiness, keeping nested occurrences unchanged. Compare
    // that rule with our existing 2011-style elimination on supported kinds.
    // This is a differential regression, not an independent semantic oracle.
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(1));
    let not_alpha = ctx.not(&alpha);
    let not_beta = ctx.not(&beta);
    let bottom = ctx.bottom();
    let top = ctx.top();
    let pair = ctx.product(&alpha, &not_alpha);
    let other_pair = ctx.product(&not_alpha, &alpha);
    let pair_difference = ctx.diff(&pair, &other_pair);
    let arrow = ctx.arrow(&alpha, &not_alpha);
    let other_arrow = ctx.arrow(&not_alpha, &alpha);
    let arrow_difference = ctx.diff(&arrow, &other_arrow);
    let impossible_pair = ctx.product(&bottom, &alpha);
    let constructors = [
        pair,
        pair_difference,
        arrow,
        arrow_difference,
        impossible_pair,
    ];

    for constructors in constructors {
        let constructors_empty = ctx.is_subtype(&constructors, &bottom);
        for positive in 0u8..4 {
            for negative in 0u8..4 {
                let mut clause = constructors;
                for (index, (var, complement)) in [(alpha, not_alpha), (beta, not_beta)]
                    .into_iter()
                    .enumerate()
                {
                    if positive & (1 << index) != 0 {
                        clause = ctx.intersect(&clause, &var);
                    }
                    if negative & (1 << index) != 0 {
                        clause = ctx.intersect(&clause, &complement);
                    }
                }
                assert_eq!(
                    ctx.is_subtype(&clause, &bottom),
                    positive & negative != 0 || constructors_empty,
                    "positive={positive}, negative={negative}"
                );
            }
        }
    }

    // Erasure is neither semantic equality nor a global substitution.
    let pair = ctx.product(&not_alpha, &top);
    let restricted = ctx.intersect(&alpha, &pair);
    assert!(!ctx.is_equivalent(&restricted, &pair));
    assert!(!ctx.is_subtype(&restricted, &bottom));
    let mut substitution = Substitution::new();
    substitution.bind(Var::Free(0), top);
    let replaced = ctx.substitute(&substitution, &restricted);
    assert!(ctx.is_subtype(&replaced, &bottom));
}

#[test]
fn adversarial_large_unions_cover_full_traversal_and_witness_positions() {
    use crate::testing::{empty_product_union, type_node_count};
    for size in [32, 128, 512] {
        for witness in [None, Some(0), Some(size - 1)] {
            let mut ctx = Ctx::new_test();
            let (union, arms) = empty_product_union(&mut ctx, size, witness);
            assert!(type_node_count(&ctx) <= 12 * size + 16);
            // Establish that the late witness really is late in streamed
            // order, not merely late in the source fixture's vector.
            let mut paths = ctx.products.paths(union.products);
            for arm in arms {
                let normal = Ctx::product_clause(ctx.products.next_path(&mut paths).unwrap());
                assert_eq!(ctx.product_clause_type(&normal), arm);
            }
            assert!(ctx.products.next_path(&mut paths).is_none());
            let before = type_node_count(&ctx);
            let mut query = Query::new();
            query.depth_limit = Some(8);
            query.suppress_depth_trace = true;
            assert_eq!(ctx.is_empty(&mut query, &union), witness.is_none());
            assert!(query.products.is_empty());
            assert!(query.arrows.is_empty());
            assert_eq!(query.depth_cutoffs, 0);
            // Step 4/5 rebuilding may intern complements of component tags
            // even when the final emptiness proof needs no fresh variables.
            assert!(type_node_count(&ctx) <= before + 4 * size + 32);
        }
    }
}

#[test]
fn adversarial_recursive_union_keeps_a_large_component_and_late_witness_lazy() {
    use crate::testing::{empty_product_union, paired_variable_union, type_node_count};
    for size in [32, 128, 256] {
        for inhabited in [false, true] {
            let mut ctx = Ctx::new_test();
            let (component, _) = paired_variable_union(&mut ctx, size);
            let param = Var::Free(0);
            let parameter = ctx.var(param.clone());
            let def = ctx.new_def_id();
            let recursive = ctx.reference(def.clone(), vec![parameter]);
            let body = ctx.product(&parameter, &recursive);
            ctx.define(def.clone(), vec![param], body);
            let cycle = ctx.reference(def, vec![component]);
            // Intern the instantiated constructor before the other arms.
            let first = ctx.unfold_references(&cycle);
            let (tail, _) = empty_product_union(&mut ctx, size, inhabited.then_some(size - 1));
            let union = ctx.union(&cycle, &tail);
            let unfolded = ctx.unfold_references(&union);
            let mut paths = ctx.products.paths(unfolded.products);
            let normal = Ctx::product_clause(ctx.products.next_path(&mut paths).unwrap());
            assert_eq!(ctx.product_clause_type(&normal), first);
            let before = type_node_count(&ctx);
            let mut query = Query::new();
            query.depth_limit = Some(16);
            query.suppress_depth_trace = true;
            assert_eq!(ctx.is_empty(&mut query, &union), !inhabited);
            assert!(query.products.is_empty());
            assert!(query.arrows.is_empty());
            assert!(type_node_count(&ctx) <= before + 32 * size + 128);
        }
    }
}

#[test]
fn adversarial_large_components_share_one_ancestor_substitution_and_cache_key() {
    use crate::testing::type_node_count;
    for size in [16, 64, 128] {
        let mut ctx = Ctx::new_test();
        let tags: Vec<_> = (0..size).map(|i| ctx.var(Var::Bound(i as u32))).collect();
        let component = tags
            .iter()
            .rev()
            .fold(ctx.bottom(), |ty, tag| ctx.union(tag, &ty));
        let int = ctx.basic(Basic::Int);
        let current = ctx.product(&component, &int);
        let alpha = ctx.var(Var::Free(0));
        let compatible = ctx.product(&alpha, &alpha);
        let positive = ctx.product(&alpha, &ctx.top());
        let excluded = ctx.product(&alpha, &int);
        let incompatible = ctx.diff(&positive, &excluded);
        let mut query = Query::new();
        query.depth = 1;
        query.matching_steps = 128 * size + 1_024;
        for (ancestor, expected) in [(compatible, true), (incompatible, false)] {
            query
                .products
                .push(assumption(&mut ctx, ClauseKind::Product, ancestor, 0));
            let before = type_node_count(&ctx);
            assert_eq!(query.assumes_product_empty(&mut ctx, &current), expected);
            // A failed match must have completed, not merely hit its budget.
            assert_eq!(query.containment.get(&(current, ancestor)), Some(&expected));
            assert!(type_node_count(&ctx) <= before + 128 * size * size + 1_024);
            let after = type_node_count(&ctx);
            assert_eq!(query.assumes_product_empty(&mut ctx, &current), expected);
            assert_eq!(type_node_count(&ctx), after);
            query.products.pop();
        }
    }
}

/// Adapts two-component fixtures to closed records without changing the
/// production constructor representations or their individual algorithms.
fn record_pair(ctx: &mut Ctx, first: &Dnfs, second: &Dnfs) -> Dnfs {
    ctx.record(
        [
            ("first", FieldType::required(*first)),
            ("second", FieldType::required(*second)),
        ],
        crate::types::RecordOpenness::Closed,
    )
}

fn constructor(kind: ClauseKind) -> fn(&mut Ctx, &Dnfs, &Dnfs) -> Dnfs {
    match kind {
        ClauseKind::Product => Ctx::product,
        ClauseKind::Arrow => Ctx::arrow,
        ClauseKind::Record => record_pair,
    }
}

fn record_normal(
    ctx: &mut Ctx,
    normal: &SingleNormalForm<(Dnfs, Dnfs), Var>,
) -> SingleNormalForm<Record, Var> {
    let mut convert = |pairs: &[(Dnfs, Dnfs)]| {
        pairs
            .iter()
            .map(|(a, b)| {
                let ty = record_pair(ctx, a, b);
                let RecordAtom::Record(record) = ctx.records.node_atom(ty.records) else {
                    unreachable!()
                };
                record.clone()
            })
            .collect()
    };
    SingleNormalForm {
        positive_constructors: convert(&normal.positive_constructors),
        negative_constructors: convert(&normal.negative_constructors),
        positive_variables: normal.positive_variables.clone(),
        negative_variables: normal.negative_variables.clone(),
    }
}

fn paired_clause_type(
    ctx: &mut Ctx,
    kind: ClauseKind,
    normal: &SingleNormalForm<(Dnfs, Dnfs), Var>,
) -> Dnfs {
    match kind {
        ClauseKind::Product => ctx.product_clause_type(normal),
        ClauseKind::Arrow => ctx.arrow_clause_type(normal),
        ClauseKind::Record => {
            let normal = record_normal(ctx, normal);
            ctx.record_clause_type(&normal)
        }
    }
}

fn paired_requirements(
    ctx: &mut Ctx,
    kind: ClauseKind,
    normal: &SingleNormalForm<(Dnfs, Dnfs), Var>,
) -> Vec<Dnfs> {
    match kind {
        ClauseKind::Record => {
            let normal = record_normal(ctx, normal);
            ctx.record_clause_requirements(&normal)
        }
        _ => ctx.clause_requirements(kind, normal),
    }
}

fn assumption(ctx: &mut Ctx, kind: ClauseKind, clause: Dnfs, depth: usize) -> ClauseAssumption {
    let requirements = match kind {
        ClauseKind::Product => {
            let mut paths = ctx.products.paths(clause.products);
            let normal = Ctx::product_clause(ctx.products.next_path(&mut paths).unwrap());
            assert!(ctx.products.next_path(&mut paths).is_none());
            assert_eq!(ctx.product_clause_type(&normal), clause);
            ctx.clause_requirements(kind, &normal)
        }
        ClauseKind::Arrow => {
            let mut paths = ctx.arrows.paths(clause.arrows);
            let normal = Ctx::arrow_clause(ctx.arrows.next_path(&mut paths).unwrap());
            assert!(ctx.arrows.next_path(&mut paths).is_none());
            assert_eq!(ctx.arrow_clause_type(&normal), clause);
            ctx.clause_requirements(kind, &normal)
        }
        ClauseKind::Record => {
            let mut paths = ctx.records.paths(clause.records);
            let normal = Ctx::record_clause(ctx.records.next_path(&mut paths).unwrap());
            assert!(ctx.records.next_path(&mut paths).is_none());
            assert_eq!(ctx.record_clause_type(&normal), clause);
            ctx.record_clause_requirements(&normal)
        }
    };
    ClauseAssumption {
        clause,
        instance: clause,
        requirements,
        depth,
    }
}

#[test]
fn pending_preserves_and_or_dependencies() {
    use Decision::{Pending, Proven, Refuted};
    for (left, right, and, or) in [
        (Proven, Proven, Proven, Proven),
        (Proven, Refuted, Refuted, Proven),
        (Proven, Pending, Pending, Proven),
        (Refuted, Proven, Refuted, Proven),
        (Refuted, Refuted, Refuted, Refuted),
        (Refuted, Pending, Refuted, Pending),
        (Pending, Proven, Pending, Proven),
        (Pending, Refuted, Refuted, Pending),
        (Pending, Pending, Pending, Pending),
    ] {
        assert_eq!(left.and(|| right), and);
        assert_eq!(left.or(|| right), or);
    }
    assert_eq!(
        Refuted.and(|| panic!("decided AND must short-circuit")),
        Refuted
    );
    assert_eq!(
        Proven.or(|| panic!("decided OR must short-circuit")),
        Proven
    );
}

/// A legal empty recursive type. Tests deliberately disable matching so its
/// exploration stays pending and cannot be rescued by exact cycle closure.
fn pending_product_cycle(ctx: &mut Ctx) -> Dnfs {
    let def = ctx.new_def_id();
    let reference = ctx.reference(def.clone(), vec![]);
    let int = ctx.basic(Basic::Int);
    let body = ctx.product(&reference, &int);
    ctx.define(def, vec![], body);
    reference
}

fn fairness_query() -> Query<crate::testing::Cfg> {
    let mut query = Query::new();
    query.use_memo = false;
    query.depth_limit = Some(32);
    query.suppress_depth_trace = true;
    query
}

#[test]
fn fair_product_search_reaches_empty_siblings_of_a_pending_component() {
    let mut ctx = Ctx::new_test();
    let cycle = pending_product_cycle(&mut ctx);
    let mut query = fairness_query();
    query.exploration_limit = 4;
    assert_eq!(ctx.empty_at_depth(&mut query, &cycle), Decision::Pending);
    assert!(query.products.is_empty());
    query.depth_cutoffs = 0;
    let pair = ctx.product(&cycle, &ctx.bottom());
    assert!(ctx.is_empty(&mut query, &pair));
    assert!(query.depth_cutoffs > 0);
    assert!(query.products.is_empty());
    assert!(query.arrows.is_empty());
    assert_eq!(query.depth, 0);
    assert_eq!(query.exploration_limit, 4);
}

#[test]
fn fair_union_search_reaches_later_clauses_and_kind_fields() {
    let mut ctx = Ctx::new_test();
    let cycle = pending_product_cycle(&mut ctx);
    let int = ctx.basic(Basic::Int);
    let base = ctx.product(&int, &int);
    let union = ctx.union(&cycle, &base);
    let unfolded = ctx.unfold_references(&union);
    let first = ctx.product(&cycle, &int);
    let mut paths = ctx.products.paths(unfolded.products);
    let normal = Ctx::product_clause(ctx.products.next_path(&mut paths).unwrap());
    assert_eq!(ctx.product_clause_type(&normal), first);
    let arrow = ctx.arrow(&int, &int);
    let mixed = ctx.union(&cycle, &arrow);
    for ty in [union, mixed] {
        let mut query = fairness_query();
        assert!(!ctx.is_empty(&mut query, &ty));
        assert!(query.depth_cutoffs > 0);
        assert!(query.products.is_empty());
        assert!(query.arrows.is_empty());
        assert_eq!(query.depth, 0);
    }
}

#[test]
fn fair_arrow_search_reaches_later_negative_arrows_and_phi_disjuncts() {
    let mut ctx = Ctx::new_test();
    let cycle = pending_product_cycle(&mut ctx);
    let int = ctx.basic(Basic::Int);
    let bottom = ctx.bottom();
    let top = ctx.top();
    let mut query = fairness_query();
    query.exploration_limit = 4;
    assert_eq!(
        ctx.arrow_phi(&mut query, cycle, bottom, &[]),
        Decision::Proven
    );
    assert!(query.depth_cutoffs > 0);
    query.depth_cutoffs = 0;
    assert_eq!(
        ctx.solve_arrow_constructors(
            &mut query,
            vec![(int, int)],
            vec![(cycle, top), (bottom, int)],
        ),
        Decision::Proven
    );
    assert!(query.depth_cutoffs > 0);
    assert!(query.products.is_empty());
    assert!(query.arrows.is_empty());
}

#[test]
fn fair_deepening_retries_pending_passes_without_deciding_them() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    for leaf in [ctx.bottom(), int] {
        let mut ty = leaf;
        for _ in 0..20 {
            ty = ctx.product(&ty, &int);
        }
        let mut query = fairness_query();
        query.exploration_limit = 4;
        assert_eq!(ctx.empty_at_depth(&mut query, &ty), Decision::Pending);
        assert_eq!(ctx.is_empty(&mut query, &ty), leaf == ctx.bottom());
        assert!(query.depth_cutoffs > 0);
        assert!(query.products.is_empty());
        assert!(query.arrows.is_empty());
        assert_eq!(query.depth, 0);
    }
}

#[test]
fn pending_arrow_variable_branches_keep_the_original_unguarded_scope() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let bool_ = ctx.basic(Basic::Bool);
    let alpha = ctx.var(Var::Bound(0));
    let positive = ctx.arrow(&int, &int);
    let negative = ctx.arrow(&int, &bool_);
    let subject = ctx.intersect(&positive, &alpha);
    let subject = ctx.diff(&subject, &negative);
    let mut paths = ctx.arrows.paths(subject.arrows);
    let normal = Ctx::arrow_clause(ctx.arrows.next_path(&mut paths).unwrap());
    let ancestor = ctx.arrow_clause_type(&normal);
    let mut query = Query::new();
    query.depth = 1;
    query.exploration_limit = 1;
    query
        .arrows
        .push(assumption(&mut ctx, ClauseKind::Arrow, ancestor, 1));
    assert!(!query.assumes_arrow_empty(&mut ctx, &ancestor));
    let before = ctx.basics.node_count();
    assert_eq!(
        ctx.arrow_normal_form_is_empty(
            &mut query,
            normal.positive_constructors,
            normal.negative_constructors,
            normal.positive_variables,
        ),
        Decision::Pending
    );
    // Both plain and subtracted transformations ran (two fresh variables
    // each), even though neither may descend within this pass's allowance.
    assert!(ctx.basics.node_count() >= before + 4);
    assert_eq!(query.depth, 1);
    assert!(query.products.is_empty());
    assert_eq!(query.arrows.len(), 1);
    assert_eq!(query.arrows[0].clause, ancestor);
    assert!(query.containment.is_empty());
}

#[test]
fn pending_containment_is_not_cached_as_false_or_used_as_an_assumption() {
    for kind in [ClauseKind::Product, ClauseKind::Arrow, ClauseKind::Record] {
        let mut ctx = Ctx::new_test();
        let constructor = constructor(kind);
        let int = ctx.basic(Basic::Int);
        let bool_ = ctx.basic(Basic::Bool);
        let alpha = ctx.var(Var::Bound(0));
        let ancestor = constructor(&mut ctx, &int, &alpha);
        let yes = constructor(&mut ctx, &int, &int);
        let no = constructor(&mut ctx, &bool_, &int);
        let mut query = Query::new();
        match kind {
            ClauseKind::Product => &mut query.products,
            ClauseKind::Arrow => &mut query.arrows,
            ClauseKind::Record => &mut query.records,
        }
        .push(assumption(&mut ctx, kind, ancestor, 0));
        query.depth = 1;
        query.matching_steps = 0;
        for current in [yes, no] {
            assert!(!query.assumes_empty(&mut ctx, &current, kind));
            assert!(!query.containment.contains_key(&(current, ancestor)));
        }
        query.matching_steps = 1_024;
        assert!(query.assumes_empty(&mut ctx, &yes, kind));
        assert!(!query.assumes_empty(&mut ctx, &no, kind));
        assert_eq!(query.containment.get(&(yes, ancestor)), Some(&true));
        assert_eq!(query.containment.get(&(no, ancestor)), Some(&false));
        query.matching_steps = 0;
        assert!(query.assumes_empty(&mut ctx, &yes, kind));
    }
}

#[test]
fn containment_cache_reuses_both_outcomes_before_freshening() {
    for kind in [ClauseKind::Product, ClauseKind::Arrow, ClauseKind::Record] {
        let mut ctx = Ctx::new_test();
        let constructor = constructor(kind);
        let int = ctx.basic(Basic::Int);
        let str_ = ctx.basic(Basic::Str);
        let alpha = ctx.var(Var::Bound(0));
        let ancestor = constructor(&mut ctx, &int, &alpha);
        let compatible = constructor(&mut ctx, &int, &int);
        let incompatible = constructor(&mut ctx, &str_, &int);
        let mut query = Query::new();
        let ancestors = match kind {
            ClauseKind::Product => &mut query.products,
            ClauseKind::Arrow => &mut query.arrows,
            ClauseKind::Record => &mut query.records,
        };
        ancestors.push(assumption(&mut ctx, kind, ancestor, 0));
        query.depth = 1;
        for (current, expected) in [(compatible, true), (incompatible, false)] {
            let before = node_counts(&ctx);
            assert_eq!(query.assumes_empty(&mut ctx, &current, kind), expected);
            // A miss must freshen the ancestor's non-free variable, which
            // allocates new nodes. A hit must not even do that preparation.
            let after = node_counts(&ctx);
            assert_ne!(after, before);
            assert_eq!(query.containment.get(&(current, ancestor)), Some(&expected));
            assert_eq!(query.assumes_empty(&mut ctx, &current, kind), expected);
            assert_eq!(node_counts(&ctx), after);
        }
        assert_eq!(query.containment.len(), 2);
    }
}

#[test]
fn cached_containment_still_requires_an_active_guarded_same_kind_ancestor() {
    for kind in [ClauseKind::Product, ClauseKind::Arrow, ClauseKind::Record] {
        let mut ctx = Ctx::new_test();
        let constructor = constructor(kind);
        let int = ctx.basic(Basic::Int);
        let alpha = ctx.var(Var::Free(0));
        let ancestor = constructor(&mut ctx, &int, &alpha);
        let current = constructor(&mut ctx, &int, &int);
        let mut query = Query::new();
        match kind {
            ClauseKind::Product => &mut query.products,
            ClauseKind::Arrow => &mut query.arrows,
            ClauseKind::Record => &mut query.records,
        }
        .push(assumption(&mut ctx, kind, ancestor, 0));
        // An unguarded ancestor must not even populate the cache.
        assert!(!query.assumes_empty(&mut ctx, &current, kind));
        assert!(query.containment.is_empty());
        query.depth = 1;
        assert!(query.assumes_empty(&mut ctx, &current, kind));
        let after = node_counts(&ctx);
        let assumption = match kind {
            ClauseKind::Product => query.products.pop().unwrap(),
            ClauseKind::Arrow => query.arrows.pop().unwrap(),
            ClauseKind::Record => query.records.pop().unwrap(),
        };
        assert!(!query.assumes_empty(&mut ctx, &current, kind));
        // Even a cached true is not an unconditional emptiness proof.
        assert!(!ctx.is_empty(&mut query, &current));
        let other_kind = match kind {
            ClauseKind::Product => ClauseKind::Arrow,
            ClauseKind::Arrow => ClauseKind::Product,
            ClauseKind::Record => ClauseKind::Product,
        };
        match kind {
            ClauseKind::Product => &mut query.products,
            ClauseKind::Arrow => &mut query.arrows,
            ClauseKind::Record => &mut query.records,
        }
        .push(assumption);
        assert!(!query.assumes_empty(&mut ctx, &current, other_kind));
        query.depth = 0;
        assert!(!query.assumes_empty(&mut ctx, &current, kind));
        query.depth = 1;
        // A sibling may reuse the independent result once the same ancestor
        // is active and guarded again, without freshening or solving.
        assert!(query.assumes_empty(&mut ctx, &current, kind));
        assert_eq!(node_counts(&ctx), after);
        assert_eq!(query.containment.len(), 1);
    }
}

#[test]
fn containment_cache_keys_preserve_direction_and_protected_variables() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    for variable in [Var::Free(0), Var::Bound(0)] {
        let alpha = ctx.var(variable);
        let narrow = ctx.product(&int, &int);
        let wide = ctx.product(&alpha, &int);
        let mut query = Query::new();
        query.depth = 1;
        query
            .products
            .push(assumption(&mut ctx, ClauseKind::Product, wide, 0));
        assert!(query.assumes_product_empty(&mut ctx, &narrow));
        query.products.pop();
        query
            .products
            .push(assumption(&mut ctx, ClauseKind::Product, narrow, 0));
        // The current alpha is protected, not another unknown that may be
        // set to bottom; reversing the ordered key must not reuse true.
        assert!(!query.assumes_product_empty(&mut ctx, &wide));
        assert!(!query.assumes_product_empty(&mut ctx, &wide));
        assert_eq!(query.containment.get(&(narrow, wide)), Some(&true));
        assert_eq!(query.containment.get(&(wide, narrow)), Some(&false));
        // Same original names on both sides must still be renamed apart.
        let repeated = ctx.product(&alpha, &alpha);
        let arbitrary_second = ctx.product(&alpha, &ctx.top());
        query.products.pop();
        query
            .products
            .push(assumption(&mut ctx, ClauseKind::Product, repeated, 0));
        assert!(query.assumes_product_empty(&mut ctx, &arbitrary_second));
        assert!(query.assumes_product_empty(&mut ctx, &arbitrary_second));
    }
}

#[test]
fn containment_cache_is_discarded_between_queries_with_changed_definitions() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let reference = ctx.reference(def.clone(), vec![]);
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let current = ctx.product(&reference, &int);
    let ancestor = ctx.product(&int, &int);
    for (body, expected) in [(int, true), (str_, false), (int, true)] {
        ctx.define(def.clone(), vec![], body);
        let mut query = Query::new();
        assert!(query.containment.is_empty());
        query.depth = 1;
        query
            .products
            .push(assumption(&mut ctx, ClauseKind::Product, ancestor, 0));
        assert_eq!(query.assumes_product_empty(&mut ctx, &current), expected);
        assert_eq!(query.containment.get(&(current, ancestor)), Some(&expected));
        assert_eq!(ctx.is_subtype(&current, &ancestor), expected);
    }
}

#[test]
fn product_assumptions_require_a_constructor_descent_even_for_exact_matches() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let pair = ctx.product(&int, &int);
    let mut universe = ctx.bottom();
    universe.products = ctx.products.top();
    let mut query = Query::new();
    query
        .products
        .push(assumption(&mut ctx, ClauseKind::Product, universe, 0));
    assert!(!query.assumes_product_empty(&mut ctx, &universe));
    assert!(!query.assumes_product_empty(&mut ctx, &pair));
    query.depth = 1;
    assert!(query.assumes_product_empty(&mut ctx, &universe));
    assert!(query.containment.is_empty()); // Exact ancestors bypass the solver/cache.
    assert!(query.assumes_product_empty(&mut ctx, &pair));
    query.products.pop();
    assert!(!query.assumes_product_empty(&mut ctx, &pair));
    assert!(!Query::new().assumes_product_empty(&mut ctx, &pair));
}

#[test]
fn reconstructed_product_clauses_keep_all_literals_and_only_the_product_kind() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(0));
    let gamma = ctx.var(Var::Free(1));
    let int = ctx.basic(Basic::Int);
    let bool_ = ctx.basic(Basic::Bool);
    let positive = ctx.product(&int, &beta);
    let negative = ctx.product(&ctx.top(), &bool_);
    let ty = ctx.intersect(&alpha, &positive);
    let ty = ctx.diff(&ty, &negative);
    let ty = ctx.diff(&ty, &gamma);
    let mut paths = ctx.products.paths(ty.products);
    let clause = Ctx::product_clause(ctx.products.next_path(&mut paths).unwrap());
    assert!(ctx.products.next_path(&mut paths).is_none());
    let reconstructed = ctx.product_clause_type(&clause);
    assert_eq!(reconstructed, ty);
    assert_eq!(reconstructed.basics, ctx.basics.bottom());
    assert_eq!(reconstructed.arrows, ctx.arrows.bottom());
    assert_eq!(clause.positive_variables, vec![Var::Free(0)]);
    assert_eq!(clause.negative_variables, vec![Var::Free(1)]);
    let requirements = ctx.clause_requirements(ClauseKind::Product, &clause);
    let mut universe = ctx.bottom();
    universe.products = ctx.products.top();
    let not_negative = ctx.not(&negative);
    let not_gamma = ctx.not(&gamma);
    assert_eq!(
        requirements,
        vec![universe, positive, not_negative, alpha, not_gamma]
    );
    let recombined = requirements
        .iter()
        .fold(ctx.top(), |ty, requirement| ctx.intersect(&ty, requirement));
    assert_eq!(recombined, reconstructed);
}

#[test]
fn arrow_assumptions_require_a_constructor_descent_even_for_exact_matches() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let arrow = ctx.arrow(&int, &int);
    let mut universe = ctx.bottom();
    universe.arrows = ctx.arrows.top();
    let mut query = Query::new();
    query
        .arrows
        .push(assumption(&mut ctx, ClauseKind::Arrow, universe, 0));
    assert!(!query.assumes_arrow_empty(&mut ctx, &universe));
    assert!(!query.assumes_arrow_empty(&mut ctx, &arrow));
    query.depth = 1;
    assert!(query.assumes_arrow_empty(&mut ctx, &universe));
    assert!(query.containment.is_empty());
    assert!(query.assumes_arrow_empty(&mut ctx, &arrow));
    // An arrow assumption must not enter the product lookup, and vice versa.
    assert!(!query.assumes_product_empty(&mut ctx, &arrow));
    let assumption = query.arrows.pop().unwrap();
    query.products.push(assumption);
    assert!(!query.assumes_arrow_empty(&mut ctx, &arrow));
    assert!(!Query::new().assumes_arrow_empty(&mut ctx, &arrow));
}

#[test]
fn reconstructed_arrow_clauses_keep_all_literals_and_only_the_arrow_kind() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(0));
    let gamma = ctx.var(Var::Free(1));
    let int = ctx.basic(Basic::Int);
    let bool_ = ctx.basic(Basic::Bool);
    let positive = ctx.arrow(&int, &beta);
    let negative = ctx.arrow(&ctx.top(), &bool_);
    let ty = ctx.intersect(&alpha, &positive);
    let ty = ctx.diff(&ty, &negative);
    let ty = ctx.diff(&ty, &gamma);
    let mut paths = ctx.arrows.paths(ty.arrows);
    let clause = Ctx::arrow_clause(ctx.arrows.next_path(&mut paths).unwrap());
    assert!(ctx.arrows.next_path(&mut paths).is_none());
    let reconstructed = ctx.arrow_clause_type(&clause);
    assert_eq!(reconstructed, ty);
    assert_eq!(reconstructed.basics, ctx.basics.bottom());
    assert_eq!(reconstructed.products, ctx.products.bottom());
    assert_eq!(clause.positive_variables, vec![Var::Free(0)]);
    assert_eq!(clause.negative_variables, vec![Var::Free(1)]);
    let requirements = ctx.clause_requirements(ClauseKind::Arrow, &clause);
    let mut universe = ctx.bottom();
    universe.arrows = ctx.arrows.top();
    let not_negative = ctx.not(&negative);
    let not_gamma = ctx.not(&gamma);
    assert_eq!(
        requirements,
        vec![universe, positive, not_negative, alpha, not_gamma]
    );
    let recombined = requirements
        .iter()
        .fold(ctx.top(), |ty, requirement| ctx.intersect(&ty, requirement));
    assert_eq!(recombined, reconstructed);
}

#[test]
fn factored_requirements_reject_other_kinds_without_positive_constructors() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    for kind in [ClauseKind::Product, ClauseKind::Arrow, ClauseKind::Record] {
        let constructor = constructor(kind);
        let negative = constructor(&mut ctx, &int, &int);
        let normal = SingleNormalForm {
            positive_constructors: vec![],
            negative_constructors: vec![(int, int)],
            positive_variables: vec![],
            negative_variables: vec![],
        };
        let ancestor = paired_clause_type(&mut ctx, kind, &normal);
        let requirements = paired_requirements(&mut ctx, kind, &normal);
        assert_eq!(requirements.len(), 2);
        // Dropping the kind restriction would incorrectly accept this basic
        // current type: a full complement contains all the other kinds.
        let complement = ctx.not(&negative);
        assert!(ctx.is_subtype(&int, &complement));
        assert!(!is_subtype_of_conjunction_instance(
            &mut ctx,
            &int,
            &ancestor,
            &requirements
        ));
    }
}

#[test]
fn ordered_requirements_skip_undefined_references_after_a_failed_constructor() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let undefined = ctx.reference(def, vec![]);
    let int = ctx.basic(Basic::Int);
    let alpha = ctx.var(Var::Bound(0));
    let nested = ctx.product(&alpha, &int);
    let normal = SingleNormalForm {
        positive_constructors: vec![(nested, int)],
        negative_constructors: vec![(undefined, alpha)],
        positive_variables: vec![],
        negative_variables: vec![],
    };
    let ancestor = ctx.product_clause_type(&normal);
    let before = node_counts(&ctx);
    let requirements = ctx.clause_requirements(ClauseKind::Product, &normal);
    // Creating literals does not inspect their components or expand BDDs.
    // Only the full complement of the negative literal may add nodes.
    let after = node_counts(&ctx);
    assert_eq!(before.0, after.0);
    assert_eq!(before.2, after.2);
    let current = ctx.product(&int, &int);
    assert!(!is_subtype_of_conjunction_instance(
        &mut ctx,
        &current,
        &ancestor,
        &requirements
    ));
}

#[test]
fn factoring_does_not_materialize_nested_lazy_unions() {
    let mut ctx = Ctx::new_test();
    let mut union = ctx.bottom();
    for index in 0..64 {
        let variable = ctx.var(Var::Free(index));
        union = ctx.union(&union, &variable);
    }
    let int = ctx.basic(Basic::Int);
    let normal = SingleNormalForm {
        positive_constructors: vec![(union, int)],
        negative_constructors: vec![],
        positive_variables: vec![],
        negative_variables: vec![],
    };
    for kind in [ClauseKind::Product, ClauseKind::Arrow, ClauseKind::Record] {
        let ancestor = paired_clause_type(&mut ctx, kind, &normal);
        let before = node_counts(&ctx);
        let requirements = paired_requirements(&mut ctx, kind, &normal);
        assert_eq!(requirements.len(), 2);
        assert_eq!(requirements[1], ancestor);
        assert_eq!(node_counts(&ctx), before);
    }
}

#[test]
fn arrow_scopes_are_restored_after_both_variable_branches_and_sibling_paths() {
    let mut ctx = Ctx::new_test();
    let (left, right) = recursive_arrow_codomains(&mut ctx);
    let difference = ctx.diff(&left, &right);
    let mut query = Query::new();
    query.depth_limit = Some(16);
    query.suppress_depth_trace = true;
    for variable in [Var::Free(0), Var::Bound(0)] {
        let alpha = ctx.var(variable.clone());
        let subject = ctx.intersect(&difference, &alpha);
        let unfolded = ctx.unfold_references(&subject);
        let mut paths = ctx.arrows.paths(unfolded.arrows);
        let clause = Ctx::arrow_clause(ctx.arrows.next_path(&mut paths).unwrap());
        let ty = ctx.arrow_clause_type(&clause);
        // Keep the real parent at the same depth as its Step 5 expansion:
        // neither branch may use it until a constructor is decomposed.
        query.depth = 1;
        query.arrows.push(ClauseAssumption {
            clause: ty,
            instance: ty,
            requirements: ctx.clause_requirements(ClauseKind::Arrow, &clause),
            depth: 1,
        });
        let prepared = ctx.prepare_structured_path(&mut query, clause);
        assert_eq!(prepared.positive_variables, vec![variable.clone()]);
        for branch in [ArrowBranch::Plain, ArrowBranch::Subtracted] {
            let form = ctx.eliminate_positive_arrow_variable(
                &mut query,
                &prepared.positive_constructors,
                &prepared.negative_constructors,
                &variable,
                branch,
            );
            assert!(
                ctx.solve_arrow_constructors(
                    &mut query,
                    form.positive_constructors,
                    form.negative_constructors,
                )
                .expect_decided()
            );
            assert_eq!(query.arrows.len(), 1);
            assert_eq!(query.arrows[0].clause, ty);
            assert_eq!(query.depth, 1);
            assert!(query.products.is_empty());
        }
        query.arrows.pop();
        query.depth = 0;
        assert!(ctx.is_empty(&mut query, &subject));
        assert!(query.arrows.is_empty());
        assert!(query.products.is_empty());
        let int = ctx.basic(Basic::Int);
        let inhabited = ctx.arrow(&int, &int);
        let inhabited = ctx.intersect(&inhabited, &alpha);
        let union = ctx.union(&subject, &inhabited);
        assert!(!ctx.is_empty(&mut query, &union));
        assert!(query.arrows.is_empty());
        assert!(query.products.is_empty());
        assert!(!ctx.is_empty(&mut query, &inhabited));
        assert!(query.arrows.is_empty());
    }
}

#[test]
fn arrow_proofs_depending_on_failed_ancestors_are_not_cached() {
    let mut ctx = Ctx::new_test();
    let l_def = ctx.new_def_id();
    let r_def = ctx.new_def_id();
    let l = ctx.reference(l_def.clone(), vec![]);
    let r = ctx.reference(r_def.clone(), vec![]);
    let int = ctx.basic(Basic::Int);
    // L = (Int -> L) | (Int -> Int); R = Int -> R.
    // The recursive clause closes under an active arrow assumption, but
    // the later Int -> Int clause makes L <= R fail. No conditional proof
    // may survive into a sibling or later query.
    let dependent_left = ctx.arrow(&int, &l);
    let base = ctx.arrow(&int, &int);
    let l_body = ctx.union(&dependent_left, &base);
    let dependent_right = ctx.arrow(&int, &r);
    ctx.define(l_def, vec![], l_body);
    ctx.define(r_def, vec![], dependent_right);
    assert_subtype_with_guard(&mut ctx, &l, &r, false);
    assert_subtype_with_guard(&mut ctx, &dependent_left, &dependent_right, false);
    let mut query = Query::new();
    query.depth_limit = Some(16);
    query.suppress_depth_trace = true;
    for (left, right) in [(l, r), (dependent_left, dependent_right), (l, r)] {
        let difference = ctx.diff(&left, &right);
        assert!(!ctx.is_empty(&mut query, &difference));
        assert!(query.arrows.is_empty());
        assert!(query.products.is_empty());
        assert_eq!(query.depth, 0);
    }
}

#[test]
fn recursive_arrow_aliases_do_not_leak_assumptions_across_public_queries() {
    let mut ctx = Ctx::new_test();
    let (left, right) = recursive_arrow_codomains(&mut ctx);
    let alias_def = ctx.new_def_id();
    let alias = ctx.reference(alias_def.clone(), vec![]);
    ctx.define(alias_def.clone(), vec![], left);
    assert_subtype_with_guard(&mut ctx, &alias, &right, true);
    let int = ctx.basic(Basic::Int);
    let inhabited = ctx.arrow(&int, &int);
    ctx.define(alias_def, vec![], inhabited);
    assert_subtype_with_guard(&mut ctx, &alias, &right, false);
    assert!(!ctx.is_subtype(&alias, &right));
}

#[test]
fn mutual_arrow_recursion_reaches_its_finite_counterexample() {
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
    // R = Int -> S; S = Int -> R. The base in M makes L <= R false.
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
    assert_subtype_with_guard(&mut context, &l, &r, false);
    assert!(!context.is_subtype(&l, &r));
}

#[test]
fn product_intersection_slow_seed_case_is_componentwise() {
    let mut ctx = Ctx::new_test();
    // Case 883 from property-test seed 12360164371361046317.
    let alpha = ctx.var(Var::Free(0));
    let bool_ = ctx.basic(Basic::Bool);
    let alpha_or_bool = ctx.union(&alpha, &bool_);
    let delta = ctx.var(Var::Free(3));
    let not_delta = ctx.not(&delta);
    let s1 = ctx.union(&alpha_or_bool, &not_delta);
    let int = ctx.basic(Basic::Int);
    let beta = ctx.var(Var::Free(1));
    let beta_or_delta = ctx.union(&beta, &delta);
    let t1 = ctx.product(&int, &beta_or_delta);
    let str_ = ctx.basic(Basic::Str);
    let domain = ctx.arrow(&bool_, &str_);
    let s2 = ctx.arrow(&domain, &ctx.bottom());
    let empty_pair = ctx.product(&delta, &ctx.bottom());
    let t2 = ctx.not(&empty_pair);
    let first = ctx.product(&s1, &t1);
    let second = ctx.product(&s2, &t2);
    let left = ctx.intersect(&first, &second);
    let both_s = ctx.intersect(&s1, &s2);
    let both_t = ctx.intersect(&t1, &t2);
    let right = ctx.product(&both_s, &both_t);
    assert!(ctx.is_subtype(&left, &right));
    assert!(ctx.is_subtype(&right, &left));
}

#[test]
fn product_intersection_repeated_containment_uses_original_seed_handles() {
    let mut ctx = Ctx::new_test();
    // Fresh case 556 of seed 5572990300151731535 (case 563 including saved
    // regressions). Preserve the generated input and construction order.
    let delta = ctx.var(Var::Free(3));
    let gamma = ctx.var(Var::Free(2));
    let beta = ctx.var(Var::Free(1));
    let gamma_or_beta = ctx.union(&gamma, &beta);
    let a = ctx.product(&delta, &gamma_or_beta);
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let excluded = ctx.product(&gamma, &str_);
    let b = ctx.not(&excluded);
    let t2 = ctx.intersect(&ctx.top(), &beta);
    let first = ctx.product(&a, &int);
    let second = ctx.product(&b, &t2);
    let left = ctx.intersect(&first, &second);
    let both_s = ctx.intersect(&a, &b);
    let both_t = ctx.intersect(&int, &t2);
    let right = ctx.product(&both_s, &both_t);
    assert!(ctx.is_subtype(&left, &right));
    let difference = ctx.diff(&right, &left);
    let mut query = Query::new();
    assert!(ctx.is_empty(&mut query, &difference));
    assert!(query.products.is_empty());
    assert!(query.arrows.is_empty());
    let positive = ctx.intersect(&first, &right);
    let ancestor = ctx.diff(&positive, &second);
    // The independent clause precheck can settle the inequality without
    // reaching this failed ancestor match. Exercise it directly to verify
    // that caching still uses original handles, not freshened instances.
    query
        .products
        .push(assumption(&mut ctx, ClauseKind::Product, ancestor, 0));
    query.depth = 1;
    assert!(!query.assumes_product_empty(&mut ctx, &both_s));
    assert_eq!(query.containment.get(&(both_s, ancestor)), Some(&false));
    let before = node_counts(&ctx);
    assert!(!query.assumes_product_empty(&mut ctx, &both_s));
    assert_eq!(node_counts(&ctx), before);
}

#[test]
fn product_scopes_are_restored_on_success_failure_and_sibling_alternatives() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let empty_def = ctx.new_def_id();
    let empty = ctx.reference(empty_def.clone(), vec![]);
    let empty_body = ctx.product(&empty, &int);
    ctx.define(empty_def, vec![], empty_body);
    let inhabited_def = ctx.new_def_id();
    let inhabited = ctx.reference(inhabited_def.clone(), vec![]);
    let recursive = ctx.product(&inhabited, &int);
    let base = ctx.product(&int, &int);
    let body = ctx.union(&recursive, &base);
    ctx.define(inhabited_def, vec![], body);
    let mut query = Query::new();
    query.depth_limit = Some(32);
    assert!(ctx.is_empty(&mut query, &empty));
    assert!(query.products.is_empty());
    assert!(!ctx.is_empty(&mut query, &inhabited));
    assert!(query.products.is_empty());
    // First component fails, second succeeds. Neither component's local
    // assumptions may remain after this OR alternative is finished.
    let pair = ctx.product(&inhabited, &empty);
    assert!(ctx.is_empty(&mut query, &pair));
    assert!(query.products.is_empty());
    assert!(!ctx.is_empty(&mut query, &inhabited));
    assert!(query.products.is_empty());
}

#[test]
fn descendant_proofs_depending_on_failed_ancestors_are_not_cached() {
    let mut ctx = Ctx::new_test();
    let a_def = ctx.new_def_id();
    let b_def = ctx.new_def_id();
    let a = ctx.reference(a_def.clone(), vec![]);
    let b = ctx.reference(b_def.clone(), vec![]);
    let int = ctx.basic(Basic::Int);
    // A = B x Int; B = (A x Int) | (Int x Int). Both are inhabited.
    // A x Int can close while A is assumed empty, but that conditional
    // result must not survive A's eventual failure.
    let a_body = ctx.product(&b, &int);
    let dependent = ctx.product(&a, &int);
    let base = ctx.product(&int, &int);
    let b_body = ctx.union(&dependent, &base);
    ctx.define(a_def, vec![], a_body);
    ctx.define(b_def, vec![], b_body);
    let mut query = Query::new();
    query.depth_limit = Some(32);
    assert!(!ctx.is_empty(&mut query, &a));
    assert!(query.products.is_empty());
    assert!(!ctx.is_empty(&mut query, &dependent));
    assert!(query.products.is_empty());
    let subject = ctx.product(&a, &dependent);
    let bottom = ctx.bottom();
    assert!(!ctx.is_subtype(&subject, &bottom));
}

#[test]
fn recursive_alias_chains_expose_constructors_without_adding_assumption_depth() {
    let mut ctx = Ctx::new_test();
    let alias_def = ctx.new_def_id();
    let recursive_def = ctx.new_def_id();
    let alias = ctx.reference(alias_def.clone(), vec![]);
    let recursive = ctx.reference(recursive_def.clone(), vec![]);
    let int = ctx.basic(Basic::Int);
    let body = ctx.product(&alias, &int);
    ctx.define(alias_def, vec![], recursive);
    ctx.define(recursive_def.clone(), vec![], body);
    let bottom = ctx.bottom();
    assert!(ctx.is_subtype(&alias, &bottom));
    // A later public query must not reuse assumptions from the previous
    // query, including after the consumer changes a definition.
    let inhabited = ctx.product(&int, &int);
    ctx.define(recursive_def, vec![], inhabited);
    assert!(!ctx.is_subtype(&alias, &bottom));
}

#[test]
fn reflexivity_on_each_shape() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let alpha = ctx.var(Var::Free(0));
    let pair = ctx.product(&int, &int);
    let fun = ctx.arrow(&int, &int);
    assert!(ctx.is_subtype(&int, &int));
    assert!(ctx.is_subtype(&alpha, &alpha));
    assert!(ctx.is_subtype(&pair, &pair));
    assert!(ctx.is_subtype(&fun, &fun));
}

#[test]
fn bottom_and_top_edge_laws() {
    let mut ctx = Ctx::new_test();
    let bottom = ctx.bottom();
    let top = ctx.top();
    let int = ctx.basic(Basic::Int);
    let alpha = ctx.var(Var::Free(0));
    let pair = ctx.product(&int, &int);
    assert!(ctx.is_subtype(&bottom, &int));
    assert!(ctx.is_subtype(&bottom, &alpha));
    assert!(ctx.is_subtype(&bottom, &top));
    assert!(ctx.is_subtype(&int, &top));
    assert!(ctx.is_subtype(&alpha, &top));
    assert!(ctx.is_subtype(&pair, &top));
}

#[test]
fn regrouped_union_of_three_basics() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let boolean = ctx.basic(Basic::Bool);
    let ab = ctx.union(&int, &string);
    let left = ctx.union(&ab, &boolean);
    let bc = ctx.union(&string, &boolean);
    let right = ctx.union(&int, &bc);
    assert!(ctx.is_subtype(&left, &right));
    assert!(ctx.is_subtype(&right, &left));
}

#[test]
fn an_intersection_with_its_complement_is_empty() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let alpha = ctx.var(Var::Free(0));
    let t = ctx.union(&int, &alpha);
    let not_t = ctx.not(&t);
    let both = ctx.intersect(&t, &not_t);
    assert!(ctx.is_subtype(&both, &ctx.bottom()));
}

#[test]
fn variables_follow_the_skeleton_rules() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Free(1));
    let either = ctx.union(&alpha, &beta);
    assert!(ctx.is_subtype(&alpha, &either));
    assert!(!ctx.is_subtype(&alpha, &beta));
}

#[test]
fn step_four_replaces_a_negative_variable_with_a_fresh_positive_variable() {
    let mut ctx = Ctx::new_test();
    let alpha = Var::Free(0);
    let gamma = Var::Free(1);
    let path = BddPath {
        positive: vec![BasicAtom::Basic(Basic::Int), BasicAtom::Var(gamma.clone())],
        negative: vec![BasicAtom::Basic(Basic::Str), BasicAtom::Var(alpha.clone())],
    };
    let prepared = ctx.prepare_basic_path(&mut Query::new(), path);
    let (positive, negative, variables) = prepared.into_parts();
    assert_eq!(positive, vec![Basic::Int]);
    assert_eq!(negative, vec![Basic::Str]);
    assert_eq!(variables[0], gamma);
    assert_ne!(variables[1], alpha);
    assert!(variables[1].is_free());
}

#[test]
fn step_four_replaces_each_negative_variable_independently() {
    let normal = SingleNormalForm::<(), _> {
        positive_constructors: vec![],
        negative_constructors: vec![],
        positive_variables: vec![],
        negative_variables: vec![Var::Free(0), Var::Bound(0)],
    };
    let mut ctx = Ctx::new_test();
    let (prepared, replacements) = ctx.eliminate_negative_variables(&mut Query::new(), normal);
    let (_, _, variables) = prepared.into_parts();
    assert_eq!(replacements[0].0, Var::Free(0));
    assert_eq!(replacements[1].0, Var::Bound(0));
    assert_eq!(
        variables,
        vec![replacements[0].1.clone(), replacements[1].1.clone()]
    );
    assert_ne!(replacements[0].1, replacements[1].1);
    assert!(replacements.iter().all(|(_, target)| target.is_free()));
}

#[test]
fn step_four_substitutes_positive_and_negative_product_components() {
    let mut ctx = Ctx::new_test();
    let alpha_var = Var::Free(10);
    let alpha = ctx.var(alpha_var.clone());
    let int = ctx.basic(Basic::Int);
    let path = BddPath {
        positive: vec![ProductAtom::Product(alpha, int)],
        negative: vec![
            ProductAtom::Product(int, alpha),
            ProductAtom::Var(alpha_var.clone()),
        ],
    };
    let prepared = ctx.prepare_structured_path(&mut Query::new(), Ctx::product_clause(path));
    let (positive, negative, variables) = prepared.into_parts();
    assert_eq!(variables.len(), 1);
    assert_ne!(variables[0], alpha_var);
    let beta = ctx.var(variables[0].clone());
    let not_beta = ctx.not(&beta);
    assert_structurally_equal(&mut ctx, &positive[0].0, &not_beta);
    assert_structurally_equal(&mut ctx, &positive[0].1, &int);
    assert_structurally_equal(&mut ctx, &negative[0].0, &int);
    assert_structurally_equal(&mut ctx, &negative[0].1, &not_beta);
}

#[test]
fn step_four_substitutes_multiple_negative_variables_simultaneously() {
    let mut ctx = Ctx::new_test();
    let alpha_var = Var::Free(20);
    let gamma_var = Var::Free(21);
    let alpha = ctx.var(alpha_var.clone());
    let gamma = ctx.var(gamma_var.clone());
    let path = BddPath {
        positive: vec![ProductAtom::Product(alpha, gamma)],
        negative: vec![ProductAtom::Var(alpha_var), ProductAtom::Var(gamma_var)],
    };
    let prepared = ctx.prepare_structured_path(&mut Query::new(), Ctx::product_clause(path));
    let (positive, _, variables) = prepared.into_parts();
    let beta = ctx.var(variables[0].clone());
    let delta = ctx.var(variables[1].clone());
    let not_beta = ctx.not(&beta);
    let not_delta = ctx.not(&delta);
    assert_structurally_equal(&mut ctx, &positive[0].0, &not_beta);
    assert_structurally_equal(&mut ctx, &positive[0].1, &not_delta);
}

#[test]
fn step_four_substitutes_positive_and_negative_arrow_components() {
    let mut ctx = Ctx::new_test();
    let alpha_var = Var::Bound(10);
    let alpha = ctx.var(alpha_var.clone());
    let int = ctx.basic(Basic::Int);
    let path = BddPath {
        positive: vec![ArrowAtom::Arrow(alpha, int)],
        negative: vec![
            ArrowAtom::Arrow(int, alpha),
            ArrowAtom::Var(alpha_var.clone()),
        ],
    };
    let prepared = ctx.prepare_structured_path(&mut Query::new(), Ctx::arrow_clause(path));
    let (positive, negative, variables) = prepared.into_parts();
    assert_eq!(variables.len(), 1);
    assert_ne!(variables[0], alpha_var);
    let beta = ctx.var(variables[0].clone());
    let not_beta = ctx.not(&beta);
    assert_structurally_equal(&mut ctx, &positive[0].0, &not_beta);
    assert_structurally_equal(&mut ctx, &positive[0].1, &int);
    assert_structurally_equal(&mut ctx, &negative[0].0, &int);
    assert_structurally_equal(&mut ctx, &negative[0].1, &not_beta);
}

#[test]
fn step_four_uses_fresh_variables_for_separate_paths() {
    let mut ctx = Ctx::new_test();
    let first = ctx.prepare_basic_path(
        &mut Query::new(),
        BddPath {
            positive: vec![],
            negative: vec![BasicAtom::Var(Var::Free(0))],
        },
    );
    let second = ctx.prepare_basic_path(
        &mut Query::new(),
        BddPath {
            positive: vec![],
            negative: vec![BasicAtom::Var(Var::Free(0))],
        },
    );
    assert_ne!(first.positive_variables[0], second.positive_variables[0]);
}

#[test]
fn step_five_drops_positive_basic_variables() {
    let mut ctx = Ctx::new_test();
    let path = BddPath {
        positive: vec![BasicAtom::Basic(Basic::Int), BasicAtom::Var(Var::Free(0))],
        negative: vec![BasicAtom::Basic(Basic::Str)],
    };
    let prepared = ctx.prepare_basic_path(&mut Query::new(), path);
    let form = Ctx::eliminate_positive_basic_variables(prepared);
    assert_eq!(form.positive_constructors, vec![Basic::Int]);
    assert_eq!(form.negative_constructors, vec![Basic::Str]);
}

#[test]
fn basic_conjunction_uses_type_semantics() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let bottom = ctx.bottom();

    // (Int ∧ Str ∧ α) is empty because Int and Str are disjoint.
    let both = ctx.intersect(&int, &string);
    let impossible = ctx.intersect(&both, &alpha);
    assert!(ctx.is_subtype(&impossible, &bottom));

    // (Int ∧ α) is not a subtype of Str.
    let int_and_alpha = ctx.intersect(&int, &alpha);
    assert!(!ctx.is_subtype(&int_and_alpha, &string));
}

#[test]
fn step_five_substitutes_positive_product_variables() {
    let mut ctx = Ctx::new_test();
    let alpha = Var::Free(30);
    let alpha_type = ctx.var(alpha.clone());
    let int = ctx.basic(Basic::Int);
    let path = BddPath {
        positive: vec![
            ProductAtom::Product(alpha_type, int),
            ProductAtom::Var(alpha.clone()),
        ],
        negative: vec![],
    };
    let prepared = ctx.prepare_structured_path(&mut Query::new(), Ctx::product_clause(path));
    assert_eq!(prepared.positive_variables, vec![alpha.clone()]);
    let form = ctx.eliminate_positive_product_variables(&mut Query::new(), prepared);
    assert_eq!(form.positive_constructors.len(), 2);
    assert!(form.negative_constructors.is_empty());

    let original = *form
        .positive_constructors
        .iter()
        .find(|(_, second)| ctx.free_vars(second).is_empty())
        .expect("substituted product");
    let fresh = *form
        .positive_constructors
        .iter()
        .find(|(_, second)| !ctx.free_vars(second).is_empty())
        .expect("fresh product");

    let fresh_type = ctx.product(&fresh.0, &fresh.1);
    let alpha_type = ctx.var(alpha);
    let expected = ctx.union(&fresh_type, &alpha_type);
    assert_structurally_equal(&mut ctx, &original.0, &expected);
    assert_structurally_equal(&mut ctx, &original.1, &int);
    assert_eq!(ctx.free_vars(&fresh.0).len(), 1);
    assert_eq!(ctx.free_vars(&fresh.1).len(), 1);
}

#[test]
fn step_five_produces_plain_and_subtracted_arrow_branches() {
    let mut ctx = Ctx::new_test();
    let alpha = Var::Free(40);
    let alpha_type = ctx.var(alpha.clone());
    let int = ctx.basic(Basic::Int);
    let path = BddPath {
        positive: vec![
            ArrowAtom::Arrow(alpha_type, int),
            ArrowAtom::Var(alpha.clone()),
        ],
        negative: vec![],
    };
    let prepared = ctx.prepare_structured_path(&mut Query::new(), Ctx::arrow_clause(path));
    assert_eq!(prepared.positive_variables, vec![alpha.clone()]);

    let plain = ctx.eliminate_positive_arrow_variable(
        &mut Query::new(),
        &prepared.positive_constructors,
        &prepared.negative_constructors,
        &alpha,
        ArrowBranch::Plain,
    );
    assert_eq!(plain.positive_constructors.len(), 2);
    assert!(plain.negative_constructors.is_empty());

    let subtracted = ctx.eliminate_positive_arrow_variable(
        &mut Query::new(),
        &prepared.positive_constructors,
        &prepared.negative_constructors,
        &alpha,
        ArrowBranch::Subtracted,
    );
    assert_eq!(subtracted.positive_constructors.len(), 2);
    let top = ctx.top();
    let bottom = ctx.bottom();
    assert_eq!(subtracted.negative_constructors, vec![(top, bottom)]);

    // With no negative arrows, the plain constructor conjunction is
    // inhabited, so the driver must reject emptiness.
    assert!(
        !ctx.arrow_normal_form_is_empty(
            &mut Query::new(),
            prepared.positive_constructors.clone(),
            prepared.negative_constructors.clone(),
            prepared.positive_variables.clone(),
        )
        .expect_decided()
    );
}

#[test]
fn intersect_all_starts_at_top() {
    let mut ctx = Ctx::new_test();
    let top = ctx.top();

    let empty = ctx.intersect_all(std::iter::empty::<Dnfs>());
    assert_structurally_equal(&mut ctx, &empty, &top);

    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let both = ctx.intersect_all([int, string]);
    let expected = ctx.intersect(&int, &string);
    assert_structurally_equal(&mut ctx, &both, &expected);
}

#[test]
fn union_all_starts_at_bottom() {
    let mut ctx = Ctx::new_test();
    let bottom = ctx.bottom();

    let empty = ctx.union_all(std::iter::empty::<Dnfs>());
    assert_structurally_equal(&mut ctx, &empty, &bottom);

    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let either = ctx.union_all([int, string]);
    let expected = ctx.union(&int, &string);
    assert_structurally_equal(&mut ctx, &either, &expected);
}

#[test]
fn product_solver_rejects_the_product_universe() {
    let mut ctx = Ctx::new_test();
    assert!(
        !ctx.solve_product_constructors(&mut Query::new(), vec![], vec![])
            .expect_decided()
    );
}

#[test]
fn product_solver_accepts_an_empty_first_component() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let bottom = ctx.bottom();
    assert!(
        ctx.solve_product_constructors(&mut Query::new(), vec![(bottom, int)], vec![],)
            .expect_decided()
    );
}

#[test]
fn product_solver_accepts_a_covered_pair() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let boolean = ctx.basic(Basic::Bool);
    assert!(
        ctx.solve_product_constructors(
            &mut Query::new(),
            vec![(int, boolean)],
            vec![(int, boolean)],
        )
        .expect_decided()
    );
}

#[test]
fn product_solver_rejects_a_partially_covering_negative() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let boolean = ctx.basic(Basic::Bool);
    // (int, bool) ∖ (int, int) leaves (int, bool): the second component
    // escapes the negative.
    assert!(
        !ctx.solve_product_constructors(&mut Query::new(), vec![(int, boolean)], vec![(int, int)],)
            .expect_decided()
    );
}

#[test]
fn product_solver_uses_the_second_component_disjunct() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let boolean = ctx.basic(Basic::Bool);
    let int_or_string = ctx.union(&int, &string);
    // (int|str, bool) is covered by (int, bool) | (str, bool) even though
    // neither negative covers it on its own.
    assert!(
        ctx.solve_product_constructors(
            &mut Query::new(),
            vec![(int_or_string, boolean)],
            vec![(int, boolean), (string, boolean)],
        )
        .expect_decided()
    );
}

#[test]
fn product_solver_checks_every_partition() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let int_or_string = ctx.union(&int, &string);
    // (int|str, int|str) ∖ ((int,int) | (str,str)) is nonempty: the pair
    // (int, str) is in neither negative. Both extreme partitions succeed,
    // so the middle partitions must be checked.
    assert!(
        !ctx.solve_product_constructors(
            &mut Query::new(),
            vec![(int_or_string, int_or_string)],
            vec![(int, int), (string, string)],
        )
        .expect_decided()
    );
}

#[test]
fn arrow_solver_rejects_the_arrow_universe() {
    let mut ctx = Ctx::new_test();
    assert!(
        !ctx.solve_arrow_constructors(&mut Query::new(), vec![], vec![])
            .expect_decided()
    );
}

#[test]
fn arrow_solver_accepts_an_empty_negative_domain() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let bottom = ctx.bottom();
    // (⊥ → Int) is the whole arrow universe, so its complement is empty.
    assert!(
        ctx.solve_arrow_constructors(&mut Query::new(), vec![], vec![(bottom, int)],)
            .expect_decided()
    );
}

#[test]
fn arrow_solver_accepts_a_covariant_codomain() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let int_or_string = ctx.union(&int, &string);
    assert!(
        ctx.solve_arrow_constructors(
            &mut Query::new(),
            vec![(int, int)],
            vec![(int, int_or_string)],
        )
        .expect_decided()
    );
}

#[test]
fn arrow_solver_accepts_a_contravariant_domain() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let int_or_string = ctx.union(&int, &string);
    assert!(
        ctx.solve_arrow_constructors(
            &mut Query::new(),
            vec![(int_or_string, int)],
            vec![(int, int)],
        )
        .expect_decided()
    );
}

#[test]
fn arrow_solver_rejects_a_wider_negative_domain() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let int_or_string = ctx.union(&int, &string);
    assert!(
        !ctx.solve_arrow_constructors(
            &mut Query::new(),
            vec![(int, int)],
            vec![(int_or_string, int)],
        )
        .expect_decided()
    );
}

#[test]
fn arrow_solver_rejects_a_narrower_negative_codomain() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let int_or_string = ctx.union(&int, &string);
    assert!(
        !ctx.solve_arrow_constructors(
            &mut Query::new(),
            vec![(int, int_or_string)],
            vec![(int, int)],
        )
        .expect_decided()
    );
}

#[test]
fn arrow_solver_requires_the_domain_covering_check() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let boolean = ctx.basic(Basic::Bool);
    let top = ctx.top();
    let int_or_string = ctx.union(&int, &string);
    // (Int → Bool) is not below ((Int|Str) → ⊤): the negative domain is not
    // covered. Without the separate covering check, Φ⁰ would accept because
    // ¬⊤ is empty.
    assert!(
        !ctx.solve_arrow_constructors(
            &mut Query::new(),
            vec![(int, boolean)],
            vec![(int_or_string, top)],
        )
        .expect_decided()
    );
}

#[test]
fn arrow_solver_distributes_over_a_union_domain() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let boolean = ctx.basic(Basic::Bool);
    let int_or_string = ctx.union(&int, &string);
    // (Int → Bool) ∧ (Str → Bool) is below (Int|Str) → Bool.
    assert!(
        ctx.solve_arrow_constructors(
            &mut Query::new(),
            vec![(int, boolean), (string, boolean)],
            vec![(int_or_string, boolean)],
        )
        .expect_decided()
    );
}

#[test]
fn product_empty_component_is_empty() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let bottom = ctx.bottom();
    let empty_first = ctx.product(&bottom, &int);
    let empty_second = ctx.product(&int, &bottom);
    assert!(ctx.is_subtype(&empty_first, &bottom));
    assert!(ctx.is_subtype(&empty_second, &bottom));
}

#[test]
fn product_component_variance() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let boolean = ctx.basic(Basic::Bool);
    let top = ctx.top();
    let int_or_bool = ctx.union(&int, &boolean);
    let subject = ctx.product(&int, &string);
    let wider = ctx.product(&int_or_bool, &top);
    assert!(ctx.is_subtype(&subject, &wider));
    assert!(!ctx.is_subtype(&wider, &subject));
}

#[test]
fn product_pair_is_not_covered_by_a_disjoint_pair() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let boolean = ctx.basic(Basic::Bool);
    let subject = ctx.product(&int, &string);
    let other = ctx.product(&int, &boolean);
    assert!(!ctx.is_subtype(&subject, &other));
}

#[test]
fn product_pair_covered_by_a_union_of_pairs() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let boolean = ctx.basic(Basic::Bool);
    let int_or_string = ctx.union(&int, &string);
    let subject = ctx.product(&int_or_string, &boolean);
    let left = ctx.product(&int, &boolean);
    let right = ctx.product(&string, &boolean);
    let either = ctx.union(&left, &right);
    assert!(ctx.is_subtype(&subject, &either));
}

#[test]
fn product_elimination_uses_the_disjunctive_substitution() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(200));
    let int = ctx.basic(Basic::Int);
    let top = ctx.top();
    // `(α × Int) ∧ α` is not below `(1 × 1) × Int`: the nested occurrence
    // of α must become `(γ1 × γ2) ∨ α`, not just `γ1 × γ2`.
    let nested = ctx.product(&alpha, &int);
    let subject = ctx.intersect(&nested, &alpha);
    let top_pair = ctx.product(&top, &top);
    let target = ctx.product(&top_pair, &int);
    assert!(!ctx.is_subtype(&subject, &target));
}

#[test]
fn product_distributes_over_a_union_with_variables() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(201));
    let beta = ctx.var(Var::Free(202));
    let gamma = ctx.var(Var::Free(203));
    let alpha_or_beta = ctx.union(&alpha, &beta);
    let left = ctx.product(&alpha_or_beta, &gamma);
    let alpha_gamma = ctx.product(&alpha, &gamma);
    let beta_gamma = ctx.product(&beta, &gamma);
    let right = ctx.union(&alpha_gamma, &beta_gamma);
    assert!(ctx.is_subtype(&left, &right));
    assert!(ctx.is_subtype(&right, &left));
}

#[test]
fn arrow_extremes() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(210));
    let beta = ctx.var(Var::Free(211));
    let top = ctx.top();
    let bottom = ctx.bottom();
    let diverging = ctx.arrow(&top, &bottom); // 1 → 0
    let every_function = ctx.arrow(&bottom, &top); // 0 → 1
    let open = ctx.arrow(&alpha, &beta);
    assert!(ctx.is_subtype(&diverging, &open));
    assert!(ctx.is_subtype(&open, &every_function));
}

#[test]
fn arrow_variance() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let int_or_string = ctx.union(&int, &string);
    let wide_domain = ctx.arrow(&int_or_string, &int);
    let narrow_domain = ctx.arrow(&int, &int);
    let wide_codomain = ctx.arrow(&int, &int_or_string);
    // Contravariant in the domain, covariant in the codomain.
    assert!(ctx.is_subtype(&wide_domain, &narrow_domain));
    assert!(!ctx.is_subtype(&narrow_domain, &wide_domain));
    assert!(ctx.is_subtype(&narrow_domain, &wide_codomain));
    assert!(!ctx.is_subtype(&wide_codomain, &narrow_domain));
}

#[test]
fn arrow_intersection_distributes_over_a_union_domain() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let boolean = ctx.basic(Basic::Bool);
    let int_or_string = ctx.union(&int, &string);
    let int_bool = ctx.arrow(&int, &boolean);
    let string_bool = ctx.arrow(&string, &boolean);
    let both = ctx.intersect(&int_bool, &string_bool);
    let target = ctx.arrow(&int_or_string, &boolean);
    assert!(ctx.is_subtype(&both, &target));
}

#[test]
fn arrow_union_domain_law_with_variables() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(220));
    let beta = ctx.var(Var::Free(221));
    let gamma = ctx.var(Var::Free(222));
    let alpha_or_beta = ctx.union(&alpha, &beta);
    let alpha_gamma = ctx.arrow(&alpha, &gamma);
    let beta_gamma = ctx.arrow(&beta, &gamma);
    let left = ctx.intersect(&alpha_gamma, &beta_gamma);
    let right = ctx.arrow(&alpha_or_beta, &gamma);
    assert!(ctx.is_subtype(&left, &right));
    assert!(ctx.is_subtype(&right, &left));
}

#[test]
fn arrow_gesbert_counterexample() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(230));
    let beta = ctx.var(Var::Free(231));
    let top = ctx.top();
    let bottom = ctx.bottom();
    // `((α → β) ∧ α) ≤ ((1 → 0) → β)` does not hold. Proving it would
    // require skipping the `\ (1 → 0)` branch of Step 5.
    let function = ctx.arrow(&alpha, &beta);
    let subject = ctx.intersect(&function, &alpha);
    let diverging = ctx.arrow(&top, &bottom);
    let target = ctx.arrow(&diverging, &beta);
    assert!(!ctx.is_subtype(&subject, &target));
}

#[test]
fn semantic_equality_beyond_structural_equality() {
    let mut ctx = Ctx::new_test();
    let top = ctx.top();
    let bottom = ctx.bottom();
    // `(⊥ × ⊤)` is empty, so it is semantically equal to `⊥` even though
    // `structurally_equal` rejects the pair.
    let empty_product = ctx.product(&bottom, &top);
    assert!(!structurally_equal(&mut ctx, &empty_product, &bottom));
    assert!(ctx.is_subtype(&empty_product, &bottom));
    assert!(ctx.is_subtype(&bottom, &empty_product));
    assert!(ctx.is_equivalent(&empty_product, &bottom));
    assert!(ctx.is_equivalent(&bottom, &empty_product));
    // `¬(⊥ × ⊤)` is therefore the universal type.
    let not_empty_product = ctx.not(&empty_product);
    assert!(!structurally_equal(&mut ctx, &not_empty_product, &top));
    assert!(ctx.is_subtype(&not_empty_product, &top));
    assert!(ctx.is_subtype(&top, &not_empty_product));
    assert!(ctx.is_equivalent(&not_empty_product, &top));
    assert!(ctx.is_equivalent(&top, &not_empty_product));
}

#[test]
fn semantic_equivalence_of_identical_handles_does_not_process_types() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let product = ctx.product(&int, &int);
    let arrow = ctx.arrow(&int, &int);
    let mut union = ctx.bottom();
    for i in (0..64).rev() {
        let variable = ctx.var(Var::Bound(i));
        union = ctx.union(&variable, &union);
    }
    let id = ctx.new_def_id();
    let unresolved = ctx.reference(id.clone(), vec![]);
    let before = node_counts(&ctx);
    for ty in [
        ctx.bottom(),
        ctx.top(),
        int,
        product,
        arrow,
        union,
        unresolved,
    ] {
        assert!(ctx.is_equivalent(&ty, &ty));
    }
    assert_eq!(node_counts(&ctx), before);
    assert!(ctx.definition(&id).is_none());
}

#[test]
fn semantic_equivalence_rejects_proper_subtypes_in_both_orders() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let bool_ = ctx.basic(Basic::Bool);
    let both = ctx.union(&int, &bool_);
    let narrow_product = ctx.product(&int, &int);
    let wide_product = ctx.product(&both, &int);
    let narrow_arrow = ctx.arrow(&both, &int);
    let wide_arrow = ctx.arrow(&int, &int);
    for (narrow, wide) in [
        (ctx.bottom(), int),
        (int, both),
        (int, ctx.top()),
        (narrow_product, wide_product),
        (narrow_arrow, wide_arrow),
    ] {
        assert!(ctx.is_subtype(&narrow, &wide));
        assert!(!ctx.is_subtype(&wide, &narrow));
        assert!(!ctx.is_equivalent(&narrow, &wide));
        assert!(!ctx.is_equivalent(&wide, &narrow));
    }
    // Incomparable types are not equivalent either.
    assert!(!ctx.is_equivalent(&int, &bool_));
    assert!(!ctx.is_equivalent(&bool_, &int));
}

#[test]
fn semantic_equivalence_compares_shared_variable_assignments_not_instances() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Free(1));
    let fixed = ctx.var(Var::Bound(0));
    let int = ctx.basic(Basic::Int);
    for other in [beta, fixed, int] {
        assert!(!ctx.is_equivalent(&alpha, &other));
        assert!(!ctx.is_equivalent(&other, &alpha));
    }
    for variable in [alpha, fixed] {
        let negative = ctx.not(&variable);
        let excluded_middle = ctx.union(&variable, &negative);
        assert!(ctx.is_equivalent(&excluded_middle, &ctx.top()));
        let either = ctx.union(&variable, &int);
        let absorbed = ctx.intersect(&either, &int);
        assert!(ctx.is_equivalent(&absorbed, &int));
        let arrow = ctx.arrow(&variable, &int);
        let equivalent_arrow = ctx.arrow(&variable, &absorbed);
        assert!(ctx.is_equivalent(&arrow, &equivalent_arrow));
    }
}

#[test]
fn semantic_equivalence_short_circuits_before_an_unneeded_undefined_component() {
    let mut ctx = Ctx::new_test();
    let id = ctx.new_def_id();
    let unresolved = ctx.reference(id.clone(), vec![]);
    let int = ctx.basic(Basic::Int);
    let product = ctx.product(&unresolved, &int);
    // Int is not contained in a product, so the reverse containment must not
    // inspect the undefined first component to decide whether it is empty.
    assert!(!ctx.is_equivalent(&int, &product));
    assert!(ctx.definition(&id).is_none());
}

#[test]
fn semantic_equivalence_handles_named_recursive_types_and_definition_changes() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let bool_ = ctx.basic(Basic::Bool);
    let first_formal = ctx.var(Var::Bound(0));
    let second_formal = ctx.var(Var::Bound(1));
    let first_id = ctx.new_def_id();
    let second_id = ctx.new_def_id();
    let first_tail = ctx.reference(first_id.clone(), vec![first_formal]);
    let second_tail = ctx.reference(second_id.clone(), vec![second_formal]);
    let first_pair = ctx.product(&first_formal, &first_tail);
    let second_pair = ctx.product(&second_formal, &second_tail);
    let first_body = ctx.union(&bool_, &first_pair);
    let second_body = ctx.union(&bool_, &second_pair);
    ctx.define(first_id.clone(), vec![Var::Bound(0)], first_body);
    ctx.define(second_id.clone(), vec![Var::Bound(1)], second_body);
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Free(1));
    let first = ctx.reference(first_id.clone(), vec![alpha]);
    let second = ctx.reference(second_id.clone(), vec![alpha]);
    assert_ne!(first, second);
    assert!(ctx.is_equivalent(&first, &second));
    assert!(ctx.is_equivalent(&second, &first));
    let different_argument = ctx.reference(second_id.clone(), vec![beta]);
    assert!(!ctx.is_equivalent(&first, &different_argument));
    assert!(!ctx.is_equivalent(&different_argument, &first));
    assert_eq!(
        ctx.definition(&first_id),
        Some((vec![Var::Bound(0)], first_body))
    );
    assert_eq!(
        ctx.definition(&second_id),
        Some((vec![Var::Bound(1)], second_body))
    );

    // A new call must use current definitions, not cached positive or negative
    // answers from either direction of an earlier equivalence query.
    ctx.define(second_id.clone(), vec![Var::Bound(1)], int);
    assert!(!ctx.is_equivalent(&first, &second));
    assert!(!ctx.is_equivalent(&second, &first));
    ctx.define(second_id, vec![Var::Bound(1)], second_body);
    assert!(ctx.is_equivalent(&first, &second));
    assert!(ctx.is_equivalent(&second, &first));
}

#[test]
fn meaningful_variables_ignore_semantically_irrelevant_occurrences() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let boolean = ctx.basic(Basic::Bool);

    // `α ∨ Bool` genuinely depends on `α`.
    let either = ctx.union(&alpha, &boolean);
    assert_eq!(ctx.meaningful_vars(&either), vec![Var::Free(0)]);

    // `(α ∨ Bool) ∧ Bool` is equivalent to `Bool`, so `α` is irrelevant
    // even though the BDD still mentions it.
    let absorbed = ctx.intersect(&either, &boolean);
    assert!(ctx.free_vars(&absorbed).contains(&Var::Free(0)));
    assert!(ctx.meaningful_vars(&absorbed).is_empty());

    // `α × ⊥` is empty, so `α` is irrelevant.
    let bottom = ctx.bottom();
    let empty_product = ctx.product(&alpha, &bottom);
    assert!(ctx.meaningful_vars(&empty_product).is_empty());
}

#[test]
fn meaningful_variables_include_complemented_occurrences() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let not_alpha = ctx.not(&alpha);
    // Replacing alpha with bottom widens ~alpha to top. Only the reverse
    // containment fails; checking ~alpha <= top alone misses the dependency.
    let top = ctx.top();
    assert!(ctx.is_subtype(&not_alpha, &top));
    assert!(!ctx.is_subtype(&top, &not_alpha));
    assert!(ctx.is_meaningful(&not_alpha, &Var::Free(0)));
    assert_eq!(ctx.meaningful_vars(&not_alpha), vec![Var::Free(0)]);

    let int = ctx.basic(Basic::Int);
    let product = ctx.product(&int, &not_alpha);
    let arrow = ctx.arrow(&int, &not_alpha);
    for ty in [product, arrow] {
        assert!(ctx.is_meaningful(&ty, &Var::Free(0)));
        assert_eq!(ctx.meaningful_vars(&ty), vec![Var::Free(0)]);
    }
}

#[test]
fn meaningful_variables_include_contravariant_and_mixed_occurrences() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let bottom = ctx.bottom();
    let function = ctx.arrow(&alpha, &int);
    let without = ctx.arrow(&bottom, &int);
    assert!(ctx.is_subtype(&function, &without));
    assert!(!ctx.is_subtype(&without, &function));
    assert!(ctx.is_meaningful(&function, &Var::Free(0)));
    assert_eq!(ctx.meaningful_vars(&function), vec![Var::Free(0)]);

    let mixed = ctx.arrow(&alpha, &alpha);
    assert!(ctx.is_meaningful(&mixed, &Var::Free(0)));
    assert_eq!(ctx.meaningful_vars(&mixed), vec![Var::Free(0)]);
    // Both polarities can also cancel semantically.
    let not_alpha = ctx.not(&alpha);
    let excluded = ctx.union(&alpha, &not_alpha);
    let empty = ctx.intersect(&alpha, &not_alpha);
    for ty in [excluded, empty] {
        assert!(!ctx.is_meaningful(&ty, &Var::Free(0)));
        assert!(ctx.meaningful_vars(&ty).is_empty());
    }
}

#[test]
fn meaningful_variable_collection_filters_free_status_but_direct_checks_do_not() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let fixed = ctx.var(Var::Bound(0));
    let function = ctx.arrow(&alpha, &fixed);
    assert!(ctx.is_meaningful(&function, &Var::Free(0)));
    assert!(ctx.is_meaningful(&function, &Var::Bound(0)));
    assert_eq!(ctx.meaningful_vars(&function), vec![Var::Free(0)]);
    assert!(!ctx.is_meaningful(&function, &Var::Free(99)));

    let not_fixed = ctx.not(&fixed);
    assert!(ctx.is_meaningful(&not_fixed, &Var::Bound(0)));
    assert!(ctx.meaningful_vars(&not_fixed).is_empty());
}

#[test]
fn meaningful_variables_follow_negative_parameters_through_recursive_definitions() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let formal = ctx.var(Var::Bound(0));
    let int = ctx.basic(Basic::Int);
    let nil = ctx.basic(Basic::Bool);
    let id = ctx.new_def_id();
    let tail = ctx.reference(id.clone(), vec![formal]);
    let element = ctx.arrow(&formal, &int);
    let pair = ctx.product(&element, &tail);
    let body = ctx.union(&nil, &pair);
    ctx.define(id.clone(), vec![Var::Bound(0)], body);
    let list = ctx.reference(id.clone(), vec![alpha]);
    let bottom = ctx.bottom();
    let without = ctx.reference(id.clone(), vec![bottom]);
    assert!(ctx.is_subtype(&list, &without));
    assert!(!ctx.is_subtype(&without, &list));
    assert!(ctx.is_meaningful(&list, &Var::Free(0)));
    assert_eq!(ctx.meaningful_vars(&list), vec![Var::Free(0)]);
    assert_eq!(ctx.definition(&id), Some((vec![Var::Bound(0)], body)));
}

#[test]
fn meaningful_variables_ignore_unused_and_semantically_irrelevant_recursive_parameters() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let formal = ctx.var(Var::Bound(0));
    let nil = ctx.basic(Basic::Bool);
    let bottom = ctx.bottom();
    for unused in [false, true] {
        let id = ctx.new_def_id();
        let element = if unused { nil } else { formal };
        let tail = ctx.reference(id.clone(), vec![element]);
        let empty = ctx.product(&element, &bottom);
        let pair = ctx.product(&empty, &tail);
        let body = ctx.union(&nil, &pair);
        ctx.define(id.clone(), vec![Var::Bound(0)], body);
        let list = ctx.reference(id, vec![alpha]);
        assert!(ctx.free_vars(&list).contains(&Var::Free(0)));
        assert!(!ctx.is_meaningful(&list, &Var::Free(0)));
        assert!(ctx.meaningful_vars(&list).is_empty());
    }
}

#[test]
fn subtype_does_not_materialize_a_large_lazy_union() {
    let mut ctx = Ctx::new_test();
    let mut union = ctx.bottom();
    for index in 0..64 {
        let variable = ctx.var(Var::Free(index));
        union = ctx.union(&union, &variable);
    }
    let bottom = ctx.bottom();
    let before = (
        ctx.basics.node_count(),
        ctx.products.node_count(),
        ctx.arrows.node_count(),
        ctx.records.node_count(),
    );
    assert!(!ctx.is_subtype(&union, &bottom));
    assert_eq!(
        (
            ctx.basics.node_count(),
            ctx.products.node_count(),
            ctx.arrows.node_count(),
            ctx.records.node_count(),
        ),
        before
    );
}

#[test]
fn product_variable_elimination_leaves_a_nonempty_type() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(100));
    let int = ctx.basic(Basic::Int);
    let pair = ctx.product(&int, &int);
    let not_alpha = ctx.not(&alpha);
    let candidate = ctx.intersect(&pair, &not_alpha);
    let bottom = ctx.bottom();
    // `(Int × Int) ∧ ¬α` is nonempty: α can be assigned a set disjoint
    // from pairs. Running the check twice must not change the answer.
    assert!(!ctx.is_subtype(&candidate, &bottom));
    assert!(!ctx.is_subtype(&candidate, &bottom));
}

fn normalized_is_subtype(ctx: &mut Ctx, s: &Dnfs, t: &Dnfs) -> bool {
    let difference = ctx.diff(s, t);
    ctx.basics.normalize(difference.basics) == ctx.basics.bottom()
        && ctx.products.normalize(difference.products) == ctx.products.bottom()
        && ctx.arrows.normalize(difference.arrows) == ctx.arrows.bottom()
        && ctx.records.normalize(difference.records) == ctx.records.bottom()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    #[test]
    fn semantic_equivalence_agrees_with_explicit_mutual_subtyping(
        left in arb_expr(3), right in arb_expr(3),
    ) {
        let mut ctx = Ctx::new_test();
        let left = left.eval(&mut ctx);
        let right = right.eval(&mut ctx);
        let forward = ctx.is_subtype(&left, &right);
        let reverse = ctx.is_subtype(&right, &left);
        prop_assert_eq!(ctx.is_equivalent(&left, &right), forward && reverse);
        prop_assert_eq!(ctx.is_equivalent(&right, &left), forward && reverse);
        prop_assert!(ctx.is_equivalent(&left, &left));
    }

    #[test]
    fn bounded_passes_never_confuse_pending_with_a_finite_answer(
        left in arb_expr(3), right in arb_expr(3),
    ) {
        let mut ctx = Ctx::new_test();
        let left = left.eval(&mut ctx);
        let right = right.eval(&mut ctx);
        let difference = ctx.diff(&left, &right);
        let mut independent = Query::new();
        independent.use_memo = false;
        let expected = ctx.is_empty(&mut independent, &difference);
        for limit in 1..=4 {
            let mut query = Query::new();
            query.exploration_limit = limit;
            query.matching_steps = 1;
            match ctx.empty_at_depth(&mut query, &difference) {
                Decision::Pending => {}
                Decision::Proven => prop_assert!(expected),
                Decision::Refuted => prop_assert!(!expected),
            }
            prop_assert!(query.products.is_empty());
            prop_assert!(query.arrows.is_empty());
            prop_assert_eq!(query.depth, 0);
        }
    }

    #[test]
    fn factored_clause_matching_agrees_with_combined_constraints(
        first in arb_expr(1), second in arb_expr(1),
        excluded_first in arb_expr(1), excluded_second in arb_expr(1),
        current in arb_expr(2), positive_mask in 0u8..4, negative_mask in 0u8..4,
        has_positive_constructor in any::<bool>(),
    ) {
        let mut ctx = Ctx::new_test();
        let first = first.eval(&mut ctx);
        let second = second.eval(&mut ctx);
        let excluded_first = excluded_first.eval(&mut ctx);
        let excluded_second = excluded_second.eval(&mut ctx);
        let current = current.eval(&mut ctx);
        for kind in [ClauseKind::Product, ClauseKind::Arrow, ClauseKind::Record] {
            let normal = SingleNormalForm {
                positive_constructors: if has_positive_constructor { vec![(first, second)] } else { vec![] },
                negative_constructors: vec![(excluded_first, excluded_second)],
                positive_variables: (0..2).filter(|i| positive_mask & (1 << i) != 0).map(Var::Free).collect(),
                negative_variables: (0..2).filter(|i| negative_mask & (1 << i) != 0).map(Var::Bound).collect(),
            };
            let ancestor = paired_clause_type(&mut ctx, kind, &normal);
            // Generated literals can contradict each other syntactically;
            // only actual non-bottom clauses occur in the ancestor stacks.
            if ancestor == ctx.bottom() { continue; }
            let requirements = paired_requirements(&mut ctx, kind, &normal);
            let recombined = requirements.iter().fold(ctx.top(), |ty, requirement| ctx.intersect(&ty, requirement));
            prop_assert_eq!(recombined, ancestor);
            // Fail and shrink within a deterministic work bound instead of
            // letting a pathological combined or reordered query hang.
            let check = |ctx: &mut Ctx, requirements: &[Dnfs]| {
                match poll_subtype_of_conjunction_instance(ctx, &current, &ancestor, requirements, 65_536) {
                    Poll::Ready(result) => result,
                    Poll::Pending => panic!("instance matching exceeded its continuation budget"),
                }
            };
            let expected = check(&mut ctx, std::slice::from_ref(&ancestor));
            prop_assert_eq!(check(&mut ctx, &requirements), expected);
            let mut reversed = requirements;
            reversed.reverse();
            prop_assert_eq!(check(&mut ctx, &reversed), expected);
        }
    }

    #[test]
    fn memo_agrees_with_independent_finite_decomposition(
        left in arb_expr(3), right in arb_expr(3),
    ) {
        let mut ctx = Ctx::new_test();
        let left = left.eval(&mut ctx);
        let right = right.eval(&mut ctx);
        let difference = ctx.diff(&left, &right);
        let mut independent = Query::new();
        independent.use_memo = false;
        let expected = ctx.is_empty(&mut independent, &difference);
        prop_assert!(independent.products.is_empty());
        prop_assert!(independent.arrows.is_empty());
        prop_assert_eq!(ctx.is_subtype(&left, &right), expected);
    }

    #[test]
    fn reflexivity(t in arb_expr(3)) {
        let mut ctx = Ctx::new_test();
        let t = t.eval(&mut ctx);
        prop_assert!(ctx.is_subtype(&t, &t));
    }

    #[test]
    fn everything_is_a_subtype_of_top(t in arb_expr(3)) {
        let mut ctx = Ctx::new_test();
        let t = t.eval(&mut ctx);
        let top = ctx.top();
        prop_assert!(ctx.is_subtype(&t, &top));
    }

    #[test]
    fn bottom_is_a_subtype_of_everything(t in arb_expr(3)) {
        let mut ctx = Ctx::new_test();
        let t = t.eval(&mut ctx);
        let bottom = ctx.bottom();
        prop_assert!(ctx.is_subtype(&bottom, &t));
    }

    #[test]
    fn union_with_itself_changes_nothing(t in arb_expr(3)) {
        let mut ctx = Ctx::new_test();
        let t = t.eval(&mut ctx);
        let twice = ctx.union(&t, &t);
        prop_assert!(ctx.is_subtype(&t, &twice));
        prop_assert!(ctx.is_subtype(&twice, &t));
    }

    #[test]
    fn regrouped_unions_are_subtypes_of_each_other(
        a in arb_expr(3),
        b in arb_expr(3),
        c in arb_expr(3),
    ) {
        let mut ctx = Ctx::new_test();
        let ea = a.eval(&mut ctx);
        let eb = b.eval(&mut ctx);
        let ec = c.eval(&mut ctx);
        let ab = ctx.union(&ea, &eb);
        let left = ctx.union(&ab, &ec);
        let bc = ctx.union(&eb, &ec);
        let right = ctx.union(&ea, &bc);
        prop_assert!(ctx.is_subtype(&left, &right));
        prop_assert!(ctx.is_subtype(&right, &left));
    }

    #[test]
    fn equal_types_are_subtypes_of_each_other(t in arb_expr(3)) {
        let mut ctx = Ctx::new_test();
        let first = t.eval(&mut ctx);
        let second = t.eval(&mut ctx);
        assert_structurally_equal(&mut ctx, &first, &second);
        prop_assert!(ctx.is_subtype(&first, &second));
        prop_assert!(ctx.is_subtype(&second, &first));
    }

    // The streamed check is at least as complete as the propositional
    // one: whenever the difference is propositionally empty it is also
    // semantically empty. The converse fails once basic types carry
    // semantics (`Int ∧ Str` is semantically empty but not
    // propositionally empty).
    #[test]
    fn streamed_check_refines_normalized_propositional_check(
        s in arb_expr(3),
        t in arb_expr(3),
    ) {
        let mut ctx = Ctx::new_test();
        let s = s.eval(&mut ctx);
        let t = t.eval(&mut ctx);
        if normalized_is_subtype(&mut ctx, &s, &t) {
            prop_assert!(ctx.is_subtype(&s, &t));
        }
    }

    // Algebraic properties that any sound and complete semantic
    // subtyping must satisfy. Unlike the Boolean tests above, these
    // involve products, arrows, and variables, so they exercise Step 6.

    #[test]
    fn intersection_is_a_lower_bound(s in arb_expr(2), t in arb_expr(2)) {
        let mut ctx = Ctx::new_test();
        let s = s.eval(&mut ctx);
        let t = t.eval(&mut ctx);
        let both = ctx.intersect(&s, &t);
        prop_assert!(ctx.is_subtype(&both, &s));
        prop_assert!(ctx.is_subtype(&both, &t));
    }

    #[test]
    fn union_is_an_upper_bound(s in arb_expr(2), t in arb_expr(2)) {
        let mut ctx = Ctx::new_test();
        let s = s.eval(&mut ctx);
        let t = t.eval(&mut ctx);
        let either = ctx.union(&s, &t);
        prop_assert!(ctx.is_subtype(&s, &either));
        prop_assert!(ctx.is_subtype(&t, &either));
    }

    #[test]
    fn union_subtype_iff_each_part(
        s in arb_expr(2),
        t in arb_expr(2),
        u in arb_expr(2),
    ) {
        let mut ctx = Ctx::new_test();
        let s = s.eval(&mut ctx);
        let t = t.eval(&mut ctx);
        let u = u.eval(&mut ctx);
        let either = ctx.union(&s, &t);
        let combined = ctx.is_subtype(&either, &u);
        let s_ok = ctx.is_subtype(&s, &u);
        let t_ok = ctx.is_subtype(&t, &u);
        prop_assert_eq!(combined, s_ok && t_ok);
    }

    #[test]
    fn subtype_intersection_iff_each_part(
        s in arb_expr(2),
        t in arb_expr(2),
        u in arb_expr(2),
    ) {
        let mut ctx = Ctx::new_test();
        let s = s.eval(&mut ctx);
        let t = t.eval(&mut ctx);
        let u = u.eval(&mut ctx);
        let both = ctx.intersect(&t, &u);
        let combined = ctx.is_subtype(&s, &both);
        let t_ok = ctx.is_subtype(&s, &t);
        let u_ok = ctx.is_subtype(&s, &u);
        prop_assert_eq!(combined, t_ok && u_ok);
    }

    #[test]
    fn complement_reverses_subtyping(s in arb_expr(2), t in arb_expr(2)) {
        let mut ctx = Ctx::new_test();
        let s = s.eval(&mut ctx);
        let t = t.eval(&mut ctx);
        if ctx.is_subtype(&s, &t) {
            let not_s = ctx.not(&s);
            let not_t = ctx.not(&t);
            prop_assert!(ctx.is_subtype(&not_t, &not_s));
        }
    }

    #[test]
    fn subtyping_is_transitive(
        a in arb_expr(2),
        b in arb_expr(2),
        c in arb_expr(2),
    ) {
        let mut ctx = Ctx::new_test();
        let a = a.eval(&mut ctx);
        let b = b.eval(&mut ctx);
        let c = c.eval(&mut ctx);
        if ctx.is_subtype(&a, &b) && ctx.is_subtype(&b, &c) {
            prop_assert!(ctx.is_subtype(&a, &c));
        }
    }

    #[test]
    fn product_intersection_is_componentwise(
        s1 in arb_expr(2),
        t1 in arb_expr(2),
        s2 in arb_expr(2),
        t2 in arb_expr(2),
    ) {
        let mut ctx = Ctx::new_test();
        let s1 = s1.eval(&mut ctx);
        let t1 = t1.eval(&mut ctx);
        let s2 = s2.eval(&mut ctx);
        let t2 = t2.eval(&mut ctx);
        let first = ctx.product(&s1, &t1);
        let second = ctx.product(&s2, &t2);
        let left = ctx.intersect(&first, &second);
        let both_s = ctx.intersect(&s1, &s2);
        let both_t = ctx.intersect(&t1, &t2);
        let right = ctx.product(&both_s, &both_t);
        prop_assert!(ctx.is_subtype(&left, &right));
        prop_assert!(ctx.is_subtype(&right, &left));
    }

    #[test]
    fn arrow_union_domain_is_componentwise(
        s1 in arb_expr(2),
        s2 in arb_expr(2),
        t in arb_expr(2),
    ) {
        let mut ctx = Ctx::new_test();
        let s1 = s1.eval(&mut ctx);
        let s2 = s2.eval(&mut ctx);
        let t = t.eval(&mut ctx);
        let first = ctx.arrow(&s1, &t);
        let second = ctx.arrow(&s2, &t);
        let left = ctx.intersect(&first, &second);
        let either_s = ctx.union(&s1, &s2);
        let right = ctx.arrow(&either_s, &t);
        prop_assert!(ctx.is_subtype(&left, &right));
        prop_assert!(ctx.is_subtype(&right, &left));
    }

    #[test]
    fn empty_product_is_semantically_equal_to_bottom(s in arb_expr(2)) {
        let mut ctx = Ctx::new_test();
        let s = s.eval(&mut ctx);
        let bottom = ctx.bottom();
        let empty_second = ctx.product(&s, &bottom);
        let empty_first = ctx.product(&bottom, &s);
        // `(s × ⊥)` and `(⊥ × s)` are empty, so they are semantically
        // equal to `⊥`. The pairs are not structurally equal; mutual
        // subtyping is how the algorithm decides semantic equality.
        prop_assert!(ctx.is_subtype(&empty_second, &bottom));
        prop_assert!(ctx.is_subtype(&bottom, &empty_second));
        prop_assert!(ctx.is_subtype(&empty_first, &bottom));
        prop_assert!(ctx.is_subtype(&bottom, &empty_first));
    }

    // Negative properties. These assert that certain pairs are *not* in the
    // relation; together with the positive laws above they rule out the
    // degenerate always-true algorithm. Each relies on the test fixture's
    // pairwise-disjoint basic types.

    #[test]
    fn distinct_basic_types_are_not_subtypes(a in 0u8..3, b in 0u8..3) {
        prop_assume!(a != b);
        let mut ctx = Ctx::new_test();
        let left = ctx.basic(basic_from(a));
        let right = ctx.basic(basic_from(b));
        prop_assert!(!ctx.is_subtype(&left, &right));
    }

    #[test]
    fn products_with_different_second_components_are_not_subtypes(
        base in 0u8..3,
        a in 0u8..3,
        b in 0u8..3,
    ) {
        prop_assume!(a != b);
        let mut ctx = Ctx::new_test();
        let base = ctx.basic(basic_from(base));
        let first = ctx.basic(basic_from(a));
        let second = ctx.basic(basic_from(b));
        let subject = ctx.product(&base, &first);
        let other = ctx.product(&base, &second);
        prop_assert!(!ctx.is_subtype(&subject, &other));
    }

    #[test]
    fn arrows_with_incompatible_domains_are_not_subtypes(
        a in 0u8..3,
        b in 0u8..3,
        codomain in 0u8..3,
    ) {
        prop_assume!(a != b);
        let mut ctx = Ctx::new_test();
        let domain_a = ctx.basic(basic_from(a));
        let domain_b = ctx.basic(basic_from(b));
        let codomain = ctx.basic(basic_from(codomain));
        let subject = ctx.arrow(&domain_a, &codomain);
        let other = ctx.arrow(&domain_b, &codomain);
        prop_assert!(!ctx.is_subtype(&subject, &other));
    }
}

/// `X = X x Int` is empty: a guarded exact ancestor repeat closes the cycle.
#[test]
fn guarded_empty_recursive_product_is_empty() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let int = ctx.basic(Basic::Int);
    let x = ctx.reference(def.clone(), vec![]);
    let body = ctx.product(&x, &int);
    ctx.define(def, vec![], body);

    let bottom = ctx.bottom();
    assert!(ctx.is_subtype(&x, &bottom));
}

/// An exact cycle after parameter instantiation: `F(A) = F(A) x A` at `Int`.
#[test]
fn guarded_empty_recursive_parameterized_product_is_empty() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let int = ctx.basic(Basic::Int);
    let param = ctx.fresh_var();
    let param_type = ctx.var(param.clone());
    let recursor = ctx.reference(def.clone(), vec![param_type]);
    let body = ctx.product(&recursor, &param_type);
    ctx.define(def.clone(), vec![param], body);

    let subject = ctx.reference(def, vec![int]);
    let bottom = ctx.bottom();
    assert!(ctx.is_subtype(&subject, &bottom));
}

/// The recursive path carries a top-level variable, so each visit to the
/// reference makes fresh Step 5 witnesses.
///
/// `X(A) = (X(A) x Int) & A`, applied to `alpha`, is guarded and empty.
/// Subsumption (Lemma A.7) catches the growing clauses against the
/// original reference clause.
#[test]
fn guarded_empty_recursive_product_with_variable_is_empty() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let param = ctx.fresh_var();
    let param_type = ctx.var(param.clone());
    let x = ctx.reference(def.clone(), vec![param_type]);
    let body = ctx.product(&x, &int);
    let body = ctx.intersect(&body, &param_type);
    ctx.define(def.clone(), vec![param], body);

    let subject = ctx.reference(def, vec![alpha]);
    let bottom = ctx.bottom();
    assert!(ctx.is_subtype(&subject, &bottom));
}

/// `X = X x Int` with a query variable in the subject.
///
/// Each memoized clause carries a different fresh witness, so the current
/// clause is never a conjunct-extension of an earlier one. The instance check
/// justified by Lemma A.8 renames the witnesses and catches it.
#[test]
fn guarded_empty_recursive_product_with_subject_variable_is_empty() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let int = ctx.basic(Basic::Int);
    let x = ctx.reference(def.clone(), vec![]);
    let body = ctx.product(&x, &int);
    ctx.define(def, vec![], body);

    let beta = ctx.var(Var::Free(0));
    let subject = ctx.intersect(&x, &beta);
    let bottom = ctx.bottom();
    assert!(ctx.is_subtype(&subject, &bottom));
}

/// The extended foundation paper's example for the instance check.
///
/// With `x = (alpha & (alpha x x)) | nil` and `y = (alpha x y) | nil`, the
/// type `alpha & (alpha x x) & ~(alpha x y)` is empty. Renaming witnesses is
/// not enough: the memoized clause has to match under the substitution
/// `alpha := (alpha1 x alpha2) | alpha3` that Step 5 performs.
#[test]
fn paper_example_with_compound_substitution_is_empty() {
    let mut ctx = Ctx::new_test();
    let nil = ctx.basic(Basic::Bool);
    let alpha = ctx.var(Var::Free(0));

    // y(A) = (A x y(A)) | nil
    let y = ctx.new_def_id();
    let y_param = ctx.fresh_var();
    let y_param_type = ctx.var(y_param.clone());
    let y_rec = ctx.reference(y.clone(), vec![y_param_type]);
    let a_times_y = ctx.product(&y_param_type, &y_rec);
    let y_body = ctx.union(&a_times_y, &nil);
    ctx.define(y.clone(), vec![y_param], y_body);

    // x(A) = (A & (A x x(A))) | nil
    let x = ctx.new_def_id();
    let x_param = ctx.fresh_var();
    let x_param_type = ctx.var(x_param.clone());
    let x_rec = ctx.reference(x.clone(), vec![x_param_type]);
    let a_times_x = ctx.product(&x_param_type, &x_rec);
    let a_and = ctx.intersect(&x_param_type, &a_times_x);
    let x_body = ctx.union(&a_and, &nil);
    ctx.define(x.clone(), vec![x_param], x_body);

    // alpha & (alpha x x(alpha)) & ~(alpha x y(alpha))
    let x_alpha = ctx.reference(x, vec![alpha]);
    let y_alpha = ctx.reference(y, vec![alpha]);
    let alpha_times_x = ctx.product(&alpha, &x_alpha);
    let alpha_times_y = ctx.product(&alpha, &y_alpha);
    let not_alpha_times_y = ctx.not(&alpha_times_y);
    let t = ctx.intersect(&alpha, &alpha_times_x);
    let t = ctx.intersect(&t, &not_alpha_times_y);

    let bottom = ctx.bottom();
    assert!(ctx.is_subtype(&t, &bottom));
}

/// A minimal type that needs the instance check for a compound substitution.
///
/// `x(A) = A x x(A)` has least fixed point `bottom`, so `alpha & x(alpha)`
/// is empty. The recursion changes clauses as in the paper example: Step 5
/// replaces the top-level variable `alpha` with `(gamma1 x gamma2) |
/// alpha` (Lemma 3.13), so each visit to the reference asks a structurally
/// new question that renaming witnesses cannot match. The paper example
/// keeps a second reference, the `| nil` unions, and the negative product;
/// this one drops all three.
#[test]
fn minimal_compound_substitution_is_empty() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));

    // x(A) = A x x(A)
    let x = ctx.new_def_id();
    let x_param = ctx.fresh_var();
    let x_param_type = ctx.var(x_param.clone());
    let x_rec = ctx.reference(x.clone(), vec![x_param_type]);
    let x_body = ctx.product(&x_param_type, &x_rec);
    ctx.define(x.clone(), vec![x_param], x_body);

    // alpha & x(alpha)
    let x_alpha = ctx.reference(x, vec![alpha]);
    let t = ctx.intersect(&alpha, &x_alpha);

    let bottom = ctx.bottom();
    assert!(ctx.is_subtype(&t, &bottom));
}

/// Runs the same difference/emptiness pipeline as `is_subtype`, with a local
/// guard bounding outer recursion in these regressions. First checks the
/// fixture's expected answer with the independent
/// constraint core, protecting variables from both operands. That core never
/// calls this outer checker. Hitting the guard is a diagnostic failure, not
/// an emptiness result or, by itself, proof of divergence. No process-global
/// environment changes or wall-clock assertions are needed.
fn assert_subtype_with_guard(ctx: &mut Ctx, subtype: &Dnfs, supertype: &Dnfs, expected: bool) {
    let mut protected = ctx.all_vars(subtype);
    protected.extend(ctx.all_vars(supertype));
    let constraint = Constraint {
        subtype: *subtype,
        supertype: *supertype,
    };
    assert_eq!(
        is_solvable(ctx, &[constraint], &protected),
        expected,
        "fixture disagrees with the independent constraint-core oracle"
    );
    let mut query = Query::new();
    query.depth_limit = Some(16);
    query.suppress_depth_trace = true;
    let difference = ctx.diff(subtype, supertype);
    assert_eq!(ctx.is_empty(&mut query, &difference), expected);
    assert_eq!(query.depth, 0);
    assert!(query.products.is_empty());
    assert!(query.arrows.is_empty());
}

/// Two names for the same regular type: `L = Int -> L`, `R = Int -> R`.
/// The distinct names prevent propositional difference from erasing the
/// comparison before it reaches recursive arrow decomposition.
fn recursive_arrow_codomains(ctx: &mut Ctx) -> (Dnfs, Dnfs) {
    let left_def = ctx.new_def_id();
    let right_def = ctx.new_def_id();
    let left = ctx.reference(left_def.clone(), vec![]);
    let right = ctx.reference(right_def.clone(), vec![]);
    let int = ctx.basic(Basic::Int);
    let left_body = ctx.arrow(&int, &left);
    let right_body = ctx.arrow(&int, &right);
    ctx.define(left_def, vec![], left_body);
    ctx.define(right_def, vec![], right_body);
    (left, right)
}

/// Covariant codomain comparison returns to exactly `L <= R`. There is no
/// product clause on this cycle, so it must close against an arrow ancestor.
#[test]
fn repro_recursive_arrow_codomains_are_equivalent() {
    let mut ctx = Ctx::new_test();
    let (left, right) = recursive_arrow_codomains(&mut ctx);
    assert_subtype_with_guard(&mut ctx, &left, &right, true);
    assert_subtype_with_guard(&mut ctx, &right, &left, true);
}

/// `L = L -> Int`, `R = R -> Int`. Contravariance alternates `L <= R`
/// with `R <= L` while checking domain coverage. These are contractive
/// recursive definitions, not invalid alias-only cycles.
#[test]
fn repro_recursive_arrow_domains_are_equivalent() {
    let mut ctx = Ctx::new_test();
    let left_def = ctx.new_def_id();
    let right_def = ctx.new_def_id();
    let left = ctx.reference(left_def.clone(), vec![]);
    let right = ctx.reference(right_def.clone(), vec![]);
    let int = ctx.basic(Basic::Int);
    let left_body = ctx.arrow(&left, &int);
    let right_body = ctx.arrow(&right, &int);
    ctx.define(left_def, vec![], left_body);
    ctx.define(right_def, vec![], right_body);
    assert_subtype_with_guard(&mut ctx, &left, &right, true);
    assert_subtype_with_guard(&mut ctx, &right, &left, true);
}

/// `L(A) = A -> L(A)`, `R(B) = B -> R(B)`, both applied to alpha.
/// Parameters and open arguments must survive repeated reference unfolding.
#[test]
fn repro_parameterized_recursive_arrows_are_equivalent() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let mut instances = Vec::new();
    for parameter in [Var::Bound(0), Var::Bound(1)] {
        let def = ctx.new_def_id();
        let p = ctx.var(parameter.clone());
        let recursive = ctx.reference(def.clone(), vec![p]);
        let body = ctx.arrow(&p, &recursive);
        ctx.define(def.clone(), vec![parameter], body);
        instances.push(ctx.reference(def, vec![alpha]));
    }
    assert_subtype_with_guard(&mut ctx, &instances[0], &instances[1], true);
}

/// `L(A) = A & (Int -> L(A))`, `R(B) = Int -> R(B)`.
/// L(A) is contained in R(A), but Step 5 changes A into compound arrow/union
/// arguments. Arrow support must match instances, not just exact handles.
#[test]
fn repro_recursive_arrows_with_positive_variables_are_subtypes() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let left_def = ctx.new_def_id();
    let right_def = ctx.new_def_id();
    let parameter = Var::Bound(0);
    let p = ctx.var(parameter.clone());
    let left_recursive = ctx.reference(left_def.clone(), vec![p]);
    let right_recursive = ctx.reference(right_def.clone(), vec![p]);
    let left_arrow = ctx.arrow(&int, &left_recursive);
    let left_body = ctx.intersect(&p, &left_arrow);
    let right_body = ctx.arrow(&int, &right_recursive);
    ctx.define(left_def.clone(), vec![parameter.clone()], left_body);
    ctx.define(right_def.clone(), vec![parameter], right_body);
    let left = ctx.reference(left_def, vec![alpha]);
    let right = ctx.reference(right_def, vec![alpha]);
    assert_subtype_with_guard(&mut ctx, &left, &right, true);
}

/// `L(A) = Int -> (A & L(A))` and an independently named copy R(A).
/// `(L(alpha) \ R(alpha)) & ~alpha` is empty. Its negative top-level
/// variable exercises Step 4 substitution as well as Step 5 arrow branches.
#[test]
fn repro_recursive_arrows_with_negative_variables_are_empty() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let mut instances = Vec::new();
    for parameter in [Var::Bound(0), Var::Bound(1)] {
        let def = ctx.new_def_id();
        let p = ctx.var(parameter.clone());
        let recursive = ctx.reference(def.clone(), vec![p]);
        let codomain = ctx.intersect(&p, &recursive);
        let body = ctx.arrow(&int, &codomain);
        ctx.define(def.clone(), vec![parameter], body);
        instances.push(ctx.reference(def, vec![alpha]));
    }
    let difference = ctx.diff(&instances[0], &instances[1]);
    let subject = ctx.diff(&difference, &alpha);
    let bottom = ctx.bottom();
    assert_subtype_with_guard(&mut ctx, &subject, &bottom, true);
}

/// A product assumption cannot close an arrow-only cycle in its component:
/// `(L x Int) <= (R x Int)` for the equivalent recursive arrows above.
#[test]
fn repro_product_wrapped_recursive_arrows_are_equivalent() {
    let mut ctx = Ctx::new_test();
    let (left, right) = recursive_arrow_codomains(&mut ctx);
    let int = ctx.basic(Basic::Int);
    let left = ctx.product(&left, &int);
    let right = ctx.product(&right, &int);
    assert_subtype_with_guard(&mut ctx, &left, &right, true);
}

/// Alternating arrow/product cycles already have a product ancestor on the
/// recursive path. This positive control distinguishes them from the product
/// wrapper repro, whose inner cycle never revisits a product clause.
#[test]
fn alternating_product_arrow_cycles_are_equivalent() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let mut references = Vec::new();
    for _ in 0..2 {
        let def = ctx.new_def_id();
        let recursive = ctx.reference(def.clone(), vec![]);
        let codomain = ctx.product(&int, &recursive);
        let body = ctx.arrow(&int, &codomain);
        ctx.define(def, vec![], body);
        references.push(recursive);
    }
    assert_subtype_with_guard(&mut ctx, &references[0], &references[1], true);
}

#[test]
fn product_first_empty_component_avoids_a_recursive_arrow_comparison() {
    let mut ctx = Ctx::new_test();
    let (left, right) = recursive_arrow_codomains(&mut ctx);
    let difference = ctx.diff(&left, &right);
    let bottom = ctx.bottom();
    let subject = ctx.product(&bottom, &difference);
    assert_subtype_with_guard(&mut ctx, &subject, &bottom, true);
}

/// The second component is immediately empty, regardless of D = L \ R.
/// Left-first search compares recursive arrows in the first component. Arrow
/// matching closes that comparison, so this passes without fair exploration.
#[test]
fn repro_product_search_reaches_a_finite_empty_component() {
    let mut ctx = Ctx::new_test();
    let (left, right) = recursive_arrow_codomains(&mut ctx);
    let difference = ctx.diff(&left, &right);
    let bottom = ctx.bottom();
    let subject = ctx.product(&difference, &bottom);
    assert_subtype_with_guard(&mut ctx, &subject, &bottom, true);
}

/// `(top -> Int) <= (D -> top)` for every D by ordinary arrow variance.
/// Domain coverage is immediate. Phi then tries to prove D empty before
/// noticing its other accumulator is bottom. The finite alternative is
/// independent of the recursive arrow comparison inside D. Arrow matching
/// closes that comparison even though exploration remains depth-first.
#[test]
fn repro_arrow_phi_reaches_a_finite_empty_codomain() {
    let mut ctx = Ctx::new_test();
    let (left, right) = recursive_arrow_codomains(&mut ctx);
    let difference = ctx.diff(&left, &right);
    let int = ctx.basic(Basic::Int);
    let source = ctx.arrow(&ctx.top(), &int);
    let target = ctx.arrow(&difference, &ctx.top());
    assert_subtype_with_guard(&mut ctx, &source, &target, true);
}

/// `(L \ R) | (Int -> Int)` is inhabited whatever the first disjunct means.
/// The BDD's first streamed arrow clause is the recursive comparison. Arrow
/// matching closes it, allowing DFS to reach the later nonemptiness witness.
#[test]
fn repro_union_search_reaches_a_finite_nonempty_clause() {
    let mut ctx = Ctx::new_test();
    let (left, right) = recursive_arrow_codomains(&mut ctx);
    let difference = ctx.diff(&left, &right);
    let int = ctx.basic(Basic::Int);
    let inhabited = ctx.arrow(&int, &int);
    let subject = ctx.union(&difference, &inhabited);
    let unfolded = ctx.unfold_references(&subject);
    let mut paths = ctx.arrows.paths(unfolded.arrows);
    let first = ctx.arrows.next_path(&mut paths).unwrap();
    assert_eq!(first.positive, vec![ArrowAtom::Arrow(int, left)]);
    assert_eq!(first.negative, vec![ArrowAtom::Arrow(int, right)]);
    let bottom = ctx.bottom();
    assert_subtype_with_guard(&mut ctx, &inhabited, &bottom, false);
    assert_subtype_with_guard(&mut ctx, &subject, &bottom, false);
}

/// `X(A) = (A & (Int x X(A))) | (~A & (Bool x X(A))) | (Str x Str)`.
/// Despite both parameter polarities and recursive branches before the base,
/// the existing product matcher reaches the finite nonemptiness witness.
/// This is a passing control, not evidence of a pure-product fairness gap.
#[test]
fn product_search_reaches_a_base_with_both_parameter_polarities() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let parameter = Var::Bound(0);
    let p = ctx.var(parameter.clone());
    let recursive = ctx.reference(def.clone(), vec![p]);
    let int = ctx.basic(Basic::Int);
    let bool_ = ctx.basic(Basic::Bool);
    let str_ = ctx.basic(Basic::Str);
    let int_recursive = ctx.product(&int, &recursive);
    let bool_recursive = ctx.product(&bool_, &recursive);
    let positive = ctx.intersect(&p, &int_recursive);
    let negative = ctx.diff(&bool_recursive, &p);
    let base = ctx.product(&str_, &str_);
    let branches = ctx.union(&positive, &negative);
    let body = ctx.union(&branches, &base);
    ctx.define(def.clone(), vec![parameter], body);
    let alpha = ctx.var(Var::Free(0));
    let subject = ctx.reference(def, vec![alpha]);
    let bottom = ctx.bottom();
    assert_subtype_with_guard(&mut ctx, &subject, &bottom, false);
}
