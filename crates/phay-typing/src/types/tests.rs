use super::*;
use crate::testing::{Basic, Ctx, Name, TestVars, Var, arb_expr, assert_structurally_equal};
use proptest::prelude::*;

struct ScriptedDefs(std::vec::IntoIter<Name>);

impl DefSource for ScriptedDefs {
    type DefId = Name;

    fn fresh(&mut self) -> Name {
        self.0.next().expect("unexpected definition-ID request")
    }
}

struct ScriptedCfg;

// Deliberately no Hash or Ord; display text need not identify a field.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Label(u8);

impl fmt::Display for Label {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("field")
    }
}

impl TypeConfig for ScriptedCfg {
    type Label = Label;
    type Var = Var;
    type Basic = Basic;
    type DefId = Name;
    type Vars = TestVars;
    type Defs = ScriptedDefs;
}

fn scripted_context(ids: &[u32]) -> TypeContext<ScriptedCfg> {
    let ids: Vec<_> = ids.iter().copied().map(Name).collect();
    TypeContext::new(TestVars, ScriptedDefs(ids.into_iter()))
}

fn assert_fresh_def_id_rejected(ctx: &mut TypeContext<ScriptedCfg>) {
    let ids = ctx.definition_ids.clone();
    let definitions = ctx.definitions.clone();
    let before = (
        ctx.basics.node_count(),
        ctx.products.node_count(),
        ctx.arrows.node_count(),
        ctx.records.node_count(),
    );
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        ctx.fresh_def_id();
    }));
    let panic = result.expect_err("definition source must not reuse an identifier");
    assert!(
        panic
            .downcast_ref::<String>()
            .unwrap()
            .contains("identifier already in use")
    );
    assert_eq!(ctx.definition_ids, ids);
    assert_eq!(ctx.definitions, definitions);
    assert_eq!(
        before,
        (
            ctx.basics.node_count(),
            ctx.products.node_count(),
            ctx.arrows.node_count(),
            ctx.records.node_count()
        )
    );
}

#[test]
fn fresh_definition_ids_reserve_without_bodies_or_bdd_allocation() {
    let mut ctx = scripted_context(&[7, 9, 11]);
    assert_eq!(ctx.defs.0.len(), 3, "construction must not call the source");
    let before = (
        ctx.basics.node_count(),
        ctx.products.node_count(),
        ctx.arrows.node_count(),
        ctx.records.node_count(),
    );
    for expected in [Name(7), Name(9), Name(11)] {
        let def = ctx.fresh_def_id();
        assert_eq!(def, expected);
        assert!(ctx.definition(&def).is_none());
    }
    assert_eq!(ctx.definition_ids, vec![Name(7), Name(9), Name(11)]);
    assert_eq!(
        before,
        (
            ctx.basics.node_count(),
            ctx.products.node_count(),
            ctx.arrows.node_count(),
            ctx.records.node_count()
        )
    );
}

#[test]
fn fresh_definition_ids_reject_duplicate_reservations() {
    let mut ctx = scripted_context(&[7, 7, 9]);
    assert_eq!(ctx.fresh_def_id(), Name(7));
    assert_fresh_def_id_rejected(&mut ctx);
    assert_eq!(ctx.fresh_def_id(), Name(9));
}

#[test]
fn fresh_definition_ids_cannot_overwrite_consumer_definitions() {
    let mut ctx = scripted_context(&[7, 9]);
    let int = ctx.basic(Basic::Int);
    ctx.define(Name(7), vec![], int);
    assert_fresh_def_id_rejected(&mut ctx);
    assert_eq!(ctx.definition(&Name(7)), Some((vec![], int)));
    let fresh = ctx.fresh_def_id();
    let bool_ = ctx.basic(Basic::Bool);
    ctx.define(fresh, vec![], bool_);
    assert_eq!(ctx.definition(&Name(7)), Some((vec![], int)));
}

#[test]
fn fresh_definition_ids_reject_consumer_forward_references() {
    let mut ctx = scripted_context(&[7, 9]);
    let forward = ctx.reference(Name(7), vec![]);
    assert_fresh_def_id_rejected(&mut ctx);
    assert!(ctx.definition(&Name(7)).is_none());
    let int = ctx.basic(Basic::Int);
    ctx.define(Name(7), vec![], int);
    assert_eq!(ctx.unfold_references(&forward), int);
    assert_eq!(ctx.fresh_def_id(), Name(9));
}

#[test]
fn rejected_consumer_definitions_do_not_reserve_unused_identifiers() {
    let mut ctx = scripted_context(&[7]);
    let alpha = ctx.var(Var::Free(0));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        ctx.define(Name(7), vec![], alpha);
    }));
    assert!(result.is_err());
    assert!(ctx.definition_ids.is_empty());
    assert_eq!(ctx.fresh_def_id(), Name(7));
}

#[test]
fn generated_definition_ids_support_self_recursion_before_registration() {
    let mut ctx = scripted_context(&[7]);
    let def = ctx.fresh_def_id();
    let recursive = ctx.reference(def.clone(), vec![]);
    assert!(ctx.definition(&def).is_none());
    let int = ctx.basic(Basic::Int);
    let nil = ctx.basic(Basic::Bool);
    let pair = ctx.product(&int, &recursive);
    let body = ctx.union(&nil, &pair);
    ctx.define(def.clone(), vec![], body);
    assert_eq!(ctx.unfold_references(&recursive), body);
    assert!(ctx.is_subtype(&nil, &recursive));
    assert!(ctx.is_subtype(&pair, &recursive));
    let str_ = ctx.basic(Basic::Str);
    assert!(!ctx.is_subtype(&str_, &recursive));
    assert_eq!(ctx.definition_ids, vec![def]);
}

#[test]
fn generated_definition_ids_support_parameterized_mutual_recursion() {
    let mut ctx = scripted_context(&[7, 9]);
    let f = ctx.fresh_def_id();
    let g = ctx.fresh_def_id();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(0));
    let g_alpha = ctx.reference(g.clone(), vec![alpha]);
    let f_beta = ctx.reference(f.clone(), vec![beta]);
    let f_body = ctx.product(&alpha, &g_alpha);
    let nil = ctx.basic(Basic::Bool);
    let g_pair = ctx.product(&beta, &f_beta);
    let g_body = ctx.union(&nil, &g_pair);
    assert!(ctx.definition(&f).is_none());
    assert!(ctx.definition(&g).is_none());
    ctx.define(f.clone(), vec![Var::Free(0)], f_body);
    ctx.define(g.clone(), vec![Var::Bound(0)], g_body);

    let int = ctx.basic(Basic::Int);
    let f_int = ctx.reference(f.clone(), vec![int]);
    let g_int = ctx.reference(g.clone(), vec![int]);
    let expected_f = ctx.product(&int, &g_int);
    let expected_g_pair = ctx.product(&int, &f_int);
    let expected_g = ctx.union(&nil, &expected_g_pair);
    assert_eq!(ctx.unfold_references(&f_int), expected_f);
    assert_eq!(ctx.unfold_references(&g_int), expected_g);
    assert_eq!(ctx.definition_ids, vec![f, g]);
}

#[test]
fn generated_definition_ids_still_allow_explicit_definition_replacement() {
    let mut ctx = scripted_context(&[7, 7]);
    let def = ctx.fresh_def_id();
    let reference = ctx.reference(def.clone(), vec![]);
    let int = ctx.basic(Basic::Int);
    ctx.define(def.clone(), vec![], int);
    let bool_ = ctx.basic(Basic::Bool);
    ctx.define(def.clone(), vec![], bool_);
    assert_eq!(ctx.definition(&def), Some((vec![], bool_)));
    assert_eq!(ctx.unfold_references(&reference), bool_);
    assert_fresh_def_id_rejected(&mut ctx);
}

fn assert_definition_rejected(ctx: &mut Ctx, params: Vec<Var>, body: Dnfs) {
    let def = ctx.new_def_id();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        ctx.define(def.clone(), params, body);
    }));
    let panic = result.expect_err("definition must reject an undeclared variable");
    let message = panic.downcast_ref::<String>().unwrap();
    assert!(message.contains("captures undeclared type variable"));
    assert!(ctx.definition(&def).is_none());
}

#[test]
fn define_accepts_parameterless_closed_bodies() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let int = ctx.basic(Basic::Int);
    ctx.define(def.clone(), vec![], int);
    assert_eq!(ctx.definition(&def), Some((vec![], int)));
}

#[test]
fn define_accepts_declared_variables_unused_parameters_and_open_arguments() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(0));
    let body = ctx.product(&alpha, &beta);
    ctx.define(
        def.clone(),
        vec![Var::Free(0), Var::Bound(0), Var::Bound(1)],
        body,
    );

    let int = ctx.basic(Basic::Int);
    let open = ctx.var(Var::Bound(2));
    let unused_arg = ctx.basic(Basic::Bool);
    let reference = ctx.reference(def, vec![int, open, unused_arg]);
    let expected = ctx.product(&int, &open);
    assert_eq!(ctx.unfold_references(&reference), expected);
}

#[test]
fn define_rejects_undeclared_variables_in_each_field() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    for body in [
        Dnfs {
            basics: alpha.basics,
            ..ctx.bottom()
        },
        Dnfs {
            products: alpha.products,
            ..ctx.bottom()
        },
        Dnfs {
            arrows: alpha.arrows,
            ..ctx.bottom()
        },
        Dnfs {
            records: alpha.records,
            ..ctx.bottom()
        },
    ] {
        assert_definition_rejected(&mut ctx, vec![], body);
    }
}

#[test]
fn define_rejects_undeclared_bound_variables() {
    let mut ctx = Ctx::new_test();
    let beta = ctx.var(Var::Bound(0));
    assert!(ctx.free_vars(&beta).is_empty());
    assert_definition_rejected(&mut ctx, vec![], beta);
}

#[test]
fn define_rejects_undeclared_constructor_component_variables() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    for body in [
        ctx.product(&alpha, &int),
        ctx.product(&int, &alpha),
        ctx.arrow(&alpha, &int),
        ctx.arrow(&int, &alpha),
    ] {
        assert_definition_rejected(&mut ctx, vec![], body);
    }
}

#[test]
fn define_rejects_undeclared_reference_argument_variables() {
    let mut ctx = Ctx::new_test();
    let other = ctx.new_def_id();
    let alpha = ctx.var(Var::Bound(0));
    let int = ctx.basic(Basic::Int);
    let argument = ctx.product(&int, &alpha);
    let body = ctx.reference(other, vec![argument]);
    assert_definition_rejected(&mut ctx, vec![], body);
}

#[test]
fn define_checks_lazy_branches_without_allocating_bdd_nodes() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let alpha = ctx.var(Var::Free(0));
    let either = ctx.union(&int, &alpha);
    let body = Dnfs {
        basics: either.basics,
        ..ctx.bottom()
    };
    assert_eq!(ctx.basics.lazy(body.basics), alpha.basics);
    let before = (
        ctx.basics.node_count(),
        ctx.products.node_count(),
        ctx.arrows.node_count(),
        ctx.records.node_count(),
    );
    assert_definition_rejected(&mut ctx, vec![], body);
    assert_eq!(
        before,
        (
            ctx.basics.node_count(),
            ctx.products.node_count(),
            ctx.arrows.node_count(),
            ctx.records.node_count(),
        )
    );
}

#[test]
fn define_checks_low_branches() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(0));
    let body = ctx.diff(&beta, &alpha);
    assert_eq!(ctx.basics.low(body.basics), beta.basics);
    assert_definition_rejected(&mut ctx, vec![Var::Free(0)], body);
}

#[test]
fn define_rejects_semantically_irrelevant_undeclared_variables() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);
    let either = ctx.union(&alpha, &int);
    let body = ctx.intersect(&either, &int);
    assert_eq!(ctx.free_vars(&body), vec![Var::Free(0)]);
    assert_definition_rejected(&mut ctx, vec![], body);
}

#[test]
fn define_accepts_explicit_parameters_in_mutually_recursive_definitions() {
    let mut ctx = Ctx::new_test();
    let f = ctx.new_def_id();
    let g = ctx.new_def_id();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Bound(0));
    let f_body = ctx.reference(g.clone(), vec![alpha]);
    ctx.define(f.clone(), vec![Var::Free(0)], f_body);
    let f_beta = ctx.reference(f.clone(), vec![beta]);
    let g_body = ctx.product(&beta, &f_beta);
    ctx.define(g.clone(), vec![Var::Bound(0)], g_body);
    assert_eq!(ctx.definition(&f), Some((vec![Var::Free(0)], f_body)));
    assert_eq!(ctx.definition(&g), Some((vec![Var::Bound(0)], g_body)));
}

#[test]
fn rejected_definition_replacement_leaves_previous_definition_unchanged() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let int = ctx.basic(Basic::Int);
    ctx.define(def.clone(), vec![], int);
    let alpha = ctx.var(Var::Free(0));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        ctx.define(def.clone(), vec![], alpha);
    }));
    assert!(result.is_err());
    assert_eq!(ctx.definition(&def), Some((vec![], int)));
}

#[test]
fn basic_lands_in_one_field() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    assert_ne!(int.basics, ctx.basics.bottom());
    assert_eq!(int.products, ctx.products.bottom());
    assert_eq!(int.arrows, ctx.arrows.bottom());
    assert_eq!(int.records, ctx.records.bottom());
}

#[test]
fn var_lands_in_all_fields() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    assert_ne!(alpha.basics, ctx.basics.bottom());
    assert_ne!(alpha.products, ctx.products.bottom());
    assert_ne!(alpha.arrows, ctx.arrows.bottom());
    assert_ne!(alpha.records, ctx.records.bottom());
}

#[test]
fn cross_kind_intersection_is_empty() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let domain = ctx.basic(Basic::Bool);
    let codomain = ctx.basic(Basic::Str);
    let function = ctx.arrow(&domain, &codomain);
    let both = ctx.intersect(&int, &function);
    assert_eq!(both.basics, ctx.basics.bottom());
    assert_eq!(both.products, ctx.products.bottom());
    assert_eq!(both.arrows, ctx.arrows.bottom());
    assert_eq!(both.records, ctx.records.bottom());
}

#[test]
fn var_and_basic_field_shapes() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let int = ctx.basic(Basic::Int);

    let either = ctx.union(&alpha, &int);
    assert_ne!(either.basics, ctx.basics.bottom());
    assert_eq!(either.products, alpha.products);
    assert_eq!(either.arrows, alpha.arrows);
    assert_eq!(either.records, alpha.records);

    let both = ctx.intersect(&alpha, &int);
    assert_ne!(both.basics, ctx.basics.bottom());
    assert_eq!(both.products, ctx.products.bottom());
    assert_eq!(both.arrows, ctx.arrows.bottom());
    assert_eq!(both.records, ctx.records.bottom());
}

#[test]
fn union_of_basics_costs_one_node() {
    // Only the basic-field operation creates a node.
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let before = ctx.basics.node_count();
    let either = ctx.union(&int, &string);
    assert_eq!(ctx.basics.node_count(), before + 1);
    assert_eq!(
        ctx.basics.node_atom(either.basics),
        &BasicAtom::Basic(Basic::Int)
    );
    assert_eq!(ctx.basics.high(either.basics), ctx.basics.top());
    assert_eq!(ctx.basics.lazy(either.basics), string.basics);
    assert_eq!(ctx.basics.low(either.basics), ctx.basics.bottom());
    assert_eq!(either.products, ctx.products.bottom());
    assert_eq!(either.arrows, ctx.arrows.bottom());
    assert_eq!(either.records, ctx.records.bottom());
}

#[test]
fn product_atoms_are_shared() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let first = ctx.product(&int, &string);
    let second = ctx.product(&int, &string);
    assert_eq!(first, second);
    assert_eq!(ctx.products.node_count(), 1);
}

#[test]
fn record_labels_use_equality_and_canonical_internal_order() {
    let mut ctx = scripted_context(&[]);
    let field = FieldType::required(ctx.top());
    let first = ctx.record(
        [(Label(2), field), (Label(1), field)],
        RecordOpenness::Closed,
    );
    let before = ctx.records.node_count();
    let second = ctx.record(
        [(Label(1), field), (Label(2), field)],
        RecordOpenness::Closed,
    );
    assert_eq!(first, second);
    assert_eq!(ctx.records.node_count(), before);
    assert_eq!(ctx.labels, vec![Label(2), Label(1)]);
    let RecordAtom::Record(record) = ctx.records.node_atom(first.records) else {
        panic!("expected record")
    };
    assert_eq!(
        record.fields.iter().map(|(id, _)| id.0).collect::<Vec<_>>(),
        vec![0, 1]
    );
    assert_eq!(record.fields.len(), 2); // Equal display names are distinct labels.
}

#[test]
fn duplicate_record_labels_are_rejected_without_context_changes() {
    let mut ctx = Ctx::new_test();
    let field = FieldType::optional(ctx.top());
    ctx.record([("existing", field)], RecordOpenness::Open);
    let before = crate::testing::type_node_count(&ctx);
    let labels = ctx.labels.clone();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        ctx.record(
            [("new", field), ("existing", field), ("new", field)],
            RecordOpenness::Closed,
        );
    }));
    assert!(result.is_err());
    assert_eq!(ctx.labels, labels);
    assert_eq!(crate::testing::type_node_count(&ctx), before);
}

#[test]
fn record_storage_keeps_presence_openness_and_full_value_types() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let function = ctx.arrow(&int, &ctx.top());
    let pair = ctx.product(&int, &function);
    let value = ctx.union(&pair, &int);
    let fields = [
        ("required", FieldType::required(value)),
        ("optional", FieldType::optional(value)),
        ("absent", ctx.absent_field()),
    ];
    let closed = ctx.record(fields, RecordOpenness::Closed);
    let open = ctx.record(fields, RecordOpenness::Open);
    assert_ne!(closed, open);
    assert_eq!(closed.basics, ctx.basics.bottom());
    assert_eq!(closed.products, ctx.products.bottom());
    assert_eq!(closed.arrows, ctx.arrows.bottom());
    let RecordAtom::Record(record) = ctx.records.node_atom(closed.records) else {
        panic!("expected record")
    };
    assert_eq!(
        record
            .fields
            .iter()
            .map(|(_, field)| *field)
            .collect::<Vec<_>>(),
        fields.map(|(_, field)| field)
    );
    assert_eq!(ctx.absent_field(), FieldType::optional(ctx.bottom()));
    let impossible = ctx.record(
        [("x", FieldType::required(ctx.bottom()))],
        RecordOpenness::Closed,
    );
    assert_ne!(impossible, ctx.bottom()); // Construction does no semantic checking.
}

#[test]
fn record_boolean_operations_keep_the_fourth_kind() {
    let mut ctx = Ctx::new_test();
    let r = ctx.record([], RecordOpenness::Closed);
    let s = ctx.record([], RecordOpenness::Open);
    let int = ctx.basic(Basic::Int);
    let pair = ctx.product(&int, &int);
    let arrow = ctx.arrow(&int, &int);
    for other in [int, pair, arrow] {
        assert_eq!(ctx.intersect(&r, &other), ctx.bottom());
        let union = ctx.union(&r, &other);
        assert_eq!(union.records, r.records);
    }
    let not_r = ctx.not(&r);
    assert_eq!(not_r.basics, ctx.basics.top());
    assert_eq!(not_r.products, ctx.products.top());
    assert_eq!(not_r.arrows, ctx.arrows.top());
    assert_eq!(ctx.union(&r, &not_r), ctx.top());
    assert_eq!(ctx.intersect(&r, &not_r), ctx.bottom());
    assert_eq!(ctx.diff(&r, &r), ctx.bottom());
    assert_eq!(ctx.not(&not_r), r);
    let union = ctx.union(&r, &s);
    assert_eq!(ctx.records.lazy(union.records), s.records);
    assert_eq!(ctx.records.high(union.records), ctx.records.top());
    let both = ctx.intersect(&r, &s);
    assert_ne!(both.records, ctx.records.bottom());
    assert_eq!(both.basics, ctx.basics.bottom());
}

#[test]
fn record_rendering_shows_presence_openness_and_nested_values() {
    let mut ctx = Ctx::new_test();
    let empty = ctx.record([], RecordOpenness::Closed);
    let any = ctx.record([], RecordOpenness::Open);
    assert_eq!(ctx.display(&empty).to_string(), "{}");
    assert_eq!(ctx.display(&any).to_string(), "{ ... }");
    let int = ctx.basic(Basic::Int);
    let record = ctx.record(
        [
            ("x", FieldType::required(int)),
            ("y", FieldType::optional(empty)),
            ("z", ctx.absent_field()),
        ],
        RecordOpenness::Open,
    );
    let label = "{ x: Int, y?: {}, z?: ⊥, ... }";
    let before = crate::testing::type_node_count(&ctx);
    assert_eq!(ctx.display(&record).to_string(), label);
    assert_eq!(
        ctx.tree(&record).to_string(),
        format!("records\n  {label}\n    1 ⊤")
    );
    assert_eq!(crate::testing::type_node_count(&ctx), before);
    let mut nested = empty;
    for _ in 0..8 {
        nested = ctx.record([("x", FieldType::required(nested))], RecordOpenness::Closed);
    }
    assert!(ctx.display(&nested).to_string().contains("..."));
}

#[test]
fn record_definitions_reject_hidden_undeclared_variables() {
    let mut ctx = Ctx::new_test();
    let free = ctx.var(Var::Free(0));
    let bound = ctx.var(Var::Bound(0));
    let undefined = ctx.new_def_id();
    let reference = ctx.reference(undefined, vec![bound]);
    for value in [free, bound, reference] {
        let body = ctx.record([("x", FieldType::optional(value))], RecordOpenness::Open);
        assert_definition_rejected(&mut ctx, vec![], body);
        let complement = ctx.not(&body);
        assert_definition_rejected(&mut ctx, vec![], complement);
    }
}

#[test]
fn display_renders_each_kind() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let pair = ctx.product(&int, &string);
    let arrow = ctx.arrow(&int, &string);
    let either = ctx.union(&pair, &arrow);
    assert_eq!(
        ctx.display(&either).to_string(),
        "((Int x Str) | (Int -> Str))"
    );
}

#[test]
fn display_caps_recursive_expansion() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let mut nested = int;
    for _ in 0..6 {
        nested = ctx.product(&nested, &int);
    }
    assert!(ctx.display(&nested).to_string().contains("..."));
}

#[test]
fn display_terminals_use_symbols() {
    let ctx = Ctx::new_test();
    assert_eq!(ctx.display(&ctx.top()).to_string(), "⊤");
    assert_eq!(ctx.display(&ctx.bottom()).to_string(), "⊥");
}

#[test]
fn display_collapses_identical_kind_fields() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    assert_eq!(ctx.display(&alpha).to_string(), "α0");
}

#[test]
fn display_renders_reference_arguments_compactly() {
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(Var::Free(0));
    let def = ctx.new_def_id();
    let reference = ctx.reference(def.clone(), vec![alpha]);
    assert_eq!(ctx.display(&reference).to_string(), format!("{def}(α0)"));
}

#[test]
fn tree_renders_bottom_without_a_field_header() {
    let ctx = Ctx::new_test();
    assert_eq!(ctx.tree(&ctx.bottom()).to_string(), "⊥");
}

#[test]
fn tree_omits_bottom_fields() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    assert_eq!(ctx.tree(&int).to_string(), "basics\n  Int\n    1 ⊤");
}

#[test]
fn tree_renders_each_kind_under_its_header() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let string = ctx.basic(Basic::Str);
    let pair = ctx.product(&int, &string);
    let arrow = ctx.arrow(&int, &string);
    let either = ctx.union(&pair, &arrow);
    assert_eq!(
        ctx.tree(&either).to_string(),
        "products\n  (Int x Str)\n    1 ⊤\narrows\n  (Int -> Str)\n    1 ⊤"
    );
}

#[test]
fn complement_laws_hold_per_field() {
    let mut ctx = Ctx::new_test();
    let t = ctx.var(Var::Free(0));
    let not_t = ctx.not(&t);

    let either = ctx.union(&t, &not_t);
    assert_eq!(either.basics, ctx.basics.top());
    assert_eq!(either.products, ctx.products.top());
    assert_eq!(either.arrows, ctx.arrows.top());
    assert_eq!(either.records, ctx.records.top());

    let both = ctx.intersect(&t, &not_t);
    assert_eq!(both.basics, ctx.basics.bottom());
    assert_eq!(both.products, ctx.products.bottom());
    assert_eq!(both.arrows, ctx.arrows.bottom());
    assert_eq!(both.records, ctx.records.bottom());
}

#[test]
fn top_and_bottom_laws() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let top = ctx.top();
    let bottom = ctx.bottom();

    let all = ctx.union(&int, &top);
    assert_eq!(all.basics, ctx.basics.top());
    assert_eq!(all.products, ctx.products.top());
    assert_eq!(all.arrows, ctx.arrows.top());
    assert_eq!(all.records, ctx.records.top());

    let same = ctx.intersect(&int, &top);
    assert_eq!(same, int);

    let nothing = ctx.intersect(&int, &bottom);
    assert_eq!(nothing.basics, ctx.basics.bottom());
    assert_eq!(nothing.products, ctx.products.bottom());
    assert_eq!(nothing.arrows, ctx.arrows.bottom());
    assert_eq!(nothing.records, ctx.records.bottom());
}

#[test]
fn derived_pairwise_queries_follow_conjunctions() {
    let int = &Basic::Int;
    let string = &Basic::Str;
    assert!(int.is_subtype_of(int));
    assert!(!int.is_subtype_of(string));
    assert!(int.overlaps(int));
    assert!(!int.overlaps(string));
}

#[test]
fn conjunctions_of_unrelated_basics() {
    let int = &Basic::Int;
    let string = &Basic::Str;
    let boolean = &Basic::Bool;
    assert!(Basic::conjunction_is_empty(&[int, string], &[]));
    assert!(Basic::conjunction_is_empty(&[int], &[int]));
    assert!(!Basic::conjunction_is_empty(&[int], &[string]));
    assert!(!Basic::conjunction_is_empty(&[], &[int, string]));
    assert!(Basic::conjunction_is_empty(&[], &[int, string, boolean]));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    #[test]
    fn regrouped_unions_agree(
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
        assert_structurally_equal(&mut ctx, &left, &right);
    }

    #[test]
    fn evaluation_is_deterministic(e in arb_expr(4)) {
        let mut ctx = Ctx::new_test();
        let first = e.eval(&mut ctx);
        let second = e.eval(&mut ctx);
        prop_assert_eq!(first, second);
    }

    #[test]
    fn intersection_commutes(a in arb_expr(3), b in arb_expr(3)) {
        let mut ctx = Ctx::new_test();
        let ea = a.eval(&mut ctx);
        let eb = b.eval(&mut ctx);
        let ab = ctx.intersect(&ea, &eb);
        let ba = ctx.intersect(&eb, &ea);
        assert_structurally_equal(&mut ctx, &ab, &ba);
    }
}
