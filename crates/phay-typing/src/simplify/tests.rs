use super::*;
use crate::testing::{Basic, Ctx, Var, arb_expr, type_node_count};
use crate::types::FieldType;
use proptest::prelude::*;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Numeric {
    Int,
    Number,
    Other,
}

impl std::fmt::Display for Numeric {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Int => "Int",
            Self::Number => "Number",
            Self::Other => "Other",
        })
    }
}

impl crate::types::TypeBasic for Numeric {
    fn conjunction_is_empty(positive: &[&Self], negative: &[&Self]) -> bool {
        Self::containment_conjunction_is_empty(
            positive,
            negative,
            &[Self::Int, Self::Number, Self::Other],
            |a, b| a == b || matches!((a, b), (Self::Int, Self::Number)),
        )
    }
}

struct NumericConfig;
impl TypeConfig for NumericConfig {
    type Label = &'static str;
    type Var = Var;
    type Basic = Numeric;
    type DefId = crate::testing::Name;
    type Vars = crate::testing::TestVars;
    type Defs = crate::testing::TestDefs;
}

fn check(context: &mut Ctx, original: Dnfs, expected: Dnfs) -> Dnfs {
    let result = context.simplify(&original);
    assert!(context.is_equivalent(&original, &result));
    assert_eq!(result, expected);
    result
}

#[test]
#[should_panic(expected = "reference to an undefined definition")]
fn reached_undefined_record_values_follow_the_semantic_check_contract() {
    let mut ctx = Ctx::new_test();
    let unknown = ctx.new_def_id();
    let reference = ctx.reference(unknown, vec![]);
    let record = ctx.record(
        [("x", crate::types::FieldType::optional(reference))],
        crate::types::RecordOpenness::Open,
    );
    ctx.simplify(&record);
}

#[test]
#[should_panic(expected = "reference argument count differs from the definition's arity")]
fn reached_wrong_arity_record_values_are_rejected() {
    let mut ctx = Ctx::new_test();
    let id = ctx.new_def_id();
    ctx.define(id.clone(), vec![Var::Bound(0)], ctx.top());
    let reference = ctx.reference(id, vec![]);
    let record = ctx.record(
        [("x", FieldType::optional(reference))],
        RecordOpenness::Open,
    );
    ctx.simplify(&record);
}

#[test]
fn record_empty_fields_and_defaults_respect_presence_and_openness() {
    let mut ctx = Ctx::new_test();
    let bottom = ctx.bottom();
    let top = ctx.top();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let impossible = ctx.intersect(&int, &str_);
    let empty = ctx.record([], RecordOpenness::Closed);
    let universe = Dnfs {
        records: top.records,
        ..bottom
    };
    let open = ctx.record([], RecordOpenness::Open);
    check(&mut ctx, open, universe);
    check(&mut ctx, empty, empty);
    for openness in [RecordOpenness::Open, RecordOpenness::Closed] {
        for value in [bottom, impossible] {
            let required = ctx.record([("x", FieldType::required(value))], openness);
            check(&mut ctx, required, bottom);
            let negative = ctx.not(&required);
            check(&mut ctx, negative, top);
            let optional = ctx.record([("x", FieldType::optional(value))], openness);
            let absent = ctx.record([("x", ctx.absent_field())], openness);
            let expected = if openness == RecordOpenness::Open {
                absent
            } else {
                empty
            };
            let result = check(&mut ctx, optional, expected);
            assert!(!ctx.is_equivalent(&result, &bottom));
        }
        let optional_top = ctx.record([("x", FieldType::optional(top))], openness);
        let expected = if openness == RecordOpenness::Open {
            universe
        } else {
            optional_top
        };
        check(&mut ctx, optional_top, expected);
        let required_top = ctx.record([("x", FieldType::required(top))], openness);
        check(&mut ctx, required_top, required_top);
        assert!(!ctx.is_equivalent(&required_top, &universe));
    }
    let excludes_record = ctx.not(&open);
    let not_universe = ctx.not(&universe);
    check(&mut ctx, excludes_record, not_universe);
    // Record-kind top is not the full default value type of an open field.
    let nested = ctx.record([("x", FieldType::optional(open))], RecordOpenness::Open);
    let expected = ctx.record([("x", FieldType::optional(universe))], RecordOpenness::Open);
    check(&mut ctx, nested, expected);
    assert!(!ctx.is_equivalent(&expected, &open));
}

#[test]
fn record_fields_simplify_all_value_kinds_and_restore_atom_order() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let impossible = ctx.intersect(&int, &str_);
    let absorbed = ctx.union(&int, &impossible);
    let pair = ctx.product(&absorbed, &int);
    let arrow = ctx.arrow(&absorbed, &pair);
    let inner = ctx.record(
        [("x", FieldType::optional(impossible))],
        RecordOpenness::Closed,
    );
    let first = ctx.union(&absorbed, &pair);
    let second = ctx.union(&arrow, &inner);
    let values = ctx.union(&first, &second);
    let old = ctx.record(
        [("value", FieldType::required(values))],
        RecordOpenness::Open,
    );
    let tag = ctx.var(Var::Bound(0));
    let guarded = ctx.intersect(&old, &tag);
    let not_tag = ctx.not(&tag);
    let expression = ctx.union(&guarded, &not_tag);
    // Intern the rewritten atom after the original node and its children.
    let pair = ctx.product(&int, &int);
    let arrow = ctx.arrow(&int, &pair);
    let inner = ctx.record([], RecordOpenness::Closed);
    let first = ctx.union(&int, &pair);
    let second = ctx.union(&arrow, &inner);
    let values = ctx.union(&first, &second);
    let expected = ctx.record(
        [("value", FieldType::required(values))],
        RecordOpenness::Open,
    );
    check(&mut ctx, old, expected);
    let result = ctx.simplify(&expression);
    assert!(ctx.is_equivalent(&expression, &result));
}

#[test]
fn record_boolean_redundancy_is_reduced_without_erasing_existence() {
    for reverse in [false, true] {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let (narrow, wide) = if reverse {
            let wide = ctx.record([("x", FieldType::optional(int))], RecordOpenness::Open);
            (
                ctx.record([("x", FieldType::required(int))], RecordOpenness::Closed),
                wide,
            )
        } else {
            let narrow = ctx.record([("x", FieldType::required(int))], RecordOpenness::Closed);
            (
                narrow,
                ctx.record([("x", FieldType::optional(int))], RecordOpenness::Open),
            )
        };
        let union = ctx.union(&narrow, &wide);
        check(&mut ctx, union, wide);
        let intersection = ctx.intersect(&narrow, &wide);
        check(&mut ctx, intersection, narrow);
        let difference = ctx.diff(&narrow, &wide);
        let bottom = ctx.bottom();
        check(&mut ctx, difference, bottom);
        let all = ctx.record([], RecordOpenness::Open);
        let empty = ctx.record([], RecordOpenness::Closed);
        let nonempty = ctx.diff(&all, &empty);
        let result = ctx.simplify(&nonempty);
        assert!(ctx.is_equivalent(&nonempty, &result));
        assert!(!ctx.is_equivalent(&result, &all));
        assert!(!ctx.is_subtype(&empty, &result));
        let nested = ctx.record(
            [("nested", FieldType::required(nonempty))],
            RecordOpenness::Closed,
        );
        let result = ctx.simplify(&nested);
        assert!(ctx.is_equivalent(&nested, &result));
        let bad = ctx.record(
            [("nested", FieldType::required(empty))],
            RecordOpenness::Closed,
        );
        assert!(!ctx.is_subtype(&bad, &result));
    }
}

#[test]
fn record_outer_and_nested_variables_keep_shared_assignments() {
    let mut ctx = Ctx::new_test();
    let a = ctx.var(Var::Free(0));
    let b = ctx.var(Var::Bound(0));
    let not_a = ctx.not(&a);
    let int = ctx.basic(Basic::Int);
    let record = ctx.record(
        [
            ("x", FieldType::required(not_a)),
            ("y", FieldType::optional(b)),
        ],
        RecordOpenness::Open,
    );
    let positive = ctx.intersect(&a, &record);
    let negative = ctx.intersect(&not_a, &record);
    let expression = ctx.union(&positive, &negative);
    let mut simplifier = Simplifier::default();
    for original in [positive, negative, expression, record] {
        let result = simplifier.simplify(&mut ctx, &original);
        assert!(ctx.is_equivalent(&original, &result));
        for replacement in [ctx.bottom(), ctx.top(), int, record] {
            let mut sigma = crate::poly::Substitution::new();
            sigma.bind(Var::Free(0), replacement);
            sigma.bind(Var::Bound(0), int);
            let before = ctx.substitute(&sigma, &original);
            let after = ctx.substitute(&sigma, &result);
            assert!(ctx.is_equivalent(&before, &after));
        }
    }
    assert!(!ctx.is_equivalent(&positive, &record));
}

#[test]
fn recursive_record_arguments_simplify_without_changing_shared_definitions() {
    let mut ctx = Ctx::new_test();
    let formal = ctx.var(Var::Bound(0));
    let id = ctx.new_def_id();
    let tail = ctx.reference(id.clone(), vec![formal]);
    let body = ctx.record(
        [
            ("value", FieldType::required(formal)),
            ("next", FieldType::optional(tail)),
        ],
        RecordOpenness::Closed,
    );
    ctx.define(id.clone(), vec![Var::Bound(0)], body);
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let either = ctx.union(&int, &str_);
    let argument = ctx.intersect(&either, &int);
    let reference = ctx.reference(id.clone(), vec![argument]);
    let result = ctx.simplify(&reference);
    assert!(ctx.is_equivalent(&reference, &result));
    match ctx.records.node_atom(result.records) {
        RecordAtom::Ref(actual, args) => {
            assert_eq!(actual, &id);
            assert_eq!(args, &[int]);
        }
        _ => panic!("recursive record body must not be inlined"),
    }
    assert_eq!(ctx.definition(&id), Some((vec![Var::Bound(0)], body)));
    let empty_id = ctx.new_def_id();
    let empty_ref = ctx.reference(empty_id.clone(), vec![]);
    let empty_body = ctx.record(
        [("next", FieldType::required(empty_ref))],
        RecordOpenness::Open,
    );
    ctx.define(empty_id.clone(), vec![], empty_body);
    assert_eq!(ctx.simplify(&empty_ref), ctx.bottom());
    assert_eq!(ctx.definition(&empty_id), Some((vec![], empty_body)));
    let empty = ctx.record([], RecordOpenness::Closed);
    ctx.define(empty_id, vec![], empty);
    let result = ctx.simplify(&empty_ref);
    assert!(ctx.is_equivalent(&result, &empty));
}

#[test]
fn terminals_and_unchanged_atoms_are_reused() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let free = ctx.var(Var::Free(0));
    let fixed = ctx.var(Var::Bound(0));
    for ty in [ctx.bottom(), ctx.top(), int, free, fixed] {
        assert_eq!(ctx.simplify(&ty), ty);
    }
}

#[test]
fn empty_products_and_their_complements_collapse() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let impossible = ctx.intersect(&int, &str_);
    let bottom = ctx.bottom();
    let top = ctx.top();
    check(&mut ctx, impossible, bottom);
    for (a, b) in [
        (bottom, int),
        (int, bottom),
        (impossible, int),
        (int, impossible),
    ] {
        let pair = ctx.product(&a, &b);
        check(&mut ctx, pair, bottom);
        let negative = ctx.not(&pair);
        check(&mut ctx, negative, top);
    }
}

#[test]
fn kind_universes_do_not_become_global_top() {
    let mut ctx = Ctx::new_test();
    let bottom = ctx.bottom();
    let top = ctx.top();
    let int = ctx.basic(Basic::Int);
    let mut product_top = bottom;
    product_top.products = top.products;
    let pair = ctx.product(&top, &top);
    check(&mut ctx, pair, product_top);
    let mut arrow_top = bottom;
    arrow_top.arrows = top.arrows;
    for (a, b) in [(bottom, int), (bottom, top), (bottom, bottom)] {
        let arrow = ctx.arrow(&a, &b);
        check(&mut ctx, arrow, arrow_top);
    }
    let str_ = ctx.basic(Basic::Str);
    let bool_ = ctx.basic(Basic::Bool);
    let either = ctx.union(&int, &str_);
    let basics = ctx.union(&either, &bool_);
    let mut basic_top = bottom;
    basic_top.basics = top.basics;
    check(&mut ctx, basics, basic_top);
    let diverging = ctx.arrow(&top, &bottom);
    let result = ctx.simplify(&diverging);
    assert!(ctx.is_equivalent(&diverging, &result));
    assert!(!ctx.is_equivalent(&result, &bottom));
    assert!(!ctx.is_equivalent(&result, &arrow_top));
    // A top codomain does not eliminate the domain-coverage requirement.
    let constrained = ctx.arrow(&int, &top);
    let result = ctx.simplify(&constrained);
    assert!(ctx.is_equivalent(&result, &constrained));
    assert!(!ctx.is_equivalent(&result, &arrow_top));
}

#[test]
fn constructor_components_are_simplified_and_new_atom_order_is_restored() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let bool_ = ctx.basic(Basic::Bool);
    let str_ = ctx.basic(Basic::Str);
    let impossible = ctx.intersect(&str_, &bool_);
    let absorbed = ctx.union(&int, &impossible);
    let old_pair = ctx.product(&absorbed, &bool_);
    let expected_pair = ctx.product(&int, &bool_);
    assert_ne!(old_pair, expected_pair);
    check(&mut ctx, old_pair, expected_pair);
    let old_arrow = ctx.arrow(&absorbed, &old_pair);
    let expected_arrow = ctx.arrow(&int, &expected_pair);
    check(&mut ctx, old_arrow, expected_arrow);
    // Replacing an early constructor atom with an already/later-interned
    // simplified atom cannot assume its stored children still follow it.
    let tag = ctx.var(Var::Bound(0));
    let early = ctx.product(&absorbed, &int);
    let expression = ctx.union(&early, &tag);
    let result = ctx.simplify(&expression);
    assert!(ctx.is_equivalent(&expression, &result));
}

#[test]
fn semantic_subsumption_removes_union_and_intersection_parts() {
    for reverse in [false, true] {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let str_ = ctx.basic(Basic::Str);
        let bool_ = ctx.basic(Basic::Bool);
        let numbers = ctx.union(&int, &str_);
        let (narrow, wide) = if reverse {
            let wide = ctx.product(&numbers, &bool_);
            (ctx.product(&int, &bool_), wide)
        } else {
            let narrow = ctx.product(&int, &bool_);
            (narrow, ctx.product(&numbers, &bool_))
        };
        let union = ctx.union(&narrow, &wide);
        check(&mut ctx, union, wide);
        let intersection = ctx.intersect(&narrow, &wide);
        check(&mut ctx, intersection, narrow);
        let difference = ctx.diff(&narrow, &wide);
        let bottom = ctx.bottom();
        check(&mut ctx, difference, bottom);
    }
}

#[test]
fn semantic_basic_containment_uses_the_consumers_predicate() {
    let mut ctx =
        TypeContext::<NumericConfig>::new(crate::testing::TestVars, crate::testing::TestDefs);
    let int = ctx.basic(Numeric::Int);
    let number = ctx.basic(Numeric::Number);
    let union = ctx.union(&int, &number);
    assert_eq!(ctx.simplify(&union), number);
    let intersection = ctx.intersect(&int, &number);
    assert_eq!(ctx.simplify(&intersection), int);
    let difference = ctx.diff(&int, &number);
    assert_eq!(ctx.simplify(&difference), ctx.bottom());
    let difference = ctx.diff(&number, &int);
    let result = ctx.simplify(&difference);
    assert!(ctx.is_equivalent(&difference, &result));
    assert!(!ctx.is_equivalent(&result, &ctx.bottom()));
}

#[test]
fn shared_children_are_not_simplified_under_path_assumptions() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let impossible = ctx.intersect(&int, &str_);
    let mut simplifier = Simplifier::default();
    assert_eq!(simplifier.simplify(&mut ctx, &impossible), ctx.bottom());
    assert_eq!(simplifier.simplify(&mut ctx, &str_), str_);
    let positive = ctx.var(Var::Free(0));
    let negative = ctx.not(&positive);
    let first = ctx.intersect(&positive, &int);
    let second = ctx.intersect(&negative, &str_);
    let expression = ctx.union(&first, &second);
    let result = simplifier.simplify(&mut ctx, &expression);
    assert!(ctx.is_equivalent(&expression, &result));
    assert!(!ctx.is_equivalent(&result, &int));
    assert!(!ctx.is_equivalent(&result, &str_));
}

#[test]
fn all_three_branches_and_both_variable_polarities_are_preserved() {
    let mut ctx = Ctx::new_test();
    let a = ctx.var(Var::Free(0));
    let b = ctx.var(Var::Bound(0));
    let int = ctx.basic(Basic::Int);
    let bool_ = ctx.basic(Basic::Bool);
    let negative = ctx.not(&a);
    let high = ctx.intersect(&a, &int);
    let low = ctx.intersect(&negative, &bool_);
    let lazy = ctx.product(&b, &int);
    let with_lazy = ctx.union(&high, &lazy);
    let original = ctx.union(&with_lazy, &low);
    let result = ctx.simplify(&original);
    assert!(ctx.is_equivalent(&original, &result));
    for a_value in [ctx.bottom(), ctx.top(), int] {
        let mut sigma = crate::poly::Substitution::new();
        sigma.bind(Var::Free(0), a_value);
        sigma.bind(Var::Bound(0), bool_);
        let original = ctx.substitute(&sigma, &original);
        let result = ctx.substitute(&sigma, &result);
        assert!(ctx.is_equivalent(&original, &result));
    }
}

#[test]
fn dead_constructor_components_do_not_resolve_undefined_references() {
    let mut ctx = Ctx::new_test();
    let id = ctx.new_def_id();
    let reference = ctx.reference(id.clone(), vec![]);
    let bottom = ctx.bottom();
    let top = ctx.top();
    let pair = ctx.product(&bottom, &reference);
    assert_eq!(ctx.simplify(&pair), bottom);
    let pair = ctx.product(&reference, &bottom);
    assert_eq!(ctx.simplify(&pair), bottom);
    let arrow = ctx.arrow(&bottom, &reference);
    let mut arrow_top = bottom;
    arrow_top.arrows = top.arrows;
    assert_eq!(ctx.simplify(&arrow), arrow_top);
    for fields in [
        [
            ("undefined", FieldType::required(reference)),
            ("empty", FieldType::required(bottom)),
        ],
        [
            ("empty", FieldType::required(bottom)),
            ("undefined", FieldType::required(reference)),
        ],
    ] {
        let record = ctx.record(fields, RecordOpenness::Open);
        assert_eq!(ctx.simplify(&record), bottom);
    }
    assert!(ctx.definition(&id).is_none());
}

#[test]
fn reference_arguments_change_without_inlining_or_mutating_recursive_bodies() {
    let mut ctx = Ctx::new_test();
    let formal = ctx.var(Var::Bound(0));
    let int = ctx.basic(Basic::Int);
    let nil = ctx.basic(Basic::Bool);
    let id = ctx.new_def_id();
    let tail = ctx.reference(id.clone(), vec![formal]);
    let pair = ctx.product(&formal, &tail);
    let body = ctx.union(&nil, &pair);
    ctx.define(id.clone(), vec![Var::Bound(0)], body);
    let either = ctx.union(&int, &nil);
    let argument = ctx.intersect(&either, &int);
    let reference = ctx.reference(id.clone(), vec![argument]);
    let result = ctx.simplify(&reference);
    assert!(ctx.is_equivalent(&reference, &result));
    match ctx.products.node_atom(result.products) {
        ProductAtom::Ref(actual_id, args) => {
            assert_eq!(actual_id, &id);
            assert_eq!(args, &[int]);
        }
        _ => panic!("recursive body must not be inlined"),
    }
    assert_eq!(ctx.definition(&id), Some((vec![Var::Bound(0)], body)));
}

#[test]
fn empty_recursive_types_collapse_and_later_calls_use_current_definitions() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let id = ctx.new_def_id();
    let reference = ctx.reference(id.clone(), vec![]);
    let body = ctx.product(&int, &reference);
    ctx.define(id.clone(), vec![], body);
    assert_eq!(ctx.simplify(&reference), ctx.bottom());
    assert_eq!(ctx.definition(&id), Some((vec![], body)));
    let top = ctx.top();
    ctx.define(id.clone(), vec![], top);
    assert_eq!(ctx.simplify(&reference), top);
    ctx.define(id.clone(), vec![], int);
    let result = ctx.simplify(&reference);
    assert!(ctx.is_equivalent(&result, &int));
    assert_eq!(ctx.definition(&id), Some((vec![], int)));
}

#[test]
fn one_session_shares_memoized_work_between_roots() {
    let mut ctx = Ctx::new_test();
    let a = ctx.var(Var::Bound(0));
    let int = ctx.basic(Basic::Int);
    let product = ctx.product(&a, &int);
    let arrow = ctx.arrow(&product, &product);
    let record = ctx.record(
        [
            ("x", FieldType::required(arrow)),
            ("y", FieldType::optional(arrow)),
        ],
        RecordOpenness::Closed,
    );
    let mut simplifier = Simplifier::default();
    let first = simplifier.simplify(&mut ctx, &record);
    let before = (
        simplifier.fields.len(),
        simplifier.containment.len(),
        type_node_count(&ctx),
    );
    assert_eq!(simplifier.simplify(&mut ctx, &record), first);
    assert_eq!(
        (
            simplifier.fields.len(),
            simplifier.containment.len(),
            type_node_count(&ctx)
        ),
        before
    );
    let expected = simplifier.types[&product];
    assert_eq!(simplifier.simplify(&mut ctx, &product), expected);
    assert_eq!(
        (
            simplifier.fields.len(),
            simplifier.containment.len(),
            type_node_count(&ctx)
        ),
        before
    );
}

#[test]
fn adversarial_large_empty_product_unions_collapse_without_expanding_paths() {
    for size in [32, 128, 512] {
        let mut ctx = Ctx::new_test();
        let (original, _) = crate::testing::empty_product_union(&mut ctx, size, None);
        let before = type_node_count(&ctx);
        assert_eq!(ctx.simplify(&original), ctx.bottom());
        assert!(type_node_count(&ctx) - before <= 8 * size);
    }
}

#[test]
fn adversarial_lazy_basic_union_keeps_unchanged_nodes_and_linear_paths() {
    let mut ctx = Ctx::new_test();
    let mut original = ctx.bottom();
    for i in (0..64).rev() {
        let var = ctx.var(Var::Bound(i));
        original = ctx.union(&var, &original);
    }
    // Limit this fixture to the basic kind: all variables remain arbitrary.
    original.products = ctx.products.bottom();
    original.arrows = ctx.arrows.bottom();
    let before = type_node_count(&ctx);
    let result = ctx.simplify(&original);
    assert_eq!(result, original);
    assert!(type_node_count(&ctx) - before <= 64 * 64 * 4);
    let mut paths = ctx.basics.paths(result.basics);
    let mut count = 0;
    while ctx.basics.next_path(&mut paths).is_some() {
        count += 1;
    }
    assert_eq!(count, 64);
}

#[test]
fn adversarial_shared_dag_with_exponential_paths_is_simplified_once_per_node() {
    for size in [8, 128, 512] {
        let mut ctx = Ctx::new_test();
        let atoms: Vec<_> = (0..=size).map(|i| ctx.var(Var::Bound(i))).collect();
        let mut root = atoms[size as usize].basics;
        for atom in atoms[..size as usize].iter().rev() {
            let guarded = ctx.basics.intersect(atom.basics, root);
            root = ctx.basics.union(guarded, root);
            assert_eq!(ctx.basics.high(root), ctx.basics.lazy(root));
        }
        if size == 8 {
            let mut cursor = ctx.basics.paths(root);
            let mut count = 0;
            while ctx.basics.next_path(&mut cursor).is_some() {
                count += 1;
            }
            assert_eq!(count, 1 << size);
        }
        let mut original = ctx.bottom();
        original.basics = root;
        let before = type_node_count(&ctx);
        let mut simplifier = Simplifier::default();
        let result = simplifier.simplify(&mut ctx, &original);
        let mut expected = ctx.bottom();
        expected.basics = atoms[size as usize].basics;
        assert_eq!(result, expected);
        assert_eq!(simplifier.fields.len(), size as usize + 1);
        assert!(type_node_count(&ctx) - before <= 64 * size as usize);
    }
}

#[test]
fn shared_record_dags_are_rewritten_once_per_node_without_path_expansion() {
    for size in [8, 64, 256] {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let atoms: Vec<_> = (0..size).map(|i| ctx.var(Var::Bound(i))).collect();
        let record = ctx.record([("x", FieldType::required(int))], RecordOpenness::Closed);
        let mut root = record.records;
        for atom in atoms.iter().rev() {
            let guarded = ctx.records.intersect(atom.records, root);
            root = ctx.records.union(guarded, root);
            assert_eq!(ctx.records.high(root), ctx.records.lazy(root));
        }
        let original = Dnfs {
            records: root,
            ..ctx.bottom()
        };
        let before = type_node_count(&ctx);
        let mut simplifier = Simplifier::default();
        assert_eq!(simplifier.simplify(&mut ctx, &original), record);
        assert_eq!(simplifier.fields.len(), size as usize + 2); // guards, record, Int
        assert!(type_node_count(&ctx) - before <= 64 * size as usize);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn simplifying_finite_types_preserves_semantics_and_introduces_no_variables(expr in arb_expr(3)) {
        let mut ctx = Ctx::new_test();
        let original = expr.eval(&mut ctx);
        let variables = ctx.all_vars(&original);
        let result = ctx.simplify(&original);
        prop_assert!(ctx.is_equivalent(&original, &result));
        prop_assert!(ctx.all_vars(&result).iter().all(|var| variables.contains(var)));
        let again = ctx.simplify(&result);
        prop_assert!(ctx.is_equivalent(&again, &original));
    }
}
