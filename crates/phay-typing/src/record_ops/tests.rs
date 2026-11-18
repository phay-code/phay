use super::*;
use crate::bdd::{Bdd, BddContext};
use crate::testing::records::{Type, Value, ValueKind, arb_flat_type, flat_values};
use crate::testing::{Basic, Ctx, Var, assert_semantically_equal, type_node_count};
use crate::types::{BasicAtom, ProductAtom};
use proptest::prelude::*;

fn required(ctx: &mut Ctx, value: Dnfs) -> Dnfs {
    ctx.record([("x", FieldType::required(value))], RecordOpenness::Closed)
}

fn equal_field(ctx: &mut Ctx, actual: FieldType, expected: FieldType) {
    assert_eq!(actual.allows_absence, expected.allows_absence);
    assert_semantically_equal(ctx, &actual.value_type, &expected.value_type);
}

#[test]
fn projection_distinguishes_presence_absence_and_no_possible_record() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let required = required(&mut ctx, int);
    let optional = ctx.record([("x", FieldType::optional(str_))], RecordOpenness::Closed);
    let empty = ctx.record([], RecordOpenness::Closed);
    let open = ctx.record([], RecordOpenness::Open);
    for (source, expected) in [
        (required, FieldType::required(int)),
        (optional, FieldType::optional(str_)),
        (empty, ctx.absent_field()),
        (open, FieldType::optional(ctx.top())),
        (ctx.bottom(), FieldType::required(ctx.bottom())),
    ] {
        let projected = ctx.record_project(&source, &"x").unwrap();
        equal_field(&mut ctx, projected, expected);
    }
    let either = ctx.union(&required, &optional);
    let expected = FieldType::optional(ctx.union(&int, &str_));
    let actual = ctx.record_project(&either, &"x").unwrap();
    equal_field(&mut ctx, actual, expected);
    let unknown = ctx.new_def_id();
    let unknown = ctx.reference(unknown, vec![]);
    let optional = ctx.record(
        [("x", FieldType::optional(unknown))],
        RecordOpenness::Closed,
    );
    assert_eq!(
        ctx.record_project(&optional, &"x").unwrap(),
        FieldType::optional(unknown)
    );
}

#[test]
fn field_values_can_contain_pairs_functions_and_all_other_value_kinds() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let pair = ctx.product(&int, &str_);
    let function = ctx.arrow(&int, &str_);
    let either = ctx.union(&pair, &function);
    let source = required(&mut ctx, either);
    let projected = ctx.record_project(&source, &"x").unwrap();
    equal_field(&mut ctx, projected, FieldType::required(either));
    let updated = ctx.record_update(&source, "x", &ctx.top()).unwrap();
    let projected = ctx.record_project(&updated, &"x").unwrap();
    let top = ctx.top();
    equal_field(&mut ctx, projected, FieldType::required(top));
}

#[test]
fn raw_and_simplified_operation_results_render_presence_and_defaults() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let source = ctx.record([("x", FieldType::optional(int))], RecordOpenness::Closed);
    let updated = ctx.record_update(&source, "x", &str_).unwrap();
    let deleted = ctx.record_delete(&source, &"x").unwrap();
    let simplified = ctx.simplify(&deleted);
    let open = ctx.record([], RecordOpenness::Open);
    let open_deleted = ctx.record_delete(&open, &"x").unwrap();
    let open_simplified = ctx.simplify(&open_deleted);
    let optional = ctx.record([("x", FieldType::optional(str_))], RecordOpenness::Closed);
    let merged = ctx.record_concat(&source, &optional).unwrap();
    let merged = ctx.simplify(&merged);
    let before = type_node_count(&ctx);
    for (ty, text) in [
        (source, "{ x?: Int }"),
        (updated, "{ x: Str }"),
        (deleted, "{ x?: ⊥ }"),
        (simplified, "{}"),
        (open_deleted, "{ x?: ⊥, ... }"),
        (open_simplified, "{ x?: ⊥, ... }"),
        (merged, "{ x?: Int | Str }"),
    ] {
        assert_eq!(ctx.display(&ty).to_string(), text);
        assert!(ctx.tree(&ty).to_string().starts_with("records\n"));
    }
    assert_eq!(type_node_count(&ctx), before);
}

#[test]
fn simplified_operation_results_keep_nested_exclusions_and_recursive_names() {
    let mut ctx = Ctx::new_test();
    let all = ctx.record([], RecordOpenness::Open);
    let empty = ctx.record([], RecordOpenness::Closed);
    let nonempty = ctx.diff(&all, &empty);
    let source = ctx.record(
        [("nested", FieldType::required(nonempty))],
        RecordOpenness::Closed,
    );
    let merged = ctx.record_concat(&source, &empty).unwrap();
    let simplified = ctx.simplify(&merged);
    assert!(ctx.is_equivalent(&merged, &simplified));
    assert!(ctx.display(&merged).to_string().contains("~{}"));
    assert!(ctx.display(&simplified).to_string().contains("~{}"));
    let widened = ctx.record_concat(&nonempty, &empty).unwrap();
    let simplified = ctx.simplify(&widened);
    assert!(ctx.is_equivalent(&widened, &simplified));
    // Simplification preserves the operation's upper bound; it cannot
    // recover an existence requirement that concatenation already dropped.
    assert!(ctx.is_equivalent(&simplified, &all));
    assert!(!ctx.is_equivalent(&simplified, &nonempty));

    let def = ctx.new_def_id();
    let recursive = ctx.reference(def.clone(), vec![]);
    let body = ctx.record(
        [("next", FieldType::optional(recursive))],
        RecordOpenness::Closed,
    );
    ctx.define(def.clone(), vec![], body);
    let source = ctx.record(
        [("nested", FieldType::required(recursive))],
        RecordOpenness::Closed,
    );
    let int = ctx.basic(Basic::Int);
    let updated = ctx.record_update(&source, "x", &int).unwrap();
    let simplified = ctx.simplify(&updated);
    let expected = format!("{{ nested: {def}, x: Int }}");
    let before = type_node_count(&ctx);
    for ty in [updated, simplified] {
        assert_eq!(ctx.display(&ty).to_string(), expected);
        assert!(ctx.tree(&ty).to_string().contains(&expected));
    }
    assert_eq!(type_node_count(&ctx), before);
    assert_eq!(ctx.definition(&def), Some((vec![], body)));
}

#[test]
fn exclusions_are_decomposed_before_projection_or_transformation() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let values = ctx.union(&int, &str_);
    let broad = required(&mut ctx, values);
    let only_int = required(&mut ctx, int);
    let refined = ctx.diff(&broad, &only_int);
    let projected = ctx.record_project(&refined, &"x").unwrap();
    equal_field(&mut ctx, projected, FieldType::required(str_));
    let updated = ctx.record_update(&refined, "y", &int).unwrap();
    let expected = ctx.record(
        [
            ("x", FieldType::required(str_)),
            ("y", FieldType::required(int)),
        ],
        RecordOpenness::Closed,
    );
    assert_semantically_equal(&mut ctx, &updated, &expected);
    let optional = ctx.record([("x", FieldType::optional(int))], RecordOpenness::Closed);
    let missing = ctx.diff(&optional, &only_int);
    let projected = ctx.record_project(&missing, &"x").unwrap();
    let absent = ctx.absent_field();
    equal_field(&mut ctx, projected, absent);
}

#[test]
fn update_inserts_replaces_and_preserves_other_fields_without_mutation() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    for openness in [RecordOpenness::Open, RecordOpenness::Closed] {
        let source = ctx.record(
            [
                ("x", FieldType::optional(int)),
                ("y", FieldType::required(int)),
            ],
            openness,
        );
        let updated = ctx.record_update(&source, "x", &str_).unwrap();
        let expected = ctx.record(
            [
                ("x", FieldType::required(str_)),
                ("y", FieldType::required(int)),
            ],
            openness,
        );
        assert_semantically_equal(&mut ctx, &updated, &expected);
        let inserted = ctx.record_update(&source, "new", &str_).unwrap();
        let expected = ctx.record(
            [
                ("x", FieldType::optional(int)),
                ("y", FieldType::required(int)),
                ("new", FieldType::required(str_)),
            ],
            openness,
        );
        assert_semantically_equal(&mut ctx, &inserted, &expected);
        let projected = ctx.record_project(&source, &"x").unwrap();
        equal_field(&mut ctx, projected, FieldType::optional(int));
    }
}

#[test]
fn deletion_requires_absence_even_for_unmentioned_open_fields() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    for openness in [RecordOpenness::Open, RecordOpenness::Closed] {
        let source = ctx.record(
            [
                ("x", FieldType::required(int)),
                ("y", FieldType::optional(int)),
            ],
            openness,
        );
        let deleted = ctx.record_delete(&source, &"x").unwrap();
        let expected = ctx.record(
            [("x", ctx.absent_field()), ("y", FieldType::optional(int))],
            openness,
        );
        assert_semantically_equal(&mut ctx, &deleted, &expected);
        let again = ctx.record_delete(&deleted, &"x").unwrap();
        assert_semantically_equal(&mut ctx, &again, &deleted);
        let new = ctx.record_delete(&source, &"new").unwrap();
        let projected = ctx.record_project(&new, &"new").unwrap();
        let absent = ctx.absent_field();
        equal_field(&mut ctx, projected, absent);
    }
}

#[test]
fn concatenation_is_right_biased_and_optional_right_fields_fall_back_left() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    for left_absent in [false, true] {
        let left = ctx.record(
            [(
                "x",
                FieldType {
                    value_type: int,
                    allows_absence: left_absent,
                },
            )],
            RecordOpenness::Closed,
        );
        for right in [
            FieldType::required(str_),
            FieldType::optional(str_),
            ctx.absent_field(),
        ] {
            let right_ty = ctx.record([("x", right)], RecordOpenness::Closed);
            let actual = ctx.record_concat(&left, &right_ty).unwrap();
            let values = if right.allows_absence {
                ctx.union(&int, &right.value_type)
            } else {
                right.value_type
            };
            let expected = ctx.record(
                [(
                    "x",
                    FieldType {
                        value_type: values,
                        allows_absence: left_absent && right.allows_absence,
                    },
                )],
                RecordOpenness::Closed,
            );
            assert_semantically_equal(&mut ctx, &actual, &expected);
        }
    }
    let left = required(&mut ctx, int);
    let right = required(&mut ctx, str_);
    let actual = ctx.record_concat(&left, &right).unwrap();
    assert_semantically_equal(&mut ctx, &actual, &right);
    let reversed = ctx.record_concat(&right, &left).unwrap();
    assert_semantically_equal(&mut ctx, &reversed, &left);
    let open = ctx.record([], RecordOpenness::Open);
    let actual = ctx.record_concat(&left, &open).unwrap();
    let expected = ctx.record(
        [("x", FieldType::required(ctx.top()))],
        RecordOpenness::Open,
    );
    assert_semantically_equal(&mut ctx, &actual, &expected);
    let actual = ctx.record_concat(&open, &right).unwrap();
    let expected = ctx.record([("x", FieldType::required(str_))], RecordOpenness::Open);
    assert_semantically_equal(&mut ctx, &actual, &expected);
}

#[test]
fn unions_preserve_cross_field_correlations_when_distributing_operations() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let first = ctx.record(
        [
            ("x", FieldType::required(int)),
            ("y", FieldType::required(int)),
        ],
        RecordOpenness::Closed,
    );
    let second = ctx.record(
        [
            ("x", FieldType::required(str_)),
            ("y", FieldType::required(str_)),
        ],
        RecordOpenness::Closed,
    );
    let diagonal = ctx.union(&first, &second);
    let empty = ctx.record([], RecordOpenness::Closed);
    let merged = ctx.record_concat(&diagonal, &empty).unwrap();
    assert_semantically_equal(&mut ctx, &merged, &diagonal);
    let updated = ctx.record_update(&diagonal, "z", &int).unwrap();
    let cross = ctx.record(
        [
            ("x", FieldType::required(int)),
            ("y", FieldType::required(str_)),
            ("z", FieldType::required(int)),
        ],
        RecordOpenness::Closed,
    );
    assert!(!ctx.is_subtype(&cross, &updated));
}

#[test]
fn only_outer_existence_is_forgotten_and_operated_labels_are_explicit_first() {
    let mut ctx = Ctx::new_test();
    let all = ctx.record([], RecordOpenness::Open);
    let empty = ctx.record([], RecordOpenness::Closed);
    let nonempty = ctx.diff(&all, &empty);
    let deleted = ctx.record_delete(&nonempty, &"new").unwrap();
    assert!(ctx.is_subtype(&empty, &deleted)); // The deleted field can have been the only one.
    let expected = ctx.record([("new", ctx.absent_field())], RecordOpenness::Open);
    assert_semantically_equal(&mut ctx, &deleted, &expected);
    let merged = ctx.record_concat(&nonempty, &empty).unwrap();
    assert_semantically_equal(&mut ctx, &merged, &all); // Deliberate loss of outer existence.
    assert!(!ctx.is_equivalent(&merged, &nonempty));
    assert!(!ctx.is_subtype(&nonempty, &empty)); // Checking still sees that exclusion.
    let projected = ctx.record_project(&nonempty, &"another").unwrap();
    let top = ctx.top();
    equal_field(&mut ctx, projected, FieldType::optional(top));

    // Nested existence and negation stay in field values, not approximated.
    let nested = ctx.record(
        [("nested", FieldType::required(nonempty))],
        RecordOpenness::Closed,
    );
    let int = ctx.basic(Basic::Int);
    let updated = ctx.record_update(&nested, "x", &int).unwrap();
    let actual = ctx.record_project(&updated, &"nested").unwrap();
    equal_field(&mut ctx, actual, FieldType::required(nonempty));
    let deleted = ctx.record_delete(&updated, &"x").unwrap();
    let merged = ctx.record_concat(&nested, &empty).unwrap();
    for result in [deleted, merged] {
        let actual = ctx.record_project(&result, &"nested").unwrap();
        equal_field(&mut ctx, actual, FieldType::required(nonempty));
    }
    let bad = ctx.record(
        [
            ("nested", FieldType::required(empty)),
            ("x", FieldType::required(int)),
        ],
        RecordOpenness::Closed,
    );
    assert!(!ctx.is_subtype(&bad, &updated));
}

#[test]
fn impossible_records_are_discarded_before_overwriting_the_contradiction() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let first = required(&mut ctx, int);
    let second = required(&mut ctx, str_);
    let contradiction = ctx.intersect(&first, &second);
    let right = required(&mut ctx, int);
    for empty in [contradiction, ctx.bottom()] {
        let projected = ctx.record_project(&empty, &"x").unwrap();
        let impossible = FieldType::required(ctx.bottom());
        equal_field(&mut ctx, projected, impossible);
        let update = ctx.record_update(&empty, "x", &int).unwrap();
        let deletion = ctx.record_delete(&empty, &"x").unwrap();
        let merge_left = ctx.record_concat(&empty, &right).unwrap();
        let merge_right = ctx.record_concat(&right, &empty).unwrap();
        for result in [update, deletion, merge_left, merge_right] {
            assert!(ctx.is_equivalent(&result, &ctx.bottom()));
        }
    }
    let updated = ctx.record_update(&first, "x", &ctx.bottom()).unwrap();
    assert!(ctx.is_equivalent(&updated, &ctx.bottom()));
    let unknown = ctx.new_def_id();
    let unknown = ctx.reference(unknown, vec![]);
    let source = required(&mut ctx, unknown);
    // There can be no output, so these operations need not inspect the
    // unreachable required value (which has deliberately no definition).
    assert_eq!(
        ctx.record_update(&source, "x", &ctx.bottom()).unwrap(),
        ctx.bottom()
    );
    assert_eq!(
        ctx.record_concat(&source, &ctx.bottom()).unwrap(),
        ctx.bottom()
    );
}

#[test]
fn non_record_operands_are_errors_but_semantically_empty_non_record_portions_are_allowed() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let record = required(&mut ctx, int);
    let mixed = ctx.union(&int, &record);
    let empty_pair = ctx.product(&ctx.bottom(), &ctx.top());
    let allowed = ctx.union(&empty_pair, &record);
    assert!(ctx.record_project(&allowed, &"x").is_ok());
    for bad in [int, mixed, ctx.top()] {
        assert_eq!(
            ctx.record_project(&bad, &"x"),
            Err(RecordOperationError::NotRecord)
        );
        assert_eq!(
            ctx.record_update(&bad, "x", &int),
            Err(RecordOperationError::NotRecord)
        );
        assert_eq!(
            ctx.record_delete(&bad, &"x"),
            Err(RecordOperationError::NotRecord)
        );
        assert_eq!(
            ctx.record_concat(&bad, &record),
            Err(RecordOperationError::NotRecord)
        );
        assert_eq!(
            ctx.record_concat(&ctx.bottom(), &bad),
            Err(RecordOperationError::NotRecord)
        );
    }
}

#[test]
fn recursive_aliases_and_nested_variables_survive_operations_without_changing_definitions() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let alias = ctx.new_def_id();
    let p = ctx.var(Var::Bound(0));
    let recursive = ctx.reference(def.clone(), vec![p]);
    let body = ctx.record(
        [
            ("value", FieldType::required(p)),
            ("next", FieldType::optional(recursive)),
        ],
        RecordOpenness::Closed,
    );
    ctx.define(def.clone(), vec![Var::Bound(0)], body);
    ctx.define(alias.clone(), vec![Var::Bound(0)], recursive);
    let alpha = ctx.var(Var::Free(0));
    let instance = ctx.reference(alias, vec![alpha]);
    let outer = ctx.intersect(&instance, &alpha);
    let value = ctx.record_project(&outer, &"value").unwrap();
    equal_field(&mut ctx, value, FieldType::required(alpha));
    let updated = ctx.record_update(&instance, "value", &ctx.top()).unwrap();
    let next = ctx.record_project(&updated, &"next").unwrap();
    let expected = ctx.reference(def.clone(), vec![alpha]);
    equal_field(&mut ctx, next, FieldType::optional(expected));
    assert_eq!(ctx.definition(&def), Some((vec![Var::Bound(0)], body)));
    let empty_def = ctx.new_def_id();
    let empty = ctx.reference(empty_def.clone(), vec![]);
    let empty_body = required(&mut ctx, empty);
    ctx.define(empty_def, vec![], empty_body);
    let updated = ctx.record_update(&empty, "x", &ctx.top()).unwrap();
    assert!(ctx.is_equivalent(&updated, &ctx.bottom()));
}

#[test]
#[should_panic(expected = "reference to an undefined definition")]
fn reached_undefined_outer_references_are_not_treated_as_record_top() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let unknown = ctx.reference(def, vec![]);
    ctx.record_project(&unknown, &"x").unwrap();
}

#[test]
#[should_panic(expected = "reference argument count differs from the definition's arity")]
fn reached_wrong_arity_references_are_rejected() {
    let mut ctx = Ctx::new_test();
    let def = ctx.new_def_id();
    let reference = ctx.reference(def.clone(), vec![]);
    let record = ctx.record([], RecordOpenness::Open);
    ctx.define(def, vec![Var::Bound(0)], record);
    ctx.record_delete(&reference, &"x").unwrap();
}

#[test]
fn operation_forms_are_streamed_without_expanding_all_partitions_or_paths() {
    for size in [8, 16, 32] {
        let mut ctx = Ctx::new_test();
        let negative: Vec<_> = (0..size)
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
        let union = negative
            .iter()
            .rev()
            .fold(ctx.bottom(), |acc, ty| ctx.union(ty, &acc));
        let all = ctx.record([], RecordOpenness::Open);
        let source = ctx.diff(&all, &union);
        let source = ctx.operation_record(&source).unwrap();
        let before = type_node_count(&ctx);
        let mut forms = PositiveRecords::new(&ctx, source, &[]);
        assert_eq!(type_node_count(&ctx), before);
        forms.remaining_steps = Some(4 * size + 16);
        assert!(forms.next(&mut ctx).is_some());
        assert!(!forms.pending.is_empty());
        assert!(forms.pending.len() <= size + 1);
        assert!(type_node_count(&ctx) - before <= 128 * size * size + 128);
    }
}

/// Independent pointwise interpretation of stored Boolean conditions. Unlike
/// the operation implementation, this never partitions record exclusions.
fn bdd_member<A>(arena: &BddContext<A>, root: Bdd, atom: &impl Fn(&A) -> bool) -> bool {
    if root == arena.top() {
        return true;
    }
    if root == arena.bottom() {
        return false;
    }
    let condition = atom(arena.node_atom(root));
    condition && bdd_member(arena, arena.high(root), atom)
        || bdd_member(arena, arena.lazy(root), atom)
        || !condition && bdd_member(arena, arena.low(root), atom)
}

fn variable_member(var: &Var, value: &Value) -> bool {
    match var {
        Var::Free(id) if *id < 2 => value.tags & (1 << id) != 0,
        _ => panic!("unexpected variable in finite membership fixture"),
    }
}

/// Maps private IDs to fixture labels once, outside membership evaluation.
/// Interning these labels does not make them the universe of open records.
fn fixture_labels(ctx: &mut Ctx) -> Vec<(LabelId, &'static str)> {
    ["x", "y", "fresh", "z"]
        .into_iter()
        .map(|label| (ctx.intern_label(label), label))
        .collect()
}

/// Direct record/basic/tag membership oracle for the generated fragment.
/// Field values contain no constructors, so one opaque Other represents both
/// pairs and functions. Reached references/structured pairs are rejected to
/// prevent silently extending this oracle beyond its representative domain.
fn member(ctx: &Ctx, ty: &Dnfs, value: &Value, labels: &[(LabelId, &str)]) -> bool {
    match &value.kind {
        ValueKind::Basic(id) => bdd_member(&ctx.basics, ty.basics, &|atom| match atom {
            BasicAtom::Basic(basic) => {
                *id == match basic {
                    Basic::Int => 0,
                    Basic::Str => 1,
                    Basic::Bool => 2,
                }
            }
            BasicAtom::Var(var) => variable_member(var, value),
            BasicAtom::Ref(_, _) => panic!("unexpected reference in membership oracle"),
        }),
        ValueKind::Other => bdd_member(&ctx.products, ty.products, &|atom| match atom {
            ProductAtom::Var(var) => variable_member(var, value),
            _ => panic!("unexpected constructor/reference in membership oracle"),
        }),
        ValueKind::Record(bindings) => bdd_member(&ctx.records, ty.records, &|atom| match atom {
            RecordAtom::Var(var) => variable_member(var, value),
            RecordAtom::Ref(_, _) => panic!("unexpected reference in membership oracle"),
            RecordAtom::Record(record) => {
                let label_name =
                    |id: LabelId| labels.iter().find(|(label, _)| *label == id).unwrap().1;
                record.fields.iter().all(|(label, field)| {
                    match bindings
                        .iter()
                        .find(|(name, _)| *name == label_name(*label))
                    {
                        Some((_, child)) => member(ctx, &field.value_type, child, labels),
                        None => field.allows_absence,
                    }
                }) && (record.openness == RecordOpenness::Open
                    || bindings.iter().all(|(name, _)| {
                        record
                            .fields
                            .iter()
                            .any(|(label, _)| label_name(*label) == *name)
                    }))
            }
        }),
    }
}

/// Concrete immutable update/deletion, independent of the symbolic rules.
fn change(value: &Value, label: &'static str, replacement: Option<Value>, tags: u8) -> Value {
    let ValueKind::Record(fields) = &value.kind else {
        panic!("expected record value")
    };
    let mut fields: Vec<_> = fields
        .iter()
        .filter(|(name, _)| *name != label)
        .cloned()
        .collect();
    if let Some(value) = replacement {
        fields.push((label, value));
    }
    Value {
        tags,
        kind: ValueKind::Record(fields),
    }
}

fn concatenate(left: &Value, right: &Value, tags: u8) -> Value {
    let ValueKind::Record(left) = &left.kind else {
        panic!("expected record value")
    };
    let ValueKind::Record(right) = &right.kind else {
        panic!("expected record value")
    };
    let mut fields: Vec<_> = left
        .iter()
        .filter(|(label, _)| !right.iter().any(|(name, _)| name == label))
        .cloned()
        .collect();
    fields.extend(right.iter().cloned());
    Value {
        tags,
        kind: ValueKind::Record(fields),
    }
}

fn record_only(ty: Type) -> Type {
    ty.and(Type::record(vec![], true))
}

fn basic_subset(mask: u8) -> Type {
    (0..3)
        .filter(|id| mask & (1 << id) != 0)
        .fold(Type::Bottom, |ty, id| ty.or(Type::Basic(id)))
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 128, failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn record_simplification_preserves_independent_tagged_membership(source in arb_flat_type()) {
        let mut ctx = Ctx::new_test();
        let labels = fixture_labels(&mut ctx);
        let input = source.eval(&mut ctx);
        let variables = ctx.all_vars(&input);
        let result = ctx.simplify(&input);
        prop_assert!(ctx.is_equivalent(&input, &result));
        prop_assert!(ctx.all_vars(&result).iter().all(|var| variables.contains(var)));
        // Pointwise tag assignments share each variable between the root
        // and its fields. No subtype or operation decomposition is used.
        for value in flat_values() {
            prop_assert_eq!(member(&ctx, &result, value, &labels), source.contains(value));
        }
    }

    #[test]
    fn projection_of_monomorphic_records_agrees_with_exhaustive_membership(
        source in arb_flat_type(), replacements in prop::array::uniform2(0u8..8),
    ) {
        let source = record_only(source.substitute(&[(0, basic_subset(replacements[0])), (1, basic_subset(replacements[1]))]));
        let mut ctx = Ctx::new_test();
        let labels = fixture_labels(&mut ctx);
        let input = source.eval(&mut ctx);
        let result = ctx.record_project(&input, &"x").unwrap();
        let mut absence = false;
        let mut observed = [false; 4];
        for value in flat_values().iter().filter(|value| source.contains(value)) {
            let ValueKind::Record(fields) = &value.kind else { unreachable!() };
            match fields.iter().find(|(label, _)| *label == "x") {
                None => absence = true,
                Some((_, child)) => observed[match child.kind { ValueKind::Basic(id) => id as usize, _ => 3 }] = true,
            }
        }
        prop_assert_eq!(result.allows_absence, absence);
        for (index, kind) in [ValueKind::Basic(0), ValueKind::Basic(1), ValueKind::Basic(2), ValueKind::Record(vec![])].into_iter().enumerate() {
            let value = Value { tags: 0, kind };
            prop_assert_eq!(member(&ctx, &result.value_type, &value, &labels), observed[index]);
        }
    }

    #[test]
    fn polymorphic_operations_contain_concrete_projection_update_and_deletion(
        source in arb_flat_type(), label in prop_oneof![Just("x"), Just("fresh")],
    ) {
        let source = record_only(source);
        let mut ctx = Ctx::new_test();
        let labels = fixture_labels(&mut ctx);
        let input = source.eval(&mut ctx);
        let value_type = ctx.basic(Basic::Bool);
        let projected = ctx.record_project(&input, &label).unwrap();
        let updated = ctx.record_update(&input, label, &value_type).unwrap();
        let deleted = ctx.record_delete(&input, &label).unwrap();
        let simplified_projection = ctx.simplify(&projected.value_type);
        let simplified_update = ctx.simplify(&updated);
        let simplified_delete = ctx.simplify(&deleted);
        prop_assert!(ctx.is_equivalent(&updated, &simplified_update));
        prop_assert!(ctx.is_equivalent(&deleted, &simplified_delete));
        prop_assert!(ctx.is_equivalent(&projected.value_type, &simplified_projection));
        for value in flat_values().iter().step_by(31).filter(|value| source.contains(value)) {
            let ValueKind::Record(fields) = &value.kind else { unreachable!() };
            match fields.iter().find(|(name, _)| *name == label) {
                None => prop_assert!(projected.allows_absence),
                Some((_, child)) => {
                    prop_assert!(member(&ctx, &projected.value_type, child, &labels));
                    prop_assert!(member(&ctx, &simplified_projection, child, &labels));
                }
            }
            for tags in 0..4 {
                let replacement = Value { tags: 1, kind: ValueKind::Basic(2) };
                prop_assert!(member(&ctx, &updated, &change(value, label, Some(replacement.clone()), tags), &labels));
                prop_assert!(member(&ctx, &deleted, &change(value, label, None, tags), &labels));
                prop_assert!(member(&ctx, &simplified_update, &change(value, label, Some(replacement), tags), &labels));
                prop_assert!(member(&ctx, &simplified_delete, &change(value, label, None, tags), &labels));
            }
        }
    }

    #[test]
    fn polymorphic_concatenation_contains_concrete_right_biased_merges(
        left in arb_flat_type(), right in arb_flat_type(),
    ) {
        let left = record_only(left);
        let right = record_only(right);
        let mut ctx = Ctx::new_test();
        let labels = fixture_labels(&mut ctx);
        let left_ty = left.eval(&mut ctx);
        let right_ty = right.eval(&mut ctx);
        let result = ctx.record_concat(&left_ty, &right_ty).unwrap();
        let simplified = ctx.simplify(&result);
        prop_assert!(ctx.is_equivalent(&result, &simplified));
        let left_values: Vec<_> = flat_values().iter().step_by(257).filter(|value| left.contains(value)).take(24).collect();
        let right_values: Vec<_> = flat_values().iter().step_by(193).filter(|value| right.contains(value)).take(24).collect();
        for left in left_values {
            for right in &right_values {
                for tags in 0..4 {
                    prop_assert!(member(&ctx, &result, &concatenate(left, right, tags), &labels));
                    prop_assert!(member(&ctx, &simplified, &concatenate(left, right, tags), &labels));
                }
            }
        }
    }
}
