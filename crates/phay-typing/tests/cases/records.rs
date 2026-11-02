//! Exact ground projection and concrete transformation witnesses. General
//! transformations are checked as upper bounds, not as exact inverses or
//! equivalence-preserving rewrites. The finite witness domain has two labels
//! with four basic regions; updates can introduce a third label.

use crate::support::checks::{assert_equivalent, config};
use crate::support::config::{Basic, Context, Definition, Label, Variable, context};
use crate::support::models::data;
use crate::support::strategies::{arb_basic, arb_ground_data};
use crate::support::syntax::{Field, Type};
use phay_typing::poly::Substitution;
use phay_typing::types::{Dnfs, FieldType, RecordOpenness, RecordOperationError};
use proptest::prelude::*;
use std::error::Error;

type Record = [Option<u8>; 3];

fn syntax(record: Record) -> Type {
    Type::Record {
        fields: record
            .into_iter()
            .enumerate()
            .filter_map(|(i, bit)| {
                bit.map(|bit| Field {
                    label: Label(i as u8),
                    value: Type::Basic(Basic::from_bits(1 << bit)),
                    allows_absence: false,
                })
            })
            .collect(),
        open: false,
    }
}

fn bounded(source: Type) -> Type {
    let bound = Type::Record {
        fields: (0..2)
            .map(|i| Field {
                label: Label(i),
                value: Type::Basic(Basic::from_bits(15)),
                allows_absence: true,
            })
            .collect(),
        open: false,
    };
    Type::Intersection(Box::new(source), Box::new(bound))
}

/// Every record observable in this ground domain, including the empty record.
/// Membership expectations come from the independent data model, not subtyping.
fn inhabitants(source: &Type) -> Vec<Record> {
    (0u8..5)
        .flat_map(|a| (0u8..5).map(move |b| [a.checked_sub(1), b.checked_sub(1), None]))
        .filter(|record| data::compare(&syntax(*record), source).0)
        .collect()
}

fn union(ctx: &mut Context, records: impl IntoIterator<Item = Record>) -> Dnfs {
    let mut seen = Vec::new();
    let mut result = ctx.bottom();
    for record in records {
        if seen.contains(&record) {
            continue;
        }
        seen.push(record);
        let ty = syntax(record).lower(ctx);
        result = ctx.union(&result, &ty);
    }
    result
}

fn assert_field(ctx: &mut Context, actual: FieldType, values: Dnfs, allows_absence: bool) {
    assert_equivalent(ctx, &actual.value_type, &values);
    assert_eq!(actual.allows_absence, allows_absence);
}

proptest! {
    #![proptest_config(config("tests/proptest-regressions/records.txt"))]

    #[test]
    fn projection_is_exact_and_transformations_include_all_finite_witnesses(
        left in arb_ground_data(), right in arb_ground_data(), value in arb_basic(), label in 0usize..3,
    ) {
        let left = bounded(left);
        let right = bounded(right);
        let left_values = inhabitants(&left);
        let right_values = inhabitants(&right);
        let value_mask = value.bits();
        let (mut ctx,counts) = context::<Basic>();
        let left = left.lower(&mut ctx);
        let right = right.lower(&mut ctx);
        let value = ctx.basic(value);
        let before = counts.definitions();
        for index in 0..3 {
            let mask = left_values.iter().filter_map(|record| record[index]).fold(0,|bits,bit| bits | (1 << bit));
            let missing = left_values.iter().any(|record| record[index].is_none());
            let expected = ctx.basic(Basic::from_bits(mask));
            let actual = ctx.record_project(&left,&Label(index as u8)).unwrap();
            assert_field(&mut ctx,actual,expected,missing);
        }
        let updated = ctx.record_update(&left,Label(label as u8),&value).unwrap();
        let mut update_values = Vec::new();
        for record in &left_values {
            for bit in 0..4 {
                if value_mask & (1 << bit) != 0 {
                    let mut updated = *record; updated[label] = Some(bit); update_values.push(updated);
                }
            }
        }
        let expected = union(&mut ctx,update_values);
        prop_assert!(ctx.is_subtype(&expected,&updated));
        let projection = ctx.record_project(&updated,&Label(label as u8)).unwrap();
        if left_values.is_empty() || value_mask == 0 {
            let bottom = ctx.bottom();
            assert_equivalent(&mut ctx,&updated,&bottom);
            assert_field(&mut ctx,projection,bottom,false);
        } else { assert_field(&mut ctx,projection,value,false); }
        let deleted = ctx.record_delete(&left,&Label(label as u8)).unwrap();
        let delete_values = left_values.iter().map(|record| { let mut record = *record; record[label] = None; record });
        let expected = union(&mut ctx,delete_values);
        prop_assert!(ctx.is_subtype(&expected,&deleted));
        let projection = ctx.record_project(&deleted,&Label(label as u8)).unwrap();
        let bottom = ctx.bottom();
        assert_field(&mut ctx,projection,bottom,!left_values.is_empty());
        if left_values.is_empty() { assert_equivalent(&mut ctx,&deleted,&bottom); }
        let concatenated = ctx.record_concat(&left,&right).unwrap();
        let mut concatenations = Vec::new();
        for left in &left_values {
            for right in &right_values {
                concatenations.push(std::array::from_fn(|i| right[i].or(left[i])));
            }
        }
        let expected = union(&mut ctx,concatenations);
        prop_assert!(ctx.is_subtype(&expected,&concatenated));
        if left_values.is_empty() || right_values.is_empty() { assert_equivalent(&mut ctx,&concatenated,&bottom); }
        prop_assert_eq!(counts.definitions(),before);
    }
}

#[test]
fn optional_right_fields_fall_back_to_the_left_and_unknown_labels_work() {
    let (mut ctx, _) = context::<Basic>();
    let a = ctx.basic(Basic::from_bits(1));
    let b = ctx.basic(Basic::from_bits(2));
    let left = ctx.record([(Label(0), FieldType::required(a))], RecordOpenness::Closed);
    let right = ctx.record([(Label(0), FieldType::optional(b))], RecordOpenness::Closed);
    let combined = ctx.record_concat(&left, &right).unwrap();
    let possible = ctx.union(&a, &b);
    let field = ctx.record_project(&combined, &Label(0)).unwrap();
    assert_field(&mut ctx, field, possible, false);
    let updated = ctx.record_update(&left, Label(250), &b).unwrap();
    let field = ctx.record_project(&updated, &Label(250)).unwrap();
    assert_field(&mut ctx, field, b, false);
    let field = ctx.record_project(&left, &Label(250)).unwrap();
    let bottom = ctx.bottom();
    assert_field(&mut ctx, field, bottom, true);
    let deleted = ctx.record_delete(&updated, &Label(250)).unwrap();
    assert!(ctx.is_subtype(&left, &deleted));

    let open = ctx.record([], RecordOpenness::Open);
    let empty = ctx.record([], RecordOpenness::Closed);
    let nonempty = ctx.diff(&open, &empty);
    let field = ctx.record_project(&nonempty, &Label(249)).unwrap();
    let top = ctx.top();
    assert_field(&mut ctx, field, top, true);
    let result = ctx.record_delete(&nonempty, &Label(249)).unwrap();
    // Removing the only field can produce the empty record. Do not require the
    // result to retain an outer additional-field existence constraint.
    assert!(ctx.is_subtype(&empty, &result));
    for left_open in [false, true] {
        for right_open in [false, true] {
            let policy = |open| {
                if open {
                    RecordOpenness::Open
                } else {
                    RecordOpenness::Closed
                }
            };
            let left = ctx.record([(Label(0), FieldType::required(a))], policy(left_open));
            let right = ctx.record([(Label(0), FieldType::optional(b))], policy(right_open));
            let combined = ctx.record_concat(&left, &right).unwrap();
            let extra = ctx.record_project(&combined, &Label(248)).unwrap();
            assert_field(
                &mut ctx,
                extra,
                if left_open || right_open { top } else { bottom },
                true,
            );
        }
    }
}

#[test]
fn variable_field_values_are_retained_without_treating_projection_as_exact() {
    let (mut ctx, _) = context::<Basic>();
    let variable = Variable::Free(0);
    let unknown = ctx.var(variable.clone());
    let basic = ctx.basic(Basic::from_bits(1));
    let record = ctx.record(
        [
            (Label(0), FieldType::required(basic)),
            (Label(1), FieldType::required(unknown)),
        ],
        RecordOpenness::Closed,
    );
    let projected = ctx.record_project(&record, &Label(0)).unwrap();
    let dependent = ctx.record_project(&record, &Label(1)).unwrap();
    assert_equivalent(&mut ctx, &dependent.value_type, &unknown);
    for choice in [ctx.bottom(), ctx.top(), basic] {
        let mut sigma = Substitution::new();
        sigma.bind(variable.clone(), choice);
        let specialized = ctx.substitute(&sigma, &record);
        let exact = ctx.record_project(&specialized, &Label(0)).unwrap();
        let upper = ctx.substitute(&sigma, &projected.value_type);
        assert!(ctx.is_subtype(&exact.value_type, &upper));
        assert!(!exact.allows_absence || projected.allows_absence);
        if choice == ctx.bottom() {
            assert!(!ctx.is_equivalent(&upper, &exact.value_type));
        }
    }
}

#[test]
fn record_only_validation_checks_both_operands_even_with_bottom() {
    let (mut ctx, _) = context::<Basic>();
    let bottom = ctx.bottom();
    let top = ctx.top();
    let basic = ctx.basic(Basic::from_bits(1));
    let pair = ctx.product(&top, &top);
    let function = ctx.arrow(&bottom, &top);
    let variable = ctx.var(Variable::Bound(0));
    let record = ctx.record([], RecordOpenness::Closed);
    let mixed = ctx.union(&record, &basic);
    for invalid in [top, basic, pair, function, variable, mixed] {
        assert_eq!(
            ctx.record_project(&invalid, &Label(0)),
            Err(RecordOperationError::NotRecord)
        );
        assert_eq!(
            ctx.record_update(&invalid, Label(0), &bottom),
            Err(RecordOperationError::NotRecord)
        );
        assert_eq!(
            ctx.record_delete(&invalid, &Label(0)),
            Err(RecordOperationError::NotRecord)
        );
        assert_eq!(
            ctx.record_concat(&invalid, &bottom),
            Err(RecordOperationError::NotRecord)
        );
        assert_eq!(
            ctx.record_concat(&bottom, &invalid),
            Err(RecordOperationError::NotRecord)
        );
    }
    let empty_pair = ctx.product(&bottom, &top);
    let empty_basic = ctx.basic(Basic::from_bits(0));
    let impossible = ctx.record(
        [(Label(0), FieldType::required(bottom))],
        RecordOpenness::Open,
    );
    for empty in [bottom, empty_pair, empty_basic, impossible] {
        let field = ctx.record_project(&empty, &Label(0)).unwrap();
        assert_field(&mut ctx, field, bottom, false);
        let updated = ctx.record_update(&empty, Label(0), &top).unwrap();
        let deleted = ctx.record_delete(&empty, &Label(0)).unwrap();
        let combined = ctx.record_concat(&record, &empty).unwrap();
        for result in [updated, deleted, combined] {
            assert_equivalent(&mut ctx, &result, &bottom);
        }
        assert_eq!(
            ctx.record_concat(&empty, &top),
            Err(RecordOperationError::NotRecord)
        );
    }
    let error = RecordOperationError::NotRecord;
    assert!(!error.to_string().is_empty());
    assert!(error.source().is_none());
}

#[test]
fn record_operations_preserve_recursive_fields_and_shared_definition_bodies() {
    let (mut ctx, counts) = context::<Basic>();
    let id = Definition::Named(0);
    let formal = Variable::Free(200);
    let parameter = ctx.var(formal.clone());
    let tail = ctx.reference(id.clone(), vec![parameter]);
    let body = ctx.record(
        [
            (Label(0), FieldType::required(parameter)),
            (Label(1), FieldType::optional(tail)),
        ],
        RecordOpenness::Closed,
    );
    ctx.define(id.clone(), vec![formal.clone()], body);
    let value = ctx.basic(Basic::from_bits(1));
    let root = ctx.reference(id.clone(), vec![value]);
    let head = ctx.record_project(&root, &Label(0)).unwrap();
    assert_field(&mut ctx, head, value, false);
    let tail = ctx.record_project(&root, &Label(1)).unwrap();
    assert_field(&mut ctx, tail, root, true);
    let updated = ctx.record_update(&root, Label(250), &value).unwrap();
    let deleted = ctx.record_delete(&updated, &Label(250)).unwrap();
    let empty = ctx.record([], RecordOpenness::Closed);
    let combined = ctx.record_concat(&deleted, &empty).unwrap();
    assert!(ctx.is_subtype(&root, &combined));
    let tail = ctx.record_project(&combined, &Label(1)).unwrap();
    assert_field(&mut ctx, tail, root, true);
    assert_eq!(ctx.definition(&id), Some((vec![formal], body)));
    assert_eq!(counts.definitions(), 0);
}
