use super::*;
use crate::testing::{Basic, Ctx};

#[test]
fn unchanged_exclusions_respect_required_and_optional_presence() {
    use crate::types::RecordAtom;
    let mut ctx = Ctx::new_test();
    let alpha = ctx.var(crate::testing::Var::Free(0));
    let excluded = ctx.record([], RecordOpenness::Closed);
    let RecordAtom::Record(excluded) = ctx.records.node_atom(excluded.records).clone() else {
        unreachable!();
    };
    for optional in [false, true] {
        let positive = ctx.record(
            [(
                "x",
                FieldType {
                    value_type: alpha,
                    allows_absence: optional,
                },
            )],
            RecordOpenness::Closed,
        );
        let RecordAtom::Record(positive) = ctx.records.node_atom(positive.records).clone() else {
            unreachable!();
        };
        let components = RecordComponents::new(&mut ctx, &[positive], vec![excluded.clone()]);
        assert_eq!(
            components.has_unchanged_exclusion(&mut ctx, &components.fields, 0),
            !optional
        );
    }
}

#[test]
fn field_operations_keep_absence_independent_of_present_values() {
    let mut ctx = Ctx::new_test();
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    for left_absent in [false, true] {
        for right_absent in [false, true] {
            let left = FieldType {
                value_type: int,
                allows_absence: left_absent,
            };
            let right = FieldType {
                value_type: str_,
                allows_absence: right_absent,
            };
            let both = intersect(&mut ctx, left, right);
            assert!(ctx.is_equivalent(&both.value_type, &ctx.bottom()));
            assert_eq!(both.allows_absence, left_absent && right_absent);
            let rest = difference(&mut ctx, left, right);
            assert!(ctx.is_equivalent(&rest.value_type, &int));
            assert_eq!(rest.allows_absence, left_absent && !right_absent);
        }
    }
    let absent = ctx.absent_field();
    let required = difference(&mut ctx, FieldType::optional(int), absent);
    assert!(!required.allows_absence);
    assert!(ctx.is_equivalent(&required.value_type, &int));
    let absent = difference(&mut ctx, FieldType::optional(int), FieldType::required(int));
    assert!(absent.allows_absence);
    assert!(ctx.is_equivalent(&absent.value_type, &ctx.bottom()));
}
