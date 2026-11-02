//! Generated operation traces over live references and an independent ground
//! definition model. All cursors finish before a reached definition is replaced.
//! Aliases point only to already-defined base slots, so shrinking stays valid.

use crate::support::checks::{assert_equivalent, config};
use crate::support::config::{Basic, Definition, context};
use crate::support::models::data;
use crate::support::solving::drain;
use crate::support::strategies::arb_ground_data;
use crate::support::syntax::Type;
use phay_typing::tally::Constraint;
use proptest::prelude::*;

#[derive(Clone, Debug)]
struct Action {
    kind: Operation,
    slot: usize,
    value: Type,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Operation {
    Define,
    Link,
    Compare,
    Simplify,
    Solve,
    Render,
    AddUnrelated,
}

impl Operation {
    const ALL: [Self; 7] = [
        Self::Define,
        Self::Link,
        Self::Compare,
        Self::Simplify,
        Self::Solve,
        Self::Render,
        Self::AddUnrelated,
    ];
}

fn actions() -> impl Strategy<Value = Vec<Action>> {
    prop::collection::vec(
        (0u8..7, 0usize..3, arb_ground_data()).prop_map(|(kind, slot, value)| Action {
            kind: Operation::ALL[kind as usize],
            slot,
            value,
        }),
        0..=12,
    )
    .prop_map(|tail| {
        // Every trace includes a completed query, redefinition, and a changed
        // answer. Shrinking the random suffix cannot erase this lifecycle.
        let basic = |bits| Type::Basic(Basic::from_bits(bits));
        let mut trace = vec![
            Action {
                kind: Operation::Define,
                slot: 0,
                value: basic(1),
            },
            Action {
                kind: Operation::Compare,
                slot: 0,
                value: basic(1),
            },
            Action {
                kind: Operation::Define,
                slot: 0,
                value: basic(2),
            },
            Action {
                kind: Operation::Compare,
                slot: 0,
                value: basic(1),
            },
        ];
        trace.extend(tail);
        trace
    })
}

proptest! {
    #![proptest_config(config("tests/proptest-regressions/workflows.txt"))]

    #[test]
    fn live_references_follow_redefinitions_without_changing_saved_values(trace in actions()) {
        let (mut ctx,counts) = context::<Basic>();
        let ids = [Definition::Named(0),Definition::Named(1),Definition::Named(2)];
        let mut model = [Type::Bottom,Type::Bottom,Type::Bottom];
        for id in &ids { ctx.define(id.clone(),vec![],ctx.bottom()); }
        let references = ids.clone().map(|id| ctx.reference(id,vec![]));
        let alias_id = Definition::Named(3);
        let mut alias_slot = 0;
        ctx.define(alias_id.clone(),vec![],references[alias_slot]);
        let alias = ctx.reference(alias_id.clone(),vec![]);
        let mut saved_values = Vec::new();
        for (step,action) in trace.iter().enumerate() {
            let operand = action.value.lower(&mut ctx);
            match action.kind {
                Operation::Define => {
                    ctx.define(ids[action.slot].clone(),vec![],operand);
                    model[action.slot] = action.value.clone();
                    saved_values.push((operand,action.value.clone()));
                }
                Operation::Link => { alias_slot = action.slot; ctx.define(alias_id.clone(),vec![],references[alias_slot]); }
                Operation::Compare => {
                    let expected = data::compare(&model[action.slot],&action.value);
                    prop_assert_eq!(ctx.is_subtype(&references[action.slot],&operand),expected.0,"step {}",step);
                    prop_assert_eq!(ctx.is_equivalent(&references[action.slot],&operand),expected.1,"step {}",step);
                }
                Operation::Simplify => {
                    let reduced = ctx.simplify(&references[action.slot]);
                    let expected = model[action.slot].lower(&mut ctx);
                    assert_equivalent(&mut ctx,&reduced,&expected);
                }
                Operation::Solve => {
                    let expected = data::compare(&model[action.slot],&action.value).0;
                    let inputs = [Constraint { subtype: references[action.slot],supertype: operand }];
                    let mut cursor = ctx.tally(&inputs,&[]);
                    prop_assert_eq!(!drain(&mut ctx,&mut cursor).is_empty(),expected,"step {}",step);
                }
                Operation::Render => {
                    let before = (counts.variables(),counts.definitions());
                    prop_assert!(!ctx.display(&alias).to_string().is_empty());
                    prop_assert!(!ctx.tree(&references[action.slot]).to_string().is_empty());
                    prop_assert_eq!((counts.variables(),counts.definitions()),before);
                }
                Operation::AddUnrelated => { let unrelated = ctx.fresh_def_id(); ctx.define(unrelated,vec![],operand); }
            }
            for i in 0..3 {
                let expected = model[i].lower(&mut ctx);
                assert_equivalent(&mut ctx,&references[i],&expected);
                let comparison = data::compare(&model[i],&action.value);
                prop_assert_eq!(ctx.is_subtype(&references[i],&operand),comparison.0,"step {}, slot {}",step,i);
            }
            let expected = model[alias_slot].lower(&mut ctx);
            assert_equivalent(&mut ctx,&alias,&expected);
            for (handle,syntax) in &saved_values {
                let expected = syntax.lower(&mut ctx);
                assert_equivalent(&mut ctx,handle,&expected);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::strategy::ValueTree;
    use proptest::test_runner::TestRunner;

    #[test]
    fn trace_shrinking_preserves_defined_slots_and_the_redefinition_prefix() {
        let mut runner = TestRunner::deterministic();
        for _ in 0..32 {
            let mut tree = actions().new_tree(&mut runner).unwrap();
            let check = |trace: Vec<Action>| {
                assert!((4..=16).contains(&trace.len()));
                assert_eq!(
                    trace[..4].iter().map(|a| a.kind).collect::<Vec<_>>(),
                    [
                        Operation::Define,
                        Operation::Compare,
                        Operation::Define,
                        Operation::Compare
                    ]
                );
                for action in trace {
                    assert!(Operation::ALL.contains(&action.kind) && action.slot < 3);
                    assert!(action.value.variables().is_empty());
                    data::compare(&action.value, &Type::Top);
                }
            };
            for step in 0..128 {
                check(tree.current());
                if !tree.simplify() {
                    break;
                }
                check(tree.current());
                if step % 3 == 0 {
                    tree.complicate();
                    check(tree.current());
                }
            }
        }
    }
}
