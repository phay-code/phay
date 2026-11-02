//! Exhaust all Boolean functions of three independent atoms and every ordered
//! operand pair. This is exhaustive over truth tables, not stored graph shapes.
//! Public graph inspection evaluates nodes directly, including the lazy branch.

use crate::support::config::Label;
use phay_typing::bdd::{Bdd, BddContext};

fn evaluate(ctx: &BddContext<Label>, node: Bdd, assignment: u8) -> bool {
    if node == ctx.top() {
        return true;
    }
    if node == ctx.bottom() {
        return false;
    }
    let bit = ctx.node_atom(node).0;
    assert!(bit < 3);
    let atom = assignment & (1 << bit) != 0;
    (atom && evaluate(ctx, ctx.high(node), assignment))
        || evaluate(ctx, ctx.lazy(node), assignment)
        || (!atom && evaluate(ctx, ctx.low(node), assignment))
}

fn table(ctx: &BddContext<Label>, node: Bdd) -> u8 {
    (0..8).fold(0, |bits, assignment| {
        bits | (u8::from(evaluate(ctx, node, assignment)) << assignment)
    })
}

#[test]
fn all_three_atom_truth_tables_and_binary_operations_are_exact() {
    let mut ctx = BddContext::default();
    // Equality-only atom identities, deliberately registered out of numeric order.
    ctx.atom(Label(2));
    ctx.atom(Label(0));
    ctx.atom(Label(1));
    let atoms = [ctx.atom(Label(0)), ctx.atom(Label(1)), ctx.atom(Label(2))];
    let minterms: Vec<_> = (0..8)
        .map(|assignment| {
            atoms.iter().enumerate().fold(ctx.top(), |term, (i, atom)| {
                let literal = if assignment & (1 << i) != 0 {
                    *atom
                } else {
                    ctx.not(*atom)
                };
                ctx.intersect(term, literal)
            })
        })
        .collect();
    let formulas: Vec<_> = (0..=255u8)
        .map(|mask| {
            minterms
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .fold(ctx.bottom(), |result, (_, term)| ctx.union(result, *term))
        })
        .collect();
    let canonical: Vec<_> = formulas
        .iter()
        .map(|formula| ctx.normalize(*formula))
        .collect();
    for (mask, formula) in formulas.iter().enumerate() {
        assert_eq!(table(&ctx, *formula), mask as u8);
        assert_eq!(table(&ctx, canonical[mask]), mask as u8);
        let complement = ctx.not(*formula);
        assert_eq!(table(&ctx, complement), !(mask as u8));
        assert_eq!(ctx.normalize(complement), canonical[255 ^ mask]);
        for (other, operand) in formulas.iter().enumerate() {
            for (actual, expected) in [
                (ctx.union(*formula, *operand), mask | other),
                (ctx.intersect(*formula, *operand), mask & other),
                (ctx.diff(*formula, *operand), mask & (255 ^ other)),
            ] {
                assert_eq!(
                    table(&ctx, actual),
                    expected as u8,
                    "truth tables {mask} and {other}"
                );
                let normalized = ctx.normalize(actual);
                assert_eq!(table(&ctx, normalized), expected as u8);
                assert_eq!(normalized, canonical[expected]);
            }
        }
    }
}
