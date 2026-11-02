//! Bounded recursive input recipes, not unrestricted recursive syntax.
//!
//! One to three definitions each have two declared parameters and one guarded
//! reference, with a basic base case. Edges only preserve or swap parameters:
//! at most two argument permutations per definition are reachable. Zero to two
//! entry aliases form an acyclic chain into this graph. Targets are reduced
//! modulo the current node count after every shrink, and arity/guards are fixed
//! by the scaffold. Payload syntax cannot contain references or other variables.

use super::config::{Basic, Context, Definition, Label, Variable};
use super::strategies::{arb_basic, arb_solver_operand};
use super::syntax::Type;
use phay_typing::types::{Dnfs, FieldType, RecordOpenness};
use proptest::prelude::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Guard {
    Pair,
    ArrowInput,
    ArrowOutput,
    RequiredField,
    OptionalField,
}

impl Guard {
    pub const ALL: [Self; 5] = [
        Self::Pair,
        Self::ArrowInput,
        Self::ArrowOutput,
        Self::RequiredField,
        Self::OptionalField,
    ];
}

#[derive(Clone, Debug)]
pub struct Node {
    pub guard: Guard,
    pub target: usize,
    pub swap: bool,
    pub base: Basic,
    pub payload: Type,
    pub open: bool,
}

#[derive(Clone, Debug)]
pub struct Graph {
    pub nodes: Vec<Node>,
    pub aliases: usize,
}

fn formals() -> [Variable; 2] {
    [Variable::Free(200), Variable::Bound(200)]
}

pub fn arb_graph() -> impl Strategy<Value = Graph> {
    let payload = arb_solver_operand().prop_map(|ty| {
        let [free, bound] = formals();
        let bindings: Vec<_> = (0..4)
            .flat_map(|i| {
                [
                    (Variable::Free(i), Type::Variable(free.clone())),
                    (Variable::Bound(i), Type::Variable(bound.clone())),
                ]
            })
            .collect();
        ty.substitute(&bindings)
    });
    let node = (
        0usize..5,
        0usize..3,
        any::<bool>(),
        arb_basic(),
        payload,
        any::<bool>(),
    );
    (prop::collection::vec(node, 1..=3), 0usize..=2).prop_map(|(nodes, aliases)| {
        let count = nodes.len();
        Graph {
            nodes: nodes
                .into_iter()
                .map(|(guard, target, swap, base, payload, open)| Node {
                    guard: Guard::ALL[guard],
                    target: target % count,
                    swap,
                    base,
                    payload,
                    open,
                })
                .collect(),
            aliases,
        }
    })
}

impl Graph {
    pub fn len(&self) -> usize {
        self.nodes.len() + self.aliases
    }
    pub fn root(&self) -> usize {
        if self.aliases == 0 { 0 } else { self.len() - 1 }
    }

    /// Structural checks are independent of library queries. The recipe itself
    /// places all non-alias edges under a constructor; aliases only point back.
    pub fn validate(&self) {
        assert!((1..=3).contains(&self.nodes.len()) && self.aliases <= 2);
        for node in &self.nodes {
            assert!(node.target < self.nodes.len());
            assert!(node.payload.depth() <= 1 && node.payload.node_count() <= 5);
            assert!(
                node.payload
                    .variables()
                    .iter()
                    .all(|v| formals().contains(v))
            );
        }
        for root in 0..self.len() {
            let mut seen = Vec::new();
            let mut state = (root, false);
            while !seen.contains(&state) {
                seen.push(state);
                state = if state.0 < self.nodes.len() {
                    let node = &self.nodes[state.0];
                    (node.target, state.1 ^ node.swap)
                } else {
                    (
                        if state.0 == self.nodes.len() {
                            0
                        } else {
                            state.0 - 1
                        },
                        state.1,
                    )
                };
            }
            assert!(seen.len() <= 2 * self.len());
        }
    }

    pub fn register(&self, ctx: &mut Context, first: u8) -> Vec<Definition> {
        self.validate();
        let ids: Vec<_> = (0..self.len())
            .map(|i| Definition::Named(first.checked_add(i as u8).unwrap()))
            .collect();
        let args = formals().map(Type::Variable);
        // Construct every body before registering any: forward references must
        // be supported without resolving or validating incomplete groups.
        let bodies: Vec<_> = (0..self.len())
            .map(|i| self.unfold(ctx, &ids, i, &args))
            .collect();
        for (id, body) in ids.iter().zip(bodies) {
            ctx.define(id.clone(), formals().to_vec(), body);
        }
        ids
    }

    pub fn reference(
        &self,
        ctx: &mut Context,
        ids: &[Definition],
        index: usize,
        args: &[Type; 2],
    ) -> Dnfs {
        let args = args.iter().map(|arg| arg.lower(ctx)).collect();
        ctx.reference(ids[index].clone(), args)
    }

    /// Builds one unfolding from owned syntax. This does not use a library
    /// reference-unfolding helper or inspect private type storage.
    pub fn unfold(
        &self,
        ctx: &mut Context,
        ids: &[Definition],
        index: usize,
        args: &[Type; 2],
    ) -> Dnfs {
        if index >= self.nodes.len() {
            return self.reference(
                ctx,
                ids,
                if index == self.nodes.len() {
                    0
                } else {
                    index - 1
                },
                args,
            );
        }
        let node = &self.nodes[index];
        let bindings: Vec<_> = formals().into_iter().zip(args.iter().cloned()).collect();
        let payload = node.payload.substitute(&bindings).lower(ctx);
        let edge_args = if node.swap {
            [args[1].clone(), args[0].clone()]
        } else {
            args.clone()
        };
        let edge = self.reference(ctx, ids, node.target, &edge_args);
        let guarded = match node.guard {
            Guard::Pair => ctx.product(&payload, &edge),
            Guard::ArrowInput => ctx.arrow(&edge, &payload),
            Guard::ArrowOutput => ctx.arrow(&payload, &edge),
            Guard::RequiredField | Guard::OptionalField => ctx.record(
                [
                    (Label(0), FieldType::required(payload)),
                    (
                        Label(1),
                        FieldType {
                            value_type: edge,
                            allows_absence: node.guard == Guard::OptionalField,
                        },
                    ),
                ],
                if node.open {
                    RecordOpenness::Open
                } else {
                    RecordOpenness::Closed
                },
            ),
        };
        let base = ctx.basic(node.base);
        ctx.union(&base, &guarded)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::strategy::ValueTree;
    use proptest::test_runner::TestRunner;

    #[test]
    fn graph_invariants_survive_shrinking_and_backtracking() {
        let mut runner = TestRunner::deterministic();
        for _ in 0..64 {
            let mut tree = arb_graph().new_tree(&mut runner).unwrap();
            for step in 0..128 {
                tree.current().validate();
                if !tree.simplify() {
                    break;
                }
                tree.current().validate();
                if step % 3 == 0 {
                    tree.complicate();
                    tree.current().validate();
                }
            }
        }
    }
}
