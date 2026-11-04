//! Establish interval consistency while retaining alternative sets of bounds.
//!
//! An interval `L <= alpha <= U` also requires `L <= U`. [`Saturator`] normalizes
//! that requirement, merges selected bounds into the existing rows, and repeats
//! for any new intervals. Bounds are checked at normalization choice points,
//! before exploring further alternatives. Suspended normalization continuations
//! must finish before a branch can yield. A failed normalization rejects that branch.
//! With well-ordered inputs, a surviving branch admits a substitution; constructing
//! it belongs to the equation stages, not this module.
//!
//! Each branch records exact processed consistency pairs and keeps the bounds
//! chosen to satisfy them. Reusing a pair is valid only with those consequences
//! still present. Strengthened intervals can produce new pairs; histories must
//! never leak between alternatives or be treated as outer emptiness assumptions.
//!
//! Search is depth-first and incremental. Merge frames and nested normalizers
//! share one work allowance. Neither this stage nor its normalizers call the
//! public subtype checker, BDD normalization, or witness construction.
//!
//! This implements the saturation role of [Polymorphic Functions, Part 2],
//! Appendix C.1.2, Figure 9. Retaining every selected consequence in the merged
//! rows supplies the processed-pair invariant of Lemma C.26; separate collections
//! of original and processed constraints are unnecessary.
//!
//! Merging and consistency checks preserve [`super::normalize`]'s finite atom/component
//! vocabulary. Each nontrivial expansion adds a previously unprocessed exact
//! pair to its branch, and each normalizer has finitely many alternatives.
//! Detaching a prefix only moves selected unfinished work; it adds no choices.
//! Thus the search is finite on supported inputs without BDD normalization.
//!
//! [Polymorphic Functions, Part 2]: https://www.irif.fr/~gc/papers/polydeuces-part2.pdf

use super::merge::MergedConstraintSet;
use super::normalize::{Normalization, Normalizer};
use super::{Bound, Constraint, VariableRegistry};
use crate::types::{TypeConfig, TypeContext};
use std::rc::Rc;
use std::task::Poll;

/// One alternative's intervals and the consistency expansions supporting them.
#[derive(Clone)]
struct Branch<V> {
    /// Original bounds and every consequence chosen so far; never discard rows.
    merged: MergedConstraintSet,
    /// Exact pairs, not semantic-equality classes. A saved normalization base
    /// may record a pair before its consequences are complete. Children retain
    /// selected prefixes and their continuations; none may yield while any
    /// required normalization continuation is unfinished.
    /// Linear lookup needs no consumer hashing or ordering.
    processed: Vec<Constraint>,
    /// Suspended required normalizations, newest first. They own constructor
    /// scopes and must finish before this branch can yield. Clone with the bounds
    /// and processed history when consistency normalization offers alternatives.
    continuations: Vec<Normalizer<V>>,
}

impl<V> Default for Branch<V> {
    fn default() -> Self {
        Self {
            merged: MergedConstraintSet::default(),
            processed: Vec::new(),
            continuations: Vec::new(),
        }
    }
}

/// A deferred stage in one branch, stored on a LIFO depth-first frontier.
enum Frame<V> {
    /// Conjoin these bounds before testing for another unprocessed interval.
    Merge {
        /// State before incorporating this frame's bounds.
        branch: Branch<V>,
        bounds: Vec<Bound>,
    },
    /// Retain the unchanged base and cursor while exploring each returned
    /// alternative or prefix in a child branch. The base cannot itself yield.
    Normalize {
        branch: Branch<V>,
        normalizer: Normalizer<V>,
    },
}

/// Owns the search for consistent alternatives over one immutable query registry.
///
/// All IDs and handles must belong to the query's registry and type context.
/// Reached definitions must resolve with the correct arity and remain fixed
/// during the search. They must be regular and contractive with a finite
/// reachable instantiated component graph. No new variables or constructor
/// components are introduced here, so exact structural consistency pairs range
/// over a finite Boolean closure without canonicalizing BDDs.
///
/// Construction only saves state; it performs no BDD work or source calls.
/// Nested normalizers share the registry without borrowing it or the context.
/// Each result retains the original bounds and all selected consequences.
/// Every normalization continuation must be complete, not just consistent
/// with the bounds accumulated before its suspension.
/// Results need not be minimal or distinct, and no substitution is extracted.
pub(crate) struct Saturator<V> {
    /// Shared with every normalizer so IDs and isolation order cannot diverge.
    registry: Rc<VariableRegistry<V>>,
    /// Deferred base cursors and child work; the child is explored first.
    pending: Vec<Frame<V>>,
}

impl<V: Clone + Eq> Saturator<V> {
    /// Starts from one well-ordered bound conjunction and snapshots its registry.
    /// Bounds are copied but not merged until the first pull.
    pub(crate) fn new(bounds: &[Bound], registry: &VariableRegistry<V>) -> Self {
        Self {
            registry: Rc::new(registry.clone()),
            pending: vec![Frame::Merge {
                branch: Branch::default(),
                bounds: bounds.to_vec(),
            }],
        }
    }

    /// Starts from raw inequalities using a snapshot of a finished registry.
    /// It must contain all syntactic input variables, including non-free ones.
    pub(crate) fn from_constraints(
        constraints: &[Constraint],
        registry: &VariableRegistry<V>,
    ) -> Self {
        Self::with_registry(constraints, Rc::new(registry.clone()))
    }

    /// Starts raw-constraint normalization with the query's shared registry.
    /// All variable roles and IDs must be final before creating any cursor.
    pub(crate) fn with_registry(
        constraints: &[Constraint],
        registry: Rc<VariableRegistry<V>>,
    ) -> Self {
        Self {
            pending: vec![Frame::Normalize {
                branch: Branch::default(),
                normalizer: Normalizer::with_registry(constraints, registry.clone()),
            }],
            registry,
        }
    }

    /// Returns the registry needed to interpret row IDs in yielded alternatives.
    pub(crate) fn registry(&self) -> &VariableRegistry<V> {
        &self.registry
    }

    /// Yields one saturated conjunction, leaving remaining choices deferred.
    ///
    /// A result with no rows is unconditional, not exhaustion. `None` means the
    /// frontier is exhausted and stays exhausted. Use the original context and
    /// unchanged reached definitions across calls. To construct a witness, pass
    /// the result and [`Self::registry`] to `EquationSystem::from_saturated`.
    ///
    /// # Panics
    ///
    /// Panics for invalid bound IDs or protected isolated variables, unregistered
    /// variables reached by normalization, or undefined/wrong-arity references.
    /// Context mixing and malformed noncontractive graphs are unsupported.
    pub(crate) fn next<T: TypeConfig<Var = V>>(
        &mut self,
        context: &mut TypeContext<T>,
    ) -> Option<MergedConstraintSet> {
        loop {
            let mut fuel = usize::MAX;
            if let Poll::Ready(result) = self.poll_next(context, &mut fuel) {
                return result;
            }
        }
    }

    /// Advances merge frames and normalizer tasks using the same `fuel` counter.
    ///
    /// A merge consumes one unit; nested normalizers consume units per task.
    /// Before returning `Pending`, restore the popped frame with its exact
    /// cursor state. No history or alternative is lost, and suspension says
    /// nothing about solvability. Individual Boolean operations and predicate
    /// calls are not preempted. The contracts of [`Self::next`] also apply.
    pub(crate) fn poll_next<T: TypeConfig<Var = V>>(
        &mut self,
        context: &mut TypeContext<T>,
        fuel: &mut usize,
    ) -> Poll<Option<MergedConstraintSet>> {
        while let Some(frame) = self.pending.pop() {
            if *fuel == 0 {
                self.pending.push(frame);
                return Poll::Pending;
            }
            match frame {
                Frame::Merge { mut branch, bounds } => {
                    *fuel -= 1;
                    branch.merged.extend(context, &self.registry, &bounds);
                    let fresh = branch.merged.rows().iter().find_map(|row| {
                        let pair = Constraint {
                            subtype: row.lower,
                            supertype: row.upper,
                        };
                        // Exact bottom/top/equal handles are tautologies. Testing
                        // them structurally avoids unnecessary consistency work.
                        (row.lower != context.bottom()
                            && row.upper != context.top()
                            && row.lower != row.upper
                            && !branch.processed.contains(&pair))
                        .then_some(pair)
                    });
                    let Some(pair) = fresh else {
                        if let Some(normalizer) = branch.continuations.pop() {
                            self.pending.push(Frame::Normalize { branch, normalizer });
                            continue;
                        }
                        return Poll::Ready(Some(branch.merged));
                    };
                    // This base cannot yield. Every child merges its chosen
                    // consequences and finishes all detached continuations first.
                    branch.processed.push(pair);
                    self.pending.push(Frame::Normalize {
                        branch,
                        normalizer: Normalizer::with_registry(&[pair], self.registry.clone()),
                    });
                }
                Frame::Normalize {
                    branch,
                    mut normalizer,
                } => match normalizer.poll_progress(context, fuel) {
                    Poll::Ready(Some(result)) => {
                        let mut child = branch.clone();
                        let bounds = match result {
                            Normalization::Complete(bounds) => bounds,
                            Normalization::Progress {
                                bounds,
                                continuation,
                            } => {
                                child.continuations.push(continuation);
                                bounds
                            }
                        };
                        // Save the base first, then explore its child. Resuming
                        // the base must not inherit this child's later bounds.
                        self.pending.push(Frame::Normalize { branch, normalizer });
                        self.pending.push(Frame::Merge {
                            branch: child,
                            bounds,
                        });
                    }
                    Poll::Ready(None) => {}
                    Poll::Pending => {
                        self.pending.push(Frame::Normalize { branch, normalizer });
                        return Poll::Pending;
                    }
                },
            }
        }
        Poll::Ready(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::constraints::{BoundsRow, VariableRole, is_solvable};
    use crate::poly::Substitution;
    use crate::testing::{Basic, Cfg, Ctx, Expr, Var, arb_expr, assert_semantically_equal};
    use proptest::prelude::*;

    fn c(subtype: crate::types::Dnfs, supertype: crate::types::Dnfs) -> Constraint {
        Constraint { subtype, supertype }
    }

    #[test]
    fn variable_only_target_conjunction_has_bounded_exhaustive_saturation() {
        // Seed 4308835528039563319: isolating a before splitting the target a & p
        // combines circular bounds with a protected conjunct. Exhaustion must
        // not enumerate thousands of repeated proofs of the same intervals.
        let mut ctx = Ctx::new_test();
        let a = ctx.var(Var::Free(2));
        let b = ctx.var(Var::Free(0));
        let p = ctx.var(Var::Free(1));
        let pair = ctx.product(&a, &b);
        let protected_pair = ctx.product(&ctx.top(), &p);
        let left = ctx.intersect(&pair, &protected_pair);
        let int = ctx.basic(Basic::Int);
        let intersection = ctx.intersect(&a, &p);
        let right = ctx.union(&intersection, &int);
        let extra = ctx.product(&b, &a);
        let inputs = [c(left, right), c(extra, right)];
        let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[Var::Free(1)]);
        let mut cursor = Saturator::from_constraints(&inputs, &registry);
        let before = crate::testing::type_node_count(&ctx);
        let mut fuel = 1_024;
        let mut results = Vec::new();
        loop {
            match cursor.poll_next(&mut ctx, &mut fuel) {
                Poll::Pending => panic!("variable-only target exceeded its continuation budget"),
                Poll::Ready(None) => break,
                Poll::Ready(Some(result)) => {
                    assert!(results.len() < 32, "redundant saturation alternatives");
                    results.push(result);
                }
            }
        }
        assert!(!results.is_empty());
        assert_eq!(cursor.poll_next(&mut ctx, &mut 0), Poll::Ready(None));
        assert!(crate::testing::type_node_count(&ctx) - before <= 1_024);
        for result in &results {
            assert!(is_saturated(&mut ctx, &registry, result));
        }
        let str_ = ctx.basic(Basic::Str);
        let pair = ctx.product(&int, &str_);
        let choices = [ctx.bottom(), ctx.top(), int, str_, pair];
        for first in choices {
            for second in choices {
                let mut sigma = Substitution::new();
                sigma.bind(Var::Free(2), first);
                sigma.bind(Var::Free(0), second);
                // These replacements are ground types. With p protected, the
                // second product can fit in a & p only when a or b is empty:
                // otherwise assigning p = bottom supplies a counterexample.
                let expected = first == ctx.bottom() || second == ctx.bottom();
                let actual = results
                    .iter()
                    .any(|result| rows_satisfied(&mut ctx, &registry, result.rows(), &sigma));
                assert_eq!(actual, expected);
            }
        }
    }

    #[test]
    fn shared_arrow_difference_has_bounded_saturation() {
        // Seed 16685874169019072554: the known arrow-only source must expose
        // the target conjunction alpha & ~(alpha -> beta) before isolation.
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(3));
        let beta = ctx.var(Var::Free(0));
        let parameter = Var::Bound(128);
        let p = ctx.var(parameter.clone());
        let int = ctx.basic(Basic::Int);
        let str_ = ctx.basic(Basic::Str);
        let empty = ctx.intersect(&int, &str_);
        let arrow = ctx.arrow(&alpha, &beta);
        let original = ctx.diff(&alpha, &arrow);
        let mut witness = Substitution::new();
        witness.bind(Var::Free(3), ctx.arrow(&p, &empty));
        witness.bind(Var::Free(0), ctx.bottom());
        let target = ctx.substitute(&witness, &original);
        let inputs = [c(original, target), c(target, original)];
        let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[parameter]);
        let mut cursor = Saturator::from_constraints(&inputs, &registry);
        let before = crate::testing::type_node_count(&ctx);
        let mut fuel = 512;
        let Poll::Ready(Some(result)) = cursor.poll_next(&mut ctx, &mut fuel) else {
            panic!("shared arrow difference exceeded its continuation budget");
        };
        assert!(crate::testing::type_node_count(&ctx) - before <= 1_024);
        assert!(is_saturated(&mut ctx, &registry, &result));
    }

    #[test]
    fn record_union_witness_has_bounded_saturation() {
        use crate::types::{FieldType, RecordOpenness};
        // The empty record arm is not structurally bottom. Repeated named-field
        // assignments must not multiply equivalent proofs of its exclusion.
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let beta = ctx.var(Var::Free(1));
        let int = ctx.basic(Basic::Int);
        let str_ = ctx.basic(Basic::Str);
        let impossible = ctx.intersect(&int, &str_);
        let left = ctx.record(
            [
                ("x", FieldType::required(alpha)),
                ("z", FieldType::required(alpha)),
                ("w", FieldType::required(alpha)),
            ],
            RecordOpenness::Closed,
        );
        let right = ctx.record(
            [
                ("z", FieldType::required(impossible)),
                ("w", FieldType::required(beta)),
            ],
            RecordOpenness::Closed,
        );
        let original = ctx.union(&left, &right);
        let pair = ctx.product(&int, &int);
        let mut witness = Substitution::new();
        witness.bind(Var::Free(0), pair);
        witness.bind(Var::Free(1), ctx.top());
        let target = ctx.substitute(&witness, &original);
        let inputs = [c(original, target), c(target, original)];
        let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[]);
        let mut cursor = Saturator::from_constraints(&inputs, &registry);
        let before = crate::testing::type_node_count(&ctx);
        let mut fuel = 512;
        let Poll::Ready(Some(result)) = cursor.poll_next(&mut ctx, &mut fuel) else {
            panic!("record union witness exceeded its continuation budget");
        };
        assert!(crate::testing::type_node_count(&ctx) - before <= 2_048);
        assert!(is_saturated(&mut ctx, &registry, &result));
    }

    #[test]
    fn shared_record_fields_witness_has_bounded_saturation() {
        use crate::types::{FieldType, RecordOpenness};
        // Shape of the persisted public solver regression. Product-valued and
        // basic-valued replacements are disjoint, but shared field variables
        // create many conflicting partial alternatives without early saturation.
        for difference in [false, true] {
            let mut ctx = Ctx::new_test();
            let variables: Vec<_> = (0..4).map(Var::Free).collect();
            let values: Vec<_> = variables.iter().map(|var| ctx.var(var.clone())).collect();
            let left = ctx.record(
                [
                    ("x", FieldType::required(values[0])),
                    ("z", FieldType::optional(values[1])),
                    ("w", FieldType::optional(values[2])),
                ],
                RecordOpenness::Closed,
            );
            let right = ctx.record(
                [
                    ("x", FieldType::required(values[3])),
                    ("z", FieldType::optional(values[3])),
                    ("w", FieldType::required(values[3])),
                ],
                RecordOpenness::Open,
            );
            let original = if difference {
                ctx.diff(&left, &right)
            } else {
                ctx.union(&left, &right)
            };
            let int = ctx.basic(Basic::Int);
            let pair = ctx.product(&int, &int);
            let str_ = ctx.basic(Basic::Str);
            let bool_ = ctx.basic(Basic::Bool);
            let basic = ctx.union(&str_, &bool_);
            let parameter = Var::Bound(128);
            let p = ctx.var(parameter.clone());
            let other = ctx.diff(&basic, &p);
            let mut witness = Substitution::new();
            for (i, variable) in variables.into_iter().enumerate() {
                witness.bind(variable, [pair, other][i % 2]);
            }
            let target = ctx.substitute(&witness, &original);
            let inputs = [c(original, target), c(target, original)];
            let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[parameter]);
            let mut cursor = Saturator::from_constraints(&inputs, &registry);
            let before = crate::testing::type_node_count(&ctx);
            let mut fuel = 8_192;
            let Poll::Ready(Some(result)) = cursor.poll_next(&mut ctx, &mut fuel) else {
                panic!("shared record witness exceeded its continuation budget");
            };
            assert!(crate::testing::type_node_count(&ctx) - before <= 8_192);
            assert!(is_saturated(&mut ctx, &registry, &result));
        }
    }

    #[test]
    fn normalization_prefixes_do_not_yield_before_their_required_tail() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let beta = ctx.var(Var::Free(1));
        let gamma = ctx.var(Var::Free(2));
        let int = ctx.basic(Basic::Int);
        let str_ = ctx.basic(Basic::Str);
        let pair = ctx.product(&beta, &gamma);
        let inputs = [c(int, alpha), c(pair, ctx.bottom()), c(alpha, str_)];
        let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[]);
        let mut cursor = Saturator::from_constraints(&inputs, &registry);
        let mut finished = false;
        for _ in 0..256 {
            match cursor.poll_next(&mut ctx, &mut 1) {
                Poll::Pending => {}
                Poll::Ready(Some(_)) => panic!("a prefix cannot discharge the conflicting tail"),
                Poll::Ready(None) => {
                    finished = true;
                    break;
                }
            }
        }
        assert!(finished);
        assert_eq!(cursor.poll_next(&mut ctx, &mut 0), Poll::Ready(None));
    }

    #[test]
    fn constructed_arrow_witnesses_have_bounded_saturation() {
        use crate::types::{FieldType, RecordOpenness};
        // The earlier arrow-only witness outlier: alpha is empty and beta is
        // the full function kind. Exercise the compound constructor roots too.
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let beta = ctx.var(Var::Free(1));
        let a = ctx.arrow(&alpha, &ctx.top());
        let b = ctx.arrow(&beta, &alpha);
        let int = ctx.basic(Basic::Int);
        let str_ = ctx.basic(Basic::Str);
        let impossible = ctx.intersect(&int, &str_);
        let all_arrows = ctx.arrow(&ctx.top(), &ctx.top());
        let mut witness = Substitution::new();
        witness.bind(Var::Free(0), impossible);
        witness.bind(Var::Free(1), all_arrows);
        let fields = [("x", FieldType::required(a)), ("y", FieldType::optional(b))];
        let cases = [
            ctx.product(&a, &b),
            ctx.arrow(&a, &b),
            ctx.record(fields, RecordOpenness::Closed),
            ctx.record(fields, RecordOpenness::Open),
            ctx.union(&a, &b),
            ctx.intersect(&a, &b),
            ctx.not(&a),
            ctx.diff(&a, &b),
        ];
        for original in cases {
            let target = ctx.substitute(&witness, &original);
            let inputs = [c(original, target), c(target, original)];
            let registry = VariableRegistry::from_constraints(&ctx, &inputs, &[]);
            let mut cursor = Saturator::from_constraints(&inputs, &registry);
            let mut fuel = 8_192;
            let Poll::Ready(Some(result)) = cursor.poll_next(&mut ctx, &mut fuel) else {
                panic!("constructed arrow witness exceeded its continuation budget");
            };
            assert!(is_saturated(&mut ctx, &registry, &result));
        }
    }

    #[test]
    fn nested_product_instance_has_bounded_saturation() {
        // Reduced from matching seed 2997696180853112991. The positive and
        // negative constructors must be checked before isolating their shared
        // outer variable. Otherwise consistency queries keep expanding its bounds.
        // Sharing the first-component variable with the nested exclusion makes
        // containment impossible; an independent excluded variable can be bottom.
        for shared in [true, false] {
            let mut ctx = Ctx::new_test();
            let first = ctx.var(Var::Free(2));
            let second = ctx.var(Var::Free(0));
            let int = ctx.basic(Basic::Int);
            let excluded_first = ctx.not(&int);
            let excluded_value = if shared { first } else { ctx.var(Var::Free(3)) };
            let excluded_second = ctx.product(&ctx.top(), &excluded_value);
            let inner = ctx.product(&second, &second);
            let right = ctx.var(Var::Free(1));
            let current = ctx.product(&inner, &right);
            let positive = ctx.product(&first, &second);
            let negative = ctx.product(&excluded_first, &excluded_second);
            let ancestor = ctx.diff(&positive, &negative);
            let ancestor = ctx.intersect(&ancestor, &second);
            let bound = ctx.var(Var::Bound(0));
            let ancestor = ctx.diff(&ancestor, &bound);
            let (constraints, registry) = crate::constraints::instance_constraints(
                &mut ctx,
                &current,
                &ancestor,
                std::slice::from_ref(&ancestor),
            );
            let mut cursor = Saturator::from_constraints(&constraints, &registry);
            let before = crate::testing::type_node_count(&ctx);
            let mut fuel = 128;
            let result = cursor.poll_next(&mut ctx, &mut fuel);
            assert!(crate::testing::type_node_count(&ctx) - before <= 64);
            if shared {
                assert_eq!(result, Poll::Ready(None));
                assert_eq!(cursor.poll_next(&mut ctx, &mut 0), Poll::Ready(None));
            } else {
                assert!(matches!(result, Poll::Ready(Some(_))));
            }
        }
    }

    #[test]
    fn adversarial_large_union_bounds_preserve_correlations_and_protection() {
        use crate::testing::type_node_count;
        for size in [8, 16, 32, 64] {
            // Valid distribution; impossible protected bounds; and the same
            // apparent conflict solved by setting all substitutable tags empty.
            for (compatible, protect_tags) in [(true, true), (false, true), (false, false)] {
                let mut context = Ctx::new_test();
                let int = context.basic(Basic::Int);
                let str_ = context.basic(Basic::Str);
                let variables: Vec<_> = (0..size).map(|i| Var::Bound(i as u32)).collect();
                let tags: Vec<_> = variables
                    .iter()
                    .map(|var| context.var(var.clone()))
                    .collect();
                let component = tags
                    .iter()
                    .rev()
                    .fold(context.bottom(), |ty, tag| context.union(tag, &ty));
                let arms: Vec<_> = tags.iter().map(|tag| context.product(&int, tag)).collect();
                let lower = arms
                    .iter()
                    .rev()
                    .fold(context.bottom(), |ty, arm| context.union(arm, &ty));
                let upper = if compatible {
                    context.product(&int, &component)
                } else {
                    context.product(&str_, &context.top())
                };
                let alpha = context.var(Var::Free(0));
                let inputs = [c(lower, alpha), c(alpha, upper)];
                let protected = if protect_tags {
                    variables.clone()
                } else {
                    vec![]
                };
                let registry = VariableRegistry::from_constraints(&context, &inputs, &protected);
                let mut cursor = Saturator::from_constraints(&inputs, &registry);
                // Four-kind bounds add record-shell normalization work per tag.
                // Keep the same linear continuation budget, with that overhead.
                let allowance = 20 * size + 64;
                let mut fuel = allowance;
                let before = type_node_count(&context);
                let result = match cursor.poll_next(&mut context, &mut fuel) {
                    Poll::Ready(result) => result,
                    Poll::Pending => panic!("large bound fixture exceeded its work allowance"),
                };
                let searched = type_node_count(&context) - before;
                assert_eq!(result.is_some(), compatible || !protect_tags);
                if let Some(result) = result {
                    let id = registry.id(&Var::Free(0)).unwrap();
                    let row = result.rows().iter().find(|row| row.variable == id).unwrap();
                    // Merging changes lazy storage shape. Compare Boolean
                    // differences, without canonicalizing the large diagrams.
                    let actual_lower = row.lower;
                    let actual_upper = row.upper;
                    assert_eq!(context.diff(&actual_lower, &lower), context.bottom());
                    assert_eq!(context.diff(&lower, &actual_lower), context.bottom());
                    assert_eq!(context.diff(&actual_upper, &upper), context.bottom());
                    assert_eq!(context.diff(&upper, &actual_upper), context.bottom());
                    if !protect_tags {
                        for variable in &variables {
                            let id = registry.id(variable).unwrap();
                            let row = result.rows().iter().find(|row| row.variable == id).unwrap();
                            assert_eq!(row.upper, context.bottom());
                        }
                    }
                }
                // Lazy difference avoids exclusion prefixes in normalization.
                // Incremental lower-bound merging still retains quadratic
                // intermediate allocation, despite a linear final graph.
                assert!(
                    searched <= size * size / 2 + 2 * size + 16,
                    "size={size} compatible={compatible} protected={protect_tags} searched={searched}"
                );
            }
        }
    }

    #[test]
    fn one_step_pulls_preserve_saturation_and_exhaustion() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let beta = context.var(Var::Bound(0));
        let int = context.basic(Basic::Int);
        let bool_ = context.basic(Basic::Bool);
        let both = context.union(&int, &bool_);
        let pair = context.product(&alpha, &beta);
        let inputs = [c(int, alpha), c(alpha, both), c(pair, context.bottom())];
        let registry = VariableRegistry::from_constraints(&context, &inputs, &[]);
        let expected = all(&mut context, &inputs, &registry);
        assert!(!expected.is_empty());
        let mut cursor = Saturator::from_constraints(&inputs, &registry);
        assert_eq!(cursor.poll_next(&mut context, &mut 0), Poll::Pending);
        let mut actual = Vec::new();
        let mut finished = false;
        for _ in 0..10_000 {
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

    fn all(
        context: &mut Ctx,
        constraints: &[Constraint],
        registry: &VariableRegistry<Var>,
    ) -> Vec<MergedConstraintSet> {
        let mut cursor = Saturator::from_constraints(constraints, registry);
        let mut results = Vec::new();
        while let Some(result) = cursor.next(context) {
            assert!(
                results.len() < 4096,
                "unexpectedly many saturated alternatives"
            );
            results.push(result);
        }
        assert_eq!(cursor.next(context), None);
        results
    }

    fn rows_satisfied(
        context: &mut Ctx,
        registry: &VariableRegistry<Var>,
        rows: &[BoundsRow],
        sigma: &Substitution<Cfg>,
    ) -> bool {
        rows.iter().all(|row| {
            let variable = context.var(registry.variable(row.variable).clone());
            let variable = context.substitute(sigma, &variable);
            let lower = context.substitute(sigma, &row.lower);
            let upper = context.substitute(sigma, &row.upper);
            context.is_subtype(&lower, &variable) && context.is_subtype(&variable, &upper)
        })
    }

    /// Check Definition C.25 using subtyping only as a finite-type test oracle:
    /// each final consistency pair has a normalized alternative implied by the
    /// final intervals. Solution equivalence alone would not prove saturation.
    fn is_saturated(
        context: &mut Ctx,
        registry: &VariableRegistry<Var>,
        merged: &MergedConstraintSet,
    ) -> bool {
        merged.rows().iter().all(|row| {
            let mut normalizer = Normalizer::new(&[c(row.lower, row.upper)], registry);
            while let Some(bounds) = normalizer.next(context) {
                if bounds.iter().all(|&bound| {
                    let (variable, ty, lower) = match bound {
                        Bound::Lower { variable, ty } => (variable, ty, true),
                        Bound::Upper { variable, ty } => (variable, ty, false),
                    };
                    let existing = merged.rows().iter().find(|row| row.variable == variable);
                    if lower {
                        let implied = existing.map_or(context.bottom(), |row| row.lower);
                        context.is_subtype(&ty, &implied)
                    } else {
                        let implied = existing.map_or(context.top(), |row| row.upper);
                        context.is_subtype(&implied, &ty)
                    }
                }) {
                    return true;
                }
            }
            false
        })
    }

    #[test]
    fn empty_and_unconditional_inputs_are_solvable() {
        let mut context = Ctx::new_test();
        let registry = VariableRegistry::from_constraints(&context, &[], &[]);
        let mut cursor = Saturator::new(&[], &registry);
        assert_eq!(
            cursor.next(&mut context),
            Some(MergedConstraintSet::default())
        );
        assert_eq!(cursor.next(&mut context), None);
        assert!(is_solvable(&mut context, &[], &[]));
        let int = context.basic(Basic::Int);
        let top = context.top();
        assert!(is_solvable(&mut context, &[c(int, top)], &[]));
        let bottom = context.bottom();
        assert!(!is_solvable(&mut context, &[c(int, bottom)], &[]));
    }

    #[test]
    fn compatible_conflicting_and_one_sided_intervals() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let int = context.basic(Basic::Int);
        let bool_ = context.basic(Basic::Bool);
        let both = context.union(&int, &bool_);
        assert!(is_solvable(
            &mut context,
            &[c(int, alpha), c(alpha, both)],
            &[]
        ));
        assert!(!is_solvable(
            &mut context,
            &[c(int, alpha), c(alpha, bool_)],
            &[]
        ));
        assert!(is_solvable(&mut context, &[c(int, alpha)], &[]));
        assert!(is_solvable(&mut context, &[c(alpha, bool_)], &[]));
        assert!(!is_solvable(
            &mut context,
            &[c(int, alpha), c(bool_, alpha), c(alpha, int)],
            &[]
        ));
    }

    #[test]
    fn consistency_propagates_through_other_variables() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let beta = context.var(Var::Free(1));
        let gamma = context.var(Var::Free(2));
        let int = context.basic(Basic::Int);
        let bool_ = context.basic(Basic::Bool);
        let chain = [
            c(int, alpha),
            c(alpha, beta),
            c(beta, gamma),
            c(gamma, bool_),
        ];
        assert!(!is_solvable(&mut context, &chain, &[]));
        let compatible = [chain[0], chain[1], chain[2], c(gamma, int)];
        assert!(is_solvable(&mut context, &compatible, &[]));
    }

    #[test]
    fn changed_rows_are_rechecked_after_an_earlier_pair_succeeded() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let beta = context.var(Var::Free(1));
        let int = context.basic(Basic::Int);
        let bool_ = context.basic(Basic::Bool);
        let both = context.union(&int, &bool_);
        let wide = context.product(&context.top(), &int);
        let restricted = context.product(&alpha, &context.top());
        // Alpha's first interval is consistent. Beta's consistency later forces
        // top <= alpha through a constructor component, contradicting that interval.
        let constraints = [
            c(int, alpha),
            c(alpha, both),
            c(wide, beta),
            c(beta, restricted),
        ];
        assert!(!is_solvable(&mut context, &constraints, &[]));
    }

    #[test]
    fn alternatives_backtrack_without_leaking_rows_or_processed_pairs() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let beta = context.var(Var::Free(1));
        let gamma = context.var(Var::Free(2));
        let pair = context.product(&beta, &gamma);
        let bottom = context.bottom();
        let int = context.basic(Basic::Int);
        let constraints = [c(pair, alpha), c(alpha, bottom), c(int, beta)];
        let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);
        let results = all(&mut context, &constraints, &registry);
        assert_eq!(results.len(), 1);
        let b = registry.id(&Var::Free(1)).unwrap();
        let g = registry.id(&Var::Free(2)).unwrap();
        let br = results[0]
            .rows()
            .iter()
            .find(|row| row.variable == b)
            .unwrap();
        let gr = results[0]
            .rows()
            .iter()
            .find(|row| row.variable == g)
            .unwrap();
        assert_eq!(br.lower, int);
        assert_eq!(br.upper, context.top()); // Failed beta <= bottom did not leak.
        assert_semantically_equal(&mut context, &gr.upper, &bottom);
        assert!(is_solvable(&mut context, &constraints, &[]));
        let bool_ = context.basic(Basic::Bool);
        let impossible = [
            constraints[0],
            constraints[1],
            constraints[2],
            c(bool_, gamma),
        ];
        assert!(!is_solvable(&mut context, &impossible, &[]));
    }

    #[test]
    fn all_surviving_alternatives_remain_available() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let beta = context.var(Var::Free(1));
        let gamma = context.var(Var::Free(2));
        let pair = context.product(&beta, &gamma);
        let bottom = context.bottom();
        let constraints = [c(pair, alpha), c(alpha, bottom)];
        let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);
        let results = all(&mut context, &constraints, &registry);
        assert_eq!(results.len(), 2);
        for (result, variable) in results.iter().zip([Var::Free(1), Var::Free(2)]) {
            let id = registry.id(&variable).unwrap();
            let row = result.rows().iter().find(|row| row.variable == id).unwrap();
            assert_semantically_equal(&mut context, &row.upper, &bottom);
        }
    }

    #[test]
    fn identical_pairs_from_distinct_rows_share_their_chosen_consequences() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let beta = context.var(Var::Free(1));
        let gamma = context.var(Var::Free(2));
        let delta = context.var(Var::Free(3));
        let pair = context.product(&gamma, &delta);
        let bottom = context.bottom();
        let constraints = [
            c(pair, alpha),
            c(alpha, bottom),
            c(pair, beta),
            c(beta, bottom),
        ];
        let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);
        let results = all(&mut context, &constraints, &registry);
        assert_eq!(results.len(), 2);
        for (result, variable) in results.iter().zip([Var::Free(2), Var::Free(3)]) {
            let id = registry.id(&variable).unwrap();
            let row = result.rows().iter().find(|row| row.variable == id).unwrap();
            assert_semantically_equal(&mut context, &row.upper, &bottom);
            assert!(is_saturated(&mut context, &registry, result));
        }
    }

    #[test]
    fn constructor_consistency_checks_product_and_arrow_variance() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let beta = context.var(Var::Free(1));
        let int = context.basic(Basic::Int);
        let bool_ = context.basic(Basic::Bool);
        let top = context.top();
        let pair = context.product(&beta, &int);
        let expected = context.product(&bool_, &top);
        let constraints = [c(pair, alpha), c(alpha, expected), c(int, beta)];
        assert!(!is_solvable(&mut context, &constraints, &[]));
        let function = context.arrow(&beta, &int);
        let expected = context.arrow(&bool_, &top);
        // Contravariance forces Bool <= beta, which conflicts with beta <= Int.
        let constraints = [c(function, alpha), c(alpha, expected), c(beta, int)];
        assert!(!is_solvable(&mut context, &constraints, &[]));
        let constraints = [c(function, alpha), c(alpha, expected), c(bool_, beta)];
        assert!(is_solvable(&mut context, &constraints, &[]));
    }

    #[test]
    fn protected_and_non_free_variables_keep_query_local_roles() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Bound(0));
        let beta = context.var(Var::Free(0));
        let int = context.basic(Basic::Int);
        assert!(is_solvable(&mut context, &[c(int, alpha)], &[]));
        assert!(!is_solvable(
            &mut context,
            &[c(int, alpha)],
            &[Var::Bound(0)]
        ));
        assert!(is_solvable(
            &mut context,
            &[c(beta, alpha)],
            &[Var::Bound(0)]
        ));
        let correlated = context.intersect(&alpha, &int);
        // A witness may itself mention a protected variable: beta = alpha & Int.
        assert!(is_solvable(
            &mut context,
            &[c(correlated, beta), c(beta, alpha)],
            &[Var::Bound(0)]
        ));
        // Instantiating beta cannot make Int a subtype of an arbitrary protected alpha.
        assert!(!is_solvable(
            &mut context,
            &[c(int, beta), c(beta, alpha)],
            &[Var::Bound(0)]
        ));
    }

    #[test]
    fn cursor_and_boolean_existence_leave_deferred_alternatives_unvisited() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let def = context.new_def_id();
        let unresolved = context.reference(def.clone(), vec![]);
        let pair = context.product(&context.bottom(), &unresolved);
        let constraints = [c(pair, alpha), c(alpha, context.bottom())];
        let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);
        let id = registry.id(&Var::Free(0)).unwrap();
        let bounds = [
            Bound::Lower {
                variable: id,
                ty: pair,
            },
            Bound::Upper {
                variable: id,
                ty: context.bottom(),
            },
        ];
        let before = (
            context.basics.node_count(),
            context.products.node_count(),
            context.arrows.node_count(),
            context.records.node_count(),
        );
        let mut cursor = Saturator::new(&bounds, &registry);
        assert_eq!(
            before,
            (
                context.basics.node_count(),
                context.products.node_count(),
                context.arrows.node_count(),
                context.records.node_count()
            )
        );
        assert!(cursor.next(&mut context).is_some());
        assert!(is_solvable(&mut context, &constraints, &[]));
        let int = context.basic(Basic::Int);
        context.define(def, vec![], int);
        assert_eq!(cursor.next(&mut context), None);
    }

    #[test]
    fn contractive_recursive_bounds_can_survive_without_extracting_a_substitution() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let int = context.basic(Basic::Int);
        let pair = context.product(&int, &alpha);
        let body = context.union(&int, &pair);
        assert!(is_solvable(
            &mut context,
            &[c(body, alpha), c(alpha, body)],
            &[]
        ));
        let bool_ = context.basic(Basic::Bool);
        let pair = context.product(&bool_, &context.top());
        let upper = context.union(&int, &pair);
        assert!(!is_solvable(
            &mut context,
            &[c(body, alpha), c(alpha, upper)],
            &[]
        ));
    }

    #[test]
    fn repeated_recursive_consistency_pairs_terminate_and_retain_their_consequences() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let lower = context.product(&context.top(), &alpha);
        let upper = context.product(&alpha, &context.top());
        let constraints = [c(lower, alpha), c(alpha, upper)];
        let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);
        // The first alternative forces alpha = top and fails. The second forces
        // alpha = bottom. Its changed interval generates (top x alpha) <= bottom,
        // which regenerates alpha <= bottom: the processed pair must end the cycle
        // without forgetting that bound or keeping the failed alternative's bounds.
        let results = all(&mut context, &constraints, &registry);
        assert_eq!(results.len(), 1);
        let variable = registry.id(&Var::Free(0)).unwrap();
        let row = results[0]
            .rows()
            .iter()
            .find(|row| row.variable == variable)
            .unwrap();
        let bottom = context.bottom();
        assert_semantically_equal(&mut context, &row.lower, &lower);
        assert_semantically_equal(&mut context, &row.upper, &bottom);
        assert!(is_saturated(&mut context, &registry, &results[0]));
    }

    #[test]
    fn recursive_reference_consistency_is_independent_of_outer_subtyping() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let parameter = Var::Bound(0);
        let p = context.var(parameter.clone());
        let def = context.new_def_id();
        let recursive = context.reference(def.clone(), vec![p]);
        let body = context.product(&p, &recursive);
        context.define(def.clone(), vec![parameter], body);
        let instance = context.reference(def, vec![alpha]);
        let beta = context.var(Var::Free(1));
        let subject = context.intersect(&alpha, &instance);
        // The normalizer can expose this guarded empty type without Step 5 witnesses.
        let bottom = context.bottom();
        assert!(is_solvable(
            &mut context,
            &[c(subject, beta), c(beta, bottom)],
            &[Var::Free(0)]
        ));
        let int = context.basic(Basic::Int);
        assert!(!is_solvable(
            &mut context,
            &[c(int, beta), c(beta, instance)],
            &[Var::Free(0)]
        ));
    }

    fn arb_basic_expr() -> BoxedStrategy<Expr> {
        prop_oneof![
            Just(Expr::Top),
            Just(Expr::Bottom),
            (0u8..2).prop_map(Expr::Var),
            (0u8..3).prop_map(Expr::Basic)
        ]
        .prop_recursive(2, 16, 2, |inner| {
            prop_oneof![
                inner.clone().prop_map(|e| Expr::Not(Box::new(e))),
                (inner.clone(), inner.clone())
                    .prop_map(|(a, b)| Expr::Union(Box::new(a), Box::new(b))),
                (inner.clone(), inner).prop_map(|(a, b)| Expr::Intersect(Box::new(a), Box::new(b))),
            ]
        })
        .boxed()
    }

    proptest! {
        #![proptest_config(ProptestConfig { cases: 256, failure_persistence: None, ..ProptestConfig::default() })]

        #[test]
        fn all_protected_finite_queries_agree_with_subtyping(left in arb_expr(3), right in arb_expr(3)) {
            let mut context = Ctx::new_test();
            let left = left.eval(&mut context);
            let right = right.eval(&mut context);
            let expected = context.is_subtype(&left, &right);
            let protected: Vec<_> = (0..4).map(Var::Free).collect();
            prop_assert_eq!(is_solvable(&mut context, &[c(left, right)], &protected), expected);
        }

        #[test]
        fn saturation_preserves_solutions_under_sample_substitutions(
            left in arb_expr(2), right in arb_expr(2), extra in arb_expr(1),
            replacements in prop::array::uniform4(arb_expr(1)), protected_mask in 0u8..16,
        ) {
            let mut context = Ctx::new_test();
            let left = left.eval(&mut context);
            let right = right.eval(&mut context);
            let extra = extra.eval(&mut context);
            let constraints = [c(left, right), c(extra, right)];
            let protected: Vec<_> = (0..4).filter(|i| protected_mask & (1 << i) != 0).map(Var::Free).collect();
            let registry = VariableRegistry::from_constraints(&context, &constraints, &protected);
            let results = all(&mut context, &constraints, &registry);
            for result in &results {
                prop_assert!(result.rows().windows(2).all(|rows| rows[0].variable < rows[1].variable));
                prop_assert!(result.rows().iter().all(|row| registry.role(row.variable) == VariableRole::Substitutable));
                prop_assert!(is_saturated(&mut context, &registry, result));
            }
            let mut sigma = Substitution::new();
            for (index, replacement) in replacements.iter().enumerate() {
                let variable = Var::Free(index as u32);
                if !protected.contains(&variable) {
                    let ty = replacement.eval(&mut context);
                    sigma.bind(variable, ty);
                }
            }
            let expected = constraints.iter().all(|constraint| {
                let l = context.substitute(&sigma, &constraint.subtype);
                let r = context.substitute(&sigma, &constraint.supertype);
                context.is_subtype(&l, &r)
            });
            let actual = results.iter().any(|result| rows_satisfied(&mut context, &registry, result.rows(), &sigma));
            prop_assert_eq!(actual, expected);
        }

        #[test]
        fn finite_basic_solvability_agrees_with_exhaustive_substitution_search(
            left in arb_basic_expr(), right in arb_basic_expr(), extra in arb_basic_expr(),
        ) {
            let mut context = Ctx::new_test();
            let left = left.eval(&mut context);
            let right = right.eval(&mut context);
            let extra = extra.eval(&mut context);
            let basics = [context.basic(Basic::Int), context.basic(Basic::Str), context.basic(Basic::Bool)];
            let mut choices = Vec::new();
            for mask in 0..8 {
                let mut ty = context.bottom();
                for (index, basic) in basics.iter().enumerate() {
                    if mask & (1 << index) != 0 { ty = context.union(&ty, basic); }
                }
                choices.push(ty);
            }
            let alpha = context.var(Var::Free(0));
            let beta = context.var(Var::Free(1));
            // Generated expressions cannot distinguish values within one basic.
            // Confining both variables to three disjoint basics therefore makes these
            // eight subsets a complete search space, not merely sampled witnesses.
            let constraints = [c(left, right), c(extra, right), c(alpha, choices[7]), c(beta, choices[7])];
            let mut expected = false;
            for &a in &choices {
                for &b in &choices {
                    let mut sigma = Substitution::new();
                    sigma.bind(Var::Free(0), a);
                    sigma.bind(Var::Free(1), b);
                    if constraints.iter().all(|constraint| {
                        let l = context.substitute(&sigma, &constraint.subtype);
                        let r = context.substitute(&sigma, &constraint.supertype);
                        context.is_subtype(&l, &r)
                    }) { expected = true; break; }
                }
                if expected { break; }
            }
            prop_assert_eq!(is_solvable(&mut context, &constraints, &[]), expected);
        }
    }
}
