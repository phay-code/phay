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
mod tests;
