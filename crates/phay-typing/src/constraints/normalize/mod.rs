//! Decompose subtype constraints into alternative conjunctions of variable bounds.
//!
//! This is constraint normalization, not BDD normalization. After ignoring target
//! kinds absent from the source, a target conjunction confined to pairs, functions,
//! or records is split into conjuncts, including variable-only conjunctions.
//! Constructor requirements run before variable literals with the same query registry.
//! Each resulting inequality becomes an emptiness obligation, whose kind fields
//! and streamed BDD paths must all be empty. Constructor rules may offer
//! alternative ways to achieve that. [`Normalizer`] explores one choice at a time;
//! it does not collect the full family before yielding a result.
//!
//! Pending tasks are conjunctive work within a [`Branch`]; saved branches are
//! alternatives. Keep that distinction when changing scheduling. Bounds and
//! guarded constructor assumptions belong to the branch that produced them.
//! A returned bound set can still be inconsistent: merging and saturation
//! must check it before treating it as evidence of solvability.
//! Saturation can also request bound prefixes at choice points. Their detached
//! continuations retain all unfinished obligations and constructor scopes; a
//! prefix alone is never a complete normalized alternative. Inputs with no
//! substitutable variables in their subtype run first, without changing the
//! registry's original variable order.
//!
//! This stage introduces no fresh variables and does not call semantic
//! subtyping, semantic emptiness, or BDD normalization. Reference unfolding
//! and the consumer's basic-type predicate are part of decomposition itself.
//! Its constructor assumptions are independent of the outer subtype query.
//!
//! The rules follow [Polymorphic Functions, Part 2], Appendix C.1.1, and the
//! row-free record normalization of [Revisiting Row Polymorphism], Section 3.3.1.
//!
//! With a finite reachable instantiated component graph, decomposition forms
//! Boolean combinations of a finite atom vocabulary; it introduces no fresh
//! variables or component substitutions beyond definition-argument instantiation.
//! Ordered lazy BDDs over that vocabulary have finitely many structures because
//! every child uses strictly later atoms. Exact guarded constructor assumptions
//! therefore close normalization cycles without canonicalizing BDDs. This is
//! distinct from the outer checker's substitution-instance matching.
//!
//! [Polymorphic Functions, Part 2]: https://www.irif.fr/~gc/papers/polydeuces-part2.pdf
//! [Revisiting Row Polymorphism]: https://doi.org/10.1145/3839505

use super::{
    Bound, Constraint, NormalizedConstraintSet, VariableId, VariableRegistry, VariableRole,
};
use crate::bdd::{Bdd, BddContext, BddPath, BddPaths};
use crate::records::RecordComponents;
use crate::types::{
    ArrowAtom, BasicAtom, Dnfs, FieldType, ProductAtom, RecordAtom, TypeBasic, TypeConfig,
    TypeContext,
};
use std::rc::Rc;
use std::task::Poll;

/// Immutable product components or arrow domain/codomain pairs shared by choices.
type Constructors = Rc<[(Dnfs, Dnfs)]>;

/// Selects the BDD context for a clause; variable bounds still use full types.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Basic,
    Product,
    Arrow,
    Record,
}

impl Kind {
    /// Embeds a kind-local `root` in a full type, with bottom in the other fields.
    /// Complement only after embedding: a variable's upper bound must leave
    /// the other kinds unrestricted, not silently constrain the variable to
    /// this clause's kind. `root` must belong to this kind's BDD context.
    fn embed<T: TypeConfig>(self, context: &TypeContext<T>, root: Bdd) -> Dnfs {
        let mut result = context.bottom();
        match self {
            Self::Basic => result.basics = root,
            Self::Product => result.products = root,
            Self::Arrow => result.arrows = root,
            Self::Record => result.records = root,
        }
        result
    }
}

/// An active constructor-only clause assumed empty within its own expansion.
/// Identity includes the kind because BDD handles are local to each kind's context.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Assumption {
    kind: Kind,
    root: Bdd,
}

/// A required continuation in a branch's LIFO task stack.
/// Splitting an AND adds tasks here; splitting an OR creates another branch.
#[derive(Clone)]
enum Task {
    /// Prioritize inputs whose subtype contains no substitutable variables.
    /// The registry still comes from the original input order.
    Inputs(Rc<[Constraint]>),
    /// Factor a conjunctive structured target, or test emptiness of the difference.
    Constraint(Constraint),
    /// Unfold top-level aliases, then require emptiness of every kind field.
    Empty(Dnfs),
    /// Require every remaining path of one field to be empty.
    Paths {
        /// Selects the BDD context used to resume this cursor.
        kind: Kind,
        cursor: BddPaths,
    },
    /// End a constructor assumption's scope before resuming sibling clauses.
    Leave(Assumption),
    /// Require all negative-product partitions extending this partial partition.
    Product {
        /// Intersection of positive first components minus assigned exclusions.
        first: Dnfs,
        /// Intersection of positive second components minus assigned exclusions.
        second: Dnfs,
        negative: Constructors,
        /// Next negative product to assign to one component's exclusions.
        index: usize,
    },
    /// Try a negative arrow as the witness to emptiness, or move to the next one.
    ArrowChoices {
        positive: Constructors,
        negative: Constructors,
        /// Next negative arrow to try; exhausting these witnesses fails the branch.
        index: usize,
    },
    /// Require all positive-arrow subsets extending this partial subset.
    ArrowPartition {
        /// Negative domain minus the positive domains selected so far.
        domain: Dnfs,
        /// Negated negative codomain intersected with omitted positive codomains.
        codomain: Dnfs,
        positive: Constructors,
        /// Next positive arrow to include in or omit from the subset.
        index: usize,
        /// Enables the codomain disjunct only for strict subsets. The full
        /// subset must establish domain coverage, even for an empty codomain.
        omitted: bool,
    },
    /// Require every assignment of negative records to a violating field/default.
    /// Save one sibling choice at a time, not every possible partition.
    /// An allowed additional-field violation leaves the accumulators unchanged
    /// and makes every named-field refinement for that negative redundant.
    RecordPartition {
        /// Fixed label alignment, positive defaults, and negative constructors.
        components: Rc<RecordComponents>,
        /// Immutable accumulator snapshot shared with the unvisited sibling.
        fields: Rc<[FieldType]>,
        /// Next negative constructor to assign.
        index: usize,
        /// Next explicit field; `fields.len()` denotes additional fields.
        choice: usize,
    },
    /// Try required-field emptiness disjunctively for one complete assignment.
    RecordFields {
        /// Final field accumulators for one negative-constructor assignment.
        fields: Rc<[FieldType]>,
        /// First field not yet offered as an emptiness alternative.
        index: usize,
    },
}

/// One alternative's remaining obligations, accumulated bounds, and active scopes.
/// Clone all three together: a deferred choice must not inherit later sibling work.
#[derive(Clone)]
struct Branch {
    /// Conjunctive work; the last task runs next.
    pending: Vec<Task>,
    /// Requirements chosen so far, not yet checked for mutual consistency.
    bounds: NormalizedConstraintSet,
    /// Active constructor expansions in entry order, paired with `Leave` tasks.
    assumptions: Vec<Assumption>,
}

/// Owns a depth-first search over bound sets for one input conjunction.
///
/// All types must belong to the same context. The immutable registry must contain
/// every input variable, including non-free ones, and may be reused for derived
/// saturation constraints over those variables. Reached definitions must remain
/// fixed, resolve with the correct arity, and be regular and contractive with a
/// finite reachable instantiated component graph.
///
/// Constructor assumptions are exact, kind-local clause handles. Install them
/// only before constructor decomposition, and remove them before sibling clauses.
/// A repeated clause adds no bounds, but the current branch retains requirements
/// chosen during its earlier expansion. Never share conditional proofs between
/// alternatives or import assumptions from the outer subtype checker.
///
/// No context borrow is retained. Cloned tasks share immutable constructor arrays
/// and the registry, but own their BDD cursors, bounds, and assumption stacks.
#[derive(Clone)]
pub(crate) struct Normalizer<V> {
    /// Fixed identities, roles, and isolation order shared with saturation.
    registry: Rc<VariableRegistry<V>>,
    /// Deferred alternatives, with the current or next branch at the end.
    alternatives: Vec<Branch>,
    /// Local deterministic work guard for focused regression tests only.
    #[cfg(test)]
    remaining_steps: Option<usize>,
}

/// A complete alternative or a detached prefix whose remaining proof is suspended.
pub(crate) enum Normalization<V> {
    /// One complete alternative; no unfinished proof remains for these bounds.
    Complete(NormalizedConstraintSet),
    /// A selected bound prefix, not yet an alternative. Resume the detached
    /// branch to finish its required tasks and constructor assumption scopes.
    /// Other alternatives remain in the original cursor under its original base.
    Progress {
        bounds: NormalizedConstraintSet,
        continuation: Normalizer<V>,
    },
}

impl<V: Clone + Eq> Normalizer<V> {
    /// Starts a deferred search with an owned snapshot of the finished registry.
    /// Input handles are copied; no BDD processing or source calls occur here.
    pub(crate) fn new(constraints: &[Constraint], registry: &VariableRegistry<V>) -> Self {
        Self::with_registry(constraints, Rc::new(registry.clone()))
    }

    /// Starts a deferred search sharing the query's immutable registry.
    /// The registry must already contain every syntactic input variable.
    pub(crate) fn with_registry(
        constraints: &[Constraint],
        registry: Rc<VariableRegistry<V>>,
    ) -> Self {
        Self {
            registry,
            #[cfg(test)]
            remaining_steps: None,
            alternatives: vec![Branch {
                pending: if constraints.len() > 1 {
                    vec![Task::Inputs(Rc::from(constraints))]
                } else {
                    constraints.iter().copied().map(Task::Constraint).collect()
                },
                bounds: Vec::new(),
                assumptions: Vec::new(),
            }],
        }
    }

    /// Completes enough tasks to yield one alternative, preserving deferred choices.
    ///
    /// `Some(vec![])` imposes no bounds; it is not exhaustion. A nonempty result
    /// is only a conjunction to merge and saturate, not a solved substitution.
    /// `None` means no alternatives remain. Resume only with the original context
    /// and unchanged reached definitions.
    ///
    /// # Panics
    ///
    /// Panics if an encountered variable is absent from the registry or a reached
    /// reference is undefined or has the wrong arity. Context mixing is unsupported.
    pub(crate) fn next<T: TypeConfig<Var = V>>(
        &mut self,
        context: &mut TypeContext<T>,
    ) -> Option<NormalizedConstraintSet> {
        loop {
            let mut fuel = usize::MAX;
            if let Poll::Ready(result) = self.poll_next(context, &mut fuel) {
                return result;
            }
        }
    }

    /// Processes at most `fuel` tasks, decrementing it once before each `step`.
    ///
    /// Save the whole current branch before returning `Pending`; retrying must
    /// not repeat completed tasks or lose bounds, scopes, or deferred choices.
    /// A branch with no remaining tasks can yield even with zero fuel. The
    /// allowance does not preempt a task's Boolean operations, unfolding, or
    /// consumer predicate calls. Input and panic contracts match [`Self::next`].
    pub(crate) fn poll_next<T: TypeConfig<Var = V>>(
        &mut self,
        context: &mut TypeContext<T>,
        fuel: &mut usize,
    ) -> Poll<Option<NormalizedConstraintSet>> {
        self.poll(context, fuel, false).map(|result| {
            result.map(|result| match result {
                Normalization::Complete(bounds) => bounds,
                Normalization::Progress { .. } => unreachable!("complete normalization requested"),
            })
        })
    }

    /// Like `poll_next`, but detach a bound prefix before exploring another OR
    /// choice. Saturation can reject conflicting prefixes before multiplying
    /// later alternatives. A progress event is not a completed proof: the caller
    /// must retain the bounds and finish its continuation before yielding.
    pub(crate) fn poll_progress<T: TypeConfig<Var = V>>(
        &mut self,
        context: &mut TypeContext<T>,
        fuel: &mut usize,
    ) -> Poll<Option<Normalization<V>>> {
        self.poll(context, fuel, true)
    }

    fn poll<T: TypeConfig<Var = V>>(
        &mut self,
        context: &mut TypeContext<T>,
        fuel: &mut usize,
        yield_prefixes: bool,
    ) -> Poll<Option<Normalization<V>>> {
        while let Some(mut branch) = self.alternatives.pop() {
            let mut failed = false;
            while !branch.pending.is_empty() {
                if *fuel == 0 {
                    self.alternatives.push(branch);
                    return Poll::Pending;
                }
                *fuel -= 1;
                let task = branch.pending.pop().unwrap();
                #[cfg(test)]
                if let Some(remaining) = &mut self.remaining_steps {
                    assert!(*remaining > 0, "normalization step limit reached");
                    *remaining -= 1;
                }
                let alternatives = self.alternatives.len();
                if !self.step(context, &mut branch, task) {
                    failed = true;
                    break;
                }
                if yield_prefixes
                    && !branch.bounds.is_empty()
                    && self.alternatives.len() > alternatives
                {
                    // The saved sibling still owns its complete prefix and
                    // original base. Only this branch moves into the continuation;
                    // its removed bounds will be retained by the saturation child.
                    let bounds = std::mem::take(&mut branch.bounds);
                    let continuation = Self {
                        registry: self.registry.clone(),
                        alternatives: vec![branch],
                        #[cfg(test)]
                        remaining_steps: self.remaining_steps,
                    };
                    return Poll::Ready(Some(Normalization::Progress {
                        bounds,
                        continuation,
                    }));
                }
            }
            if !failed {
                debug_assert!(branch.assumptions.is_empty());
                return Poll::Ready(Some(Normalization::Complete(branch.bounds)));
            }
        }
        Poll::Ready(None)
    }

    /// Expands one required task, returning false only when this branch fails.
    /// May add conjunctive tasks or save OR alternatives through `choose`.
    /// Every installed assumption needs a matching `Leave` below its decomposition.
    fn step<T: TypeConfig<Var = V>>(
        &mut self,
        context: &mut TypeContext<T>,
        branch: &mut Branch,
        task: Task,
    ) -> bool {
        match task {
            Task::Inputs(inputs) => {
                let (fixed, other): (Vec<_>, Vec<_>) =
                    inputs.iter().copied().partition(|constraint| {
                        context
                            .all_vars(&constraint.subtype)
                            .iter()
                            .all(|variable| {
                                self.registry.role(
                                    self.registry
                                        .id(variable)
                                        .expect("constraint variable is registered"),
                                ) == VariableRole::Protected
                            })
                    });
                branch.pending.extend(
                    other
                        .into_iter()
                        .rev()
                        .chain(fixed.into_iter().rev())
                        .map(Task::Constraint),
                );
            }
            Task::Constraint(constraint) => {
                if let Some(requirements) = factor_structured_target(context, constraint) {
                    branch
                        .pending
                        .extend(requirements.into_iter().rev().map(Task::Constraint));
                } else {
                    let difference = context.diff(&constraint.subtype, &constraint.supertype);
                    branch.pending.push(Task::Empty(difference));
                }
            }
            Task::Empty(ty) => {
                let unfolded = context.unfold_references(&ty);
                if context.has_top_level_references(&unfolded) {
                    // Alias unfolding is not constructor descent. Requeue it
                    // without installing an assumption for an unguarded alias.
                    branch.pending.push(Task::Empty(unfolded));
                } else {
                    // Reverse push order makes basic, product, arrow, then record run.
                    // Most constructor components have no record portion. Avoid
                    // adding a continuation that can only exhaust immediately.
                    if unfolded.records != context.records.bottom() {
                        branch.pending.push(Task::Paths {
                            kind: Kind::Record,
                            cursor: context.records.paths(unfolded.records),
                        });
                    }
                    for (kind, cursor) in [
                        (Kind::Arrow, context.arrows.paths(unfolded.arrows)),
                        (Kind::Product, context.products.paths(unfolded.products)),
                        (Kind::Basic, context.basics.paths(unfolded.basics)),
                    ] {
                        branch.pending.push(Task::Paths { kind, cursor });
                    }
                }
            }
            Task::Paths { kind, mut cursor } => match kind {
                Kind::Basic => {
                    if let Some(path) = context.basics.next_path(&mut cursor) {
                        branch.pending.push(Task::Paths { kind, cursor });
                        return self.basic_clause(context, branch, path);
                    }
                }
                Kind::Product => {
                    if let Some(path) = context.products.next_path(&mut cursor) {
                        branch.pending.push(Task::Paths { kind, cursor });
                        return self.product_clause(context, branch, path);
                    }
                }
                Kind::Arrow => {
                    if let Some(path) = context.arrows.next_path(&mut cursor) {
                        branch.pending.push(Task::Paths { kind, cursor });
                        return self.arrow_clause(context, branch, path);
                    }
                }
                Kind::Record => {
                    if let Some(path) = context.records.next_path(&mut cursor) {
                        branch.pending.push(Task::Paths { kind, cursor });
                        return self.record_clause(context, branch, path);
                    }
                }
            },
            Task::Leave(assumption) => {
                let previous = branch.assumptions.pop();
                debug_assert_eq!(previous, Some(assumption));
            }
            Task::Product {
                first,
                second,
                negative,
                index,
            } => {
                // Further exclusions only shrink the components. Exact bottom
                // discharges every extension with no bounds; retaining stronger
                // proofs through the other component only multiplies alternatives.
                if first == context.bottom() || second == context.bottom() {
                    return true;
                }
                if let Some(&(excluded_first, excluded_second)) = negative.get(index) {
                    // Both assignments of this negative atom are mandatory:
                    // push onto this branch, not onto the OR-alternative stack.
                    let next_first = context.diff(&first, &excluded_first);
                    let next_second = context.diff(&second, &excluded_second);
                    branch.pending.push(Task::Product {
                        first,
                        second: next_second,
                        negative: negative.clone(),
                        index: index + 1,
                    });
                    branch.pending.push(Task::Product {
                        first: next_first,
                        second,
                        negative,
                        index: index + 1,
                    });
                } else {
                    // Unlike the mandatory partitions, component emptiness is OR.
                    self.choose(branch, Task::Empty(first), Task::Empty(second));
                }
            }
            Task::ArrowChoices {
                positive,
                negative,
                index,
            } => {
                let Some(&(domain, codomain)) = negative.get(index) else {
                    return false;
                };
                let codomain = context.not(&codomain);
                self.choose(
                    branch,
                    Task::ArrowPartition {
                        domain,
                        codomain,
                        positive: positive.clone(),
                        index: 0,
                        omitted: false,
                    },
                    Task::ArrowChoices {
                        positive,
                        negative,
                        index: index + 1,
                    },
                );
            }
            Task::ArrowPartition {
                domain,
                codomain,
                positive,
                index,
                omitted,
            } => {
                // Both accumulators only shrink. A bottom domain discharges all
                // extensions. Bottom codomain does so only after an omission:
                // the full subset still owes domain coverage. Stronger proofs
                // add no solutions and can explode across mandatory subsets.
                if domain == context.bottom() || (omitted && codomain == context.bottom()) {
                    return true;
                }
                if let Some(&(positive_domain, positive_codomain)) = positive.get(index) {
                    let next_domain = context.diff(&domain, &positive_domain);
                    let next_codomain = context.intersect(&codomain, &positive_codomain);
                    branch.pending.push(Task::ArrowPartition {
                        domain,
                        codomain: next_codomain,
                        positive: positive.clone(),
                        index: index + 1,
                        omitted: true,
                    });
                    branch.pending.push(Task::ArrowPartition {
                        domain: next_domain,
                        codomain,
                        positive,
                        index: index + 1,
                        omitted,
                    });
                } else if omitted {
                    self.choose(branch, Task::Empty(domain), Task::Empty(codomain));
                } else {
                    // The full subset must cover the negative arrow's domain;
                    // allowing the codomain disjunct here would accept too much.
                    branch.pending.push(Task::Empty(domain));
                }
            }
            Task::RecordPartition {
                components,
                fields,
                index,
                choice,
            } => {
                // Once any required accumulator is exactly bottom, every
                // extension is empty without imposing more variable bounds.
                if fields
                    .iter()
                    .any(|field| !field.allows_absence && field.value_type == context.bottom())
                {
                    return true;
                }
                if index == components.negative.len() {
                    branch.pending.push(Task::RecordFields { fields, index: 0 });
                } else if !components.extra_is_covered(index)
                    || (choice == 0 && components.has_unchanged_exclusion(context, &fields, index))
                {
                    // A violation can leave every accumulator unchanged: either
                    // at an extra field, or at a named field already disjoint
                    // from this exclusion. Other assignments only narrow them,
                    // so this mandatory case subsumes their emptiness proofs.
                    branch.pending.push(Task::RecordPartition {
                        components,
                        fields,
                        index: index + 1,
                        choice: 0,
                    });
                } else if choice < fields.len() {
                    let next = components.exclude(context, &fields, index, choice).into();
                    branch.pending.push(Task::RecordPartition {
                        components: components.clone(),
                        fields,
                        index,
                        choice: choice + 1,
                    });
                    branch.pending.push(Task::RecordPartition {
                        components,
                        fields: next,
                        index: index + 1,
                        choice: 0,
                    });
                }
            }
            Task::RecordFields { fields, index } => {
                let Some(next) = (index..fields.len()).find(|&i| !fields[i].allows_absence) else {
                    return false;
                };
                self.choose(
                    branch,
                    Task::Empty(fields[next].value_type),
                    Task::RecordFields {
                        fields,
                        index: next + 1,
                    },
                );
            }
        }
        true
    }

    /// Runs `first` now and saves `second` with a snapshot of this branch.
    /// Clone pending cursors, bounds, and assumptions together, before either
    /// arm changes them. Immutable constructor arrays and the registry stay shared.
    fn choose(&mut self, branch: &mut Branch, first: Task, second: Task) {
        let mut alternative = branch.clone();
        alternative.pending.push(second);
        self.alternatives.push(alternative);
        branch.pending.push(first);
    }

    /// Isolates a variable bound or checks a variable-free basic conjunction.
    /// Top-level references must already be unfolded. If every literal variable
    /// is protected, drop those literals before calling the consumer predicate.
    fn basic_clause<T: TypeConfig<Var = V>>(
        &self,
        context: &mut TypeContext<T>,
        branch: &mut Branch,
        path: BddPath<BasicAtom<T::Basic, V, T::DefId>>,
    ) -> bool {
        let clause = split(path, &self.registry, |atom| match atom {
            BasicAtom::Var(variable) => Err(variable),
            BasicAtom::Basic(basic) => Ok(basic),
            BasicAtom::Ref(_, _) => unreachable!("top-level references have been unfolded"),
        });
        let root = conjunction(
            &mut context.basics,
            clause.positive.iter().cloned().map(BasicAtom::Basic),
            clause.negative.iter().cloned().map(BasicAtom::Basic),
        );
        if let Some(bound) = self.isolate(context, Kind::Basic, root, &clause.variables) {
            branch.bounds.push(bound);
            return true;
        }
        // No substitutable top-level variable remains. The Delta rule drops
        // protected literals here; it does not replace their nested occurrences.
        let positive: Vec<_> = clause.positive.iter().collect();
        let negative: Vec<_> = clause.negative.iter().collect();
        T::Basic::conjunction_is_empty(&positive, &negative)
    }

    /// Isolates a bound or schedules constructor-guarded product decomposition.
    /// Reconstruct only the constructor clause for exact assumption matching;
    /// no top-level references may remain. Protected literals are dropped once
    /// isolation reports that no substitutable top-level variable exists.
    fn product_clause<T: TypeConfig<Var = V>>(
        &self,
        context: &mut TypeContext<T>,
        branch: &mut Branch,
        path: BddPath<ProductAtom<V, T::DefId>>,
    ) -> bool {
        let clause = split(path, &self.registry, |atom| match atom {
            ProductAtom::Var(variable) => Err(variable),
            ProductAtom::Product(first, second) => Ok((first, second)),
            ProductAtom::Ref(_, _) => unreachable!("top-level references have been unfolded"),
        });
        let root = conjunction(
            &mut context.products,
            clause
                .positive
                .iter()
                .map(|&(a, b)| ProductAtom::Product(a, b)),
            clause
                .negative
                .iter()
                .map(|&(a, b)| ProductAtom::Product(a, b)),
        );
        if let Some(bound) = self.isolate(context, Kind::Product, root, &clause.variables) {
            branch.bounds.push(bound);
            return true;
        }
        if assume(branch, Kind::Product, root) {
            let first = intersect_all(context, clause.positive.iter().map(|&(first, _)| first));
            let second = intersect_all(context, clause.positive.iter().map(|&(_, second)| second));
            branch.pending.push(Task::Product {
                first,
                second,
                negative: clause.negative.into(),
                index: 0,
            });
        }
        true
    }

    /// Isolates a bound or schedules a choice among negative arrow witnesses.
    /// Top-level references must already be unfolded. Scope the original
    /// constructor clause across every witness and subset choice via `assume`.
    fn arrow_clause<T: TypeConfig<Var = V>>(
        &self,
        context: &mut TypeContext<T>,
        branch: &mut Branch,
        path: BddPath<ArrowAtom<V, T::DefId>>,
    ) -> bool {
        let clause = split(path, &self.registry, |atom| match atom {
            ArrowAtom::Var(variable) => Err(variable),
            ArrowAtom::Arrow(domain, codomain) => Ok((domain, codomain)),
            ArrowAtom::Ref(_, _) => unreachable!("top-level references have been unfolded"),
        });
        let root = conjunction(
            &mut context.arrows,
            clause.positive.iter().map(|&(a, b)| ArrowAtom::Arrow(a, b)),
            clause.negative.iter().map(|&(a, b)| ArrowAtom::Arrow(a, b)),
        );
        if let Some(bound) = self.isolate(context, Kind::Arrow, root, &clause.variables) {
            branch.bounds.push(bound);
            return true;
        }
        if assume(branch, Kind::Arrow, root) {
            branch.pending.push(Task::ArrowChoices {
                positive: clause.positive.into(),
                negative: clause.negative.into(),
                index: 0,
            });
        }
        true
    }

    /// Isolates a full-type variable bound before decomposing record constructors.
    /// Only after isolation fails may protected outer literals be dropped;
    /// nested occurrences keep their identities. Scope the constructor-only
    /// assumption across every partition and field alternative; only field-value
    /// descent can revisit it, not alias/default/partition processing.
    fn record_clause<T: TypeConfig<Var = V>>(
        &self,
        context: &mut TypeContext<T>,
        branch: &mut Branch,
        path: BddPath<RecordAtom<V, T::DefId>>,
    ) -> bool {
        let clause = split(path, &self.registry, |atom| match atom {
            RecordAtom::Var(variable) => Err(variable),
            RecordAtom::Record(record) => Ok(record),
            RecordAtom::Ref(_, _) => unreachable!("top-level references have been unfolded"),
        });
        let root = conjunction(
            &mut context.records,
            clause.positive.iter().cloned().map(RecordAtom::Record),
            clause.negative.iter().cloned().map(RecordAtom::Record),
        );
        if let Some(bound) = self.isolate(context, Kind::Record, root, &clause.variables) {
            branch.bounds.push(bound);
            return true;
        }
        if assume(branch, Kind::Record, root) {
            let components = RecordComponents::new(context, &clause.positive, clause.negative);
            let fields = components.fields.clone().into();
            branch.pending.push(Task::RecordPartition {
                components: Rc::new(components),
                fields,
                index: 0,
                choice: 0,
            });
        }
        true
    }

    /// Removes the smallest top-level variable from an emptiness clause as a bound.
    ///
    /// `root` is the constructor conjunction in `kind`; `variables` retains all
    /// signed top-level variables. For the selected `alpha`, write the rest as R:
    /// `alpha & R` empty gives `alpha <= ~R`, while `~alpha & R` empty gives
    /// `R <= alpha`. Embed R in full types before complementing it.
    ///
    /// Registry order, not BDD atom order, selects the variable. A protected
    /// minimum means all top-level variables are protected. Return `None` in
    /// that case or when there are none; the caller must decompose constructors.
    fn isolate<T: TypeConfig<Var = V>>(
        &self,
        context: &mut TypeContext<T>,
        kind: Kind,
        root: Bdd,
        variables: &[(VariableId, bool)],
    ) -> Option<Bound> {
        let &(selected, positive) = variables.iter().min_by_key(|&&(id, _)| id)?;
        if self.registry.role(selected) == VariableRole::Protected {
            return None;
        }
        let mut rest = kind.embed(context, root);
        for &(variable, positive) in variables {
            if variable == selected {
                continue;
            }
            let ty = context.var(self.registry.variable(variable).clone());
            rest = if positive {
                context.intersect(&rest, &ty)
            } else {
                context.diff(&rest, &ty)
            };
        }
        Some(if positive {
            Bound::Upper {
                variable: selected,
                ty: context.not(&rest),
            }
        } else {
            Bound::Lower {
                variable: selected,
                ty: rest,
            }
        })
    }
}

/// Splits a target conjunction with one relevant structured kind, preserving that
/// kind restriction on every conjunct. Ignore target fields whose source field
/// is exactly bottom: they cannot affect the inequality under any substitution.
/// Positive constructors run before exclusions and variables,
/// avoiding self-dependent bounds from isolating a shared variable too early.
/// Variable-only conjunctions also split: otherwise isolating one variable can
/// fold the other conjuncts into circular bounds and multiply saturation proofs.
/// The caller retains the registry built from the original unsplit constraints;
/// this changes scheduling, not variable IDs, roles, or the shared substitution.
fn factor_structured_target<T: TypeConfig>(
    context: &mut TypeContext<T>,
    constraint: Constraint,
) -> Option<Vec<Constraint>> {
    let mut target = constraint.supertype;
    let bottom = context.bottom();
    // Missing source kinds remain absent under every substitution. Their target
    // fields cannot affect this inequality, but can hide a conjunction in the
    // one relevant kind (for example, alpha & ~(alpha -> beta)).
    if constraint.subtype.basics == bottom.basics {
        target.basics = bottom.basics;
    }
    if constraint.subtype.products == bottom.products {
        target.products = bottom.products;
    }
    if constraint.subtype.arrows == bottom.arrows {
        target.arrows = bottom.arrows;
    }
    if constraint.subtype.records == bottom.records {
        target.records = bottom.records;
    }
    if target.basics != bottom.basics {
        return None;
    }
    let (kind, roots) = if target.arrows == bottom.arrows && target.records == bottom.records {
        (
            Kind::Product,
            ordered_conjuncts(&mut context.products, target.products, |atom| {
                matches!(atom, ProductAtom::Product(..))
            })?,
        )
    } else if target.products == bottom.products && target.records == bottom.records {
        (
            Kind::Arrow,
            ordered_conjuncts(&mut context.arrows, target.arrows, |atom| {
                matches!(atom, ArrowAtom::Arrow(..))
            })?,
        )
    } else if target.products == bottom.products && target.arrows == bottom.arrows {
        (
            Kind::Record,
            ordered_conjuncts(&mut context.records, target.records, |atom| {
                matches!(atom, RecordAtom::Record(..))
            })?,
        )
    } else {
        return None;
    };
    Some(
        roots
            .into_iter()
            .map(|root| Constraint {
                subtype: constraint.subtype,
                supertype: kind.embed(context, root),
            })
            .collect(),
    )
}

/// Recognizes one conjunction using at most two paths. Multiple paths and lone
/// literals stay unsplit; constructors are not required. Returned roots are
/// single signed literals, so they cannot split again.
/// Preserve encounter order within constructor polarity and the remaining literals.
fn ordered_conjuncts<A: Clone + Eq>(
    context: &mut BddContext<A>,
    root: Bdd,
    is_constructor: impl Fn(&A) -> bool,
) -> Option<Vec<Bdd>> {
    let mut paths = context.paths(root);
    let path = context.next_path(&mut paths)?;
    if path.positive.len() + path.negative.len() < 2 || context.next_path(&mut paths).is_some() {
        return None;
    }
    let mut positive = Vec::new();
    let mut negative = Vec::new();
    let mut other = Vec::new();
    for atom in path.positive {
        let constructor = is_constructor(&atom);
        let root = context.atom(atom);
        if constructor {
            positive.push(root);
        } else {
            other.push(root);
        }
    }
    for atom in path.negative {
        let constructor = is_constructor(&atom);
        let root = context.atom(atom);
        let root = context.not(root);
        if constructor {
            negative.push(root);
        } else {
            other.push(root);
        }
    }
    positive.extend(negative);
    positive.extend(other);
    Some(positive)
}

/// A single unfolded BDD path split into signed constructors and registry IDs.
struct Clause<C> {
    positive: Vec<C>,
    negative: Vec<C>,
    /// Top-level variable occurrences; `true` means positive. Keep both signs
    /// intact until isolation chooses the minimum registry ID.
    variables: Vec<(VariableId, bool)>,
}

/// Classifies one path without sorting or unfolding it. Every variable must
/// already be registered; its ID, not encounter order here, controls isolation.
fn split<A, C, V: Clone + Eq>(
    path: BddPath<A>,
    registry: &VariableRegistry<V>,
    mut classify: impl FnMut(A) -> Result<C, V>,
) -> Clause<C> {
    let mut clause = Clause {
        positive: Vec::new(),
        negative: Vec::new(),
        variables: Vec::new(),
    };
    for (positive, atoms) in [(true, path.positive), (false, path.negative)] {
        for atom in atoms {
            match classify(atom) {
                Ok(constructor) if positive => clause.positive.push(constructor),
                Ok(constructor) => clause.negative.push(constructor),
                Err(variable) => clause.variables.push((
                    registry
                        .id(&variable)
                        .expect("constraint variable is not registered"),
                    positive,
                )),
            }
        }
    }
    clause
}

/// Rebuilds only a path's constructor literals in their kind's BDD context.
/// No literals gives kind-local top. Subtract negative literals within this
/// kind; variable literals are added later by `isolate`.
fn conjunction<A: Eq>(
    context: &mut BddContext<A>,
    positive: impl IntoIterator<Item = A>,
    negative: impl IntoIterator<Item = A>,
) -> Bdd {
    let mut root = context.top();
    for atom in positive {
        let atom = context.atom(atom);
        root = context.intersect(root, atom);
    }
    for atom in negative {
        let atom = context.atom(atom);
        root = context.diff(root, atom);
    }
    root
}

/// Installs an exact constructor-clause assumption and its deferred scope exit.
///
/// Return false for an active repeat, contributing no new bounds. Otherwise
/// push `Leave` before the caller schedules decomposition, so only constructor
/// descendants can reuse the assumption and siblings see it removed. Merely
/// unfolding aliases is not a guard. Alternative branches must clone this scope.
fn assume(branch: &mut Branch, kind: Kind, root: Bdd) -> bool {
    let assumption = Assumption { kind, root };
    if branch.assumptions.contains(&assumption) {
        return false;
    }
    branch.assumptions.push(assumption);
    branch.pending.push(Task::Leave(assumption));
    true
}

/// Conjoins full component types, using global top for an empty positive set.
fn intersect_all<T: TypeConfig>(
    context: &mut TypeContext<T>,
    types: impl IntoIterator<Item = Dnfs>,
) -> Dnfs {
    types
        .into_iter()
        .fold(context.top(), |result, ty| context.intersect(&result, &ty))
}

#[cfg(test)]
mod tests;
