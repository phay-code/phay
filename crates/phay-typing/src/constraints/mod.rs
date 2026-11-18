//! Internal constraint solving shared by ancestor matching and public tallying.
//!
//! Each query asks for one substitution satisfying every input inequality.
//! The stages have distinct responsibilities:
//! - [`normalize`] turns inequalities into alternative conjunctions of variable
//!   bounds. A returned conjunction can still contain conflicting requirements.
//! - [`merge`] combines bounds into intervals; [`saturate`] checks their
//!   consistency and retains the consequences of each selected alternative.
//! - [`equations`] converts one saturated alternative into parameterized
//!   equations; [`solve`] resolves their dependencies into a substitution.
//!
//! [`is_solvable`] and the ancestor-matching helpers stop after saturation.
//! Only [`crate::tally`] connects the final stages to construct witnesses,
//! including anonymous recursive definitions. Keep that dependency one-way:
//! this core must not call the public subtype checker, use its emptiness
//! assumptions, or force BDD normalization.
//!
//! Types are full, context-local [`Dnfs`] values, not separate substitutions
//! for each value kind. Variable IDs and protection belong to one immutable
//! query registry. Constructor assumptions and processed consistency pairs
//! belong to individual search branches, never to a global proof cache.
//! Stored-handle equality is not semantic equivalence.
//!
//! These stages implement [Polymorphic Functions, Part 2], Section 3.2.1 and
//! Appendix C.1. Streaming alternatives lets existence checks stop at the first
//! saturated branch without constructing every alternative or its witness.
//!
//! [Polymorphic Functions, Part 2]: https://www.irif.fr/~gc/papers/polydeuces-part2.pdf

// Production uses shared registries and budgeted matching. Keep the unbounded
// helpers and snapshot constructors available for internal callers and tests.
#![cfg_attr(not(test), allow(dead_code))]

pub(crate) mod equations;
pub(crate) mod merge;
pub(crate) mod normalize;
pub(crate) mod saturate;
mod solve;

use crate::poly::Substitution;
use crate::types::{Dnfs, TypeConfig, TypeContext};
use std::rc::Rc;
use std::task::Poll;

/// Checks `current <= ancestor[sigma]` for some substitution of ancestor variables.
///
/// All current variables remain protected. Ancestor variables are renamed apart
/// first, so a shared consumer name does not accidentally tie the witness to a
/// current variable. Collection includes non-free variables and reference
/// arguments; renaming uses the configured variable source. Identical handles
/// return immediately without freshening or validating definitions.
///
/// Containment allows extra intersections, not just literal instances. It does
/// not establish emptiness: the outer caller must separately justify a guarded,
/// scoped ancestor assumption. No outer memo, subtype/emptiness call, or witness
/// construction enters this independent solve. Both types must satisfy
/// [`saturate::Saturator`]'s context and definition requirements.
///
/// # Panics
///
/// Panics if a reached reference is undefined or has the wrong argument count.
pub(crate) fn is_subtype_of_instance<T: TypeConfig>(
    context: &mut TypeContext<T>,
    current: &Dnfs,
    ancestor: &Dnfs,
) -> bool {
    is_subtype_of_conjunction_instance(context, current, ancestor, std::slice::from_ref(ancestor))
}

/// Checks instance containment using an ancestor's known conjuncts in search order.
///
/// `requirements` must intersect to `ancestor` and use only its syntactic
/// variables. Preserve kind restrictions and full-type complements: factoring
/// must not change the conjunction's meaning. This contract is not validated.
///
/// All requirements share one renaming, registry, and witness. Solving them
/// independently would allow incompatible substitutions for the same ancestor
/// variable. Requirement order affects exploration, not variable isolation:
/// the registry comes from the original combined inequality. Fresh variables
/// erased by rebuilding follow other substitutable variables in original
/// ancestor encounter order, before the protected group.
///
/// The identity fast path and the context, freshness, and independence contracts
/// of [`is_subtype_of_instance`] also apply.
///
/// # Panics
///
/// Panics if a reached reference is undefined or has the wrong argument count.
pub(crate) fn is_subtype_of_conjunction_instance<T: TypeConfig>(
    context: &mut TypeContext<T>,
    current: &Dnfs,
    ancestor: &Dnfs,
    requirements: &[Dnfs],
) -> bool {
    if current == ancestor {
        return true;
    }
    let (constraints, registry) = instance_constraints(context, current, ancestor, requirements);
    saturate::Saturator::with_registry(&constraints, Rc::new(registry))
        .next(context)
        .is_some()
}

/// Attempts independent instance matching with a merge/normalization-step allowance.
///
/// `Pending` is unknown, not false, and must not be cached as a negative result.
/// This helper drops its local cursor on suspension; a later call restarts with
/// a new allowance. Callers needing resumable state must retain a `Saturator`
/// instead. Identical handles succeed even with zero fuel; other zero-fuel
/// calls return pending before allocating fresh variables.
///
/// Freshening and individual Boolean operations are not preempted. No outer
/// assumptions or query state enter the solver. Requirement, registry, context,
/// and panic contracts are those of [`is_subtype_of_conjunction_instance`].
pub(crate) fn poll_subtype_of_conjunction_instance<T: TypeConfig>(
    context: &mut TypeContext<T>,
    current: &Dnfs,
    ancestor: &Dnfs,
    requirements: &[Dnfs],
    mut fuel: usize,
) -> Poll<bool> {
    if current == ancestor {
        return Poll::Ready(true);
    }
    if fuel == 0 {
        return Poll::Pending;
    }
    let (constraints, registry) = instance_constraints(context, current, ancestor, requirements);
    saturate::Saturator::with_registry(&constraints, Rc::new(registry))
        .poll_next(context, &mut fuel)
        .map(|result| result.is_some())
}

/// Checks containment with every variable in both operands protected.
///
/// This is an independent fixed-substitution check, not a search for another
/// instance. No public subtype call, outer assumption, or witness extraction
/// enters normalization/saturation. `Pending` is unknown, never noncontainment.
/// Context, definitions, freshness, and allowance limitations are those of
/// [`poll_subtype_of_conjunction_instance`]. Equal handles succeed immediately.
pub(crate) fn poll_subtype<T: TypeConfig>(
    context: &mut TypeContext<T>,
    current: &Dnfs,
    expected: &Dnfs,
    mut fuel: usize,
) -> Poll<bool> {
    if current == expected {
        return Poll::Ready(true);
    }
    if fuel == 0 {
        return Poll::Pending;
    }
    let mut protected = context.all_vars(current);
    for variable in context.all_vars(expected) {
        if !protected.contains(&variable) {
            protected.push(variable);
        }
    }
    let constraints = [Constraint {
        subtype: *current,
        supertype: *expected,
    }];
    let registry = VariableRegistry::from_constraints(context, &constraints, &protected);
    saturate::Saturator::with_registry(&constraints, Rc::new(registry))
        .poll_next(context, &mut fuel)
        .map(|result| result.is_some())
}

/// Builds the matching query without unfolding definitions or normalizing BDDs.
///
/// Freshen every ancestor variable once and protect every current variable.
/// Build the registry from `current <= fresh_ancestor` before rewriting the
/// ordered requirements, so their ordering cannot change isolation order.
/// Reinsert erased fresh variables before protected IDs: separate requirements
/// can retain variables that disappeared from the combined representation.
fn instance_constraints<T: TypeConfig>(
    context: &mut TypeContext<T>,
    current: &Dnfs,
    ancestor: &Dnfs,
    requirements: &[Dnfs],
) -> (ConstraintSet, VariableRegistry<T::Var>) {
    let protected = context.all_vars(current);
    let mut renaming = Substitution::new();
    let ancestor_variables = context.all_vars(ancestor);
    let mut fresh_variables = Vec::new();
    for variable in &ancestor_variables {
        let fresh = context.fresh_var();
        fresh_variables.push(fresh.clone());
        let ty = context.var(fresh);
        renaming.bind(variable.clone(), ty);
    }
    let fresh_ancestor = if ancestor_variables.is_empty() {
        *ancestor
    } else {
        context.substitute(&renaming, ancestor)
    };
    let combined = Constraint {
        subtype: *current,
        supertype: fresh_ancestor,
    };
    let registry = VariableRegistry::from_constraints(context, &[combined], &protected)
        .with_substitutable_variables(fresh_variables);
    let constraints = requirements
        .iter()
        .map(|requirement| Constraint {
            subtype: *current,
            supertype: if ancestor_variables.is_empty() {
                *requirement
            } else {
                context.substitute(&renaming, requirement)
            },
        })
        .collect();
    (constraints, registry)
}

/// Tests existence of one substitution satisfying the entire input conjunction.
///
/// Variables in `protected` remain unchanged regardless of `TypeVar::is_free`.
/// An empty input succeeds. Stop at the first saturated alternative; do not
/// construct equations or a witness merely to answer this Boolean question.
///
/// Inputs must satisfy [`saturate::Saturator`]'s context and recursive-definition
/// requirements. This path does not call the subtype checker or consult its memo.
///
/// # Panics
///
/// Panics if a reached reference is undefined or has the wrong argument count.
pub(crate) fn is_solvable<T: TypeConfig>(
    context: &mut TypeContext<T>,
    constraints: &[Constraint],
    protected: &[T::Var],
) -> bool {
    let registry = VariableRegistry::from_constraints(context, constraints, protected);
    saturate::Saturator::with_registry(constraints, Rc::new(registry))
        .next(context)
        .is_some()
}

/// A requirement that one type be a subtype of another after replacing variables.
///
/// Set [`subtype`](Self::subtype) to the type whose values must be included in
/// [`supertype`](Self::supertype), written `subtype <= supertype`. Pass constraints
/// to [`TypeContext::tally`] to find variable replacements that make these
/// relationships hold. The same replacements apply to both sides of every
/// constraint, and one substitution must satisfy all constraints together.
///
/// Constructing a constraint only stores the requirement; it does not check it.
/// To check whether a relationship already holds for every assignment of its
/// variables, use [`TypeContext::is_subtype`] instead.
///
/// Both types must belong to the context used for tallying. See
/// [`Tally`](crate::tally::Tally) for the input requirements. Equality of
/// `Constraint` values compares their stored type handles, not whether the
/// requirements have the same meaning.
///
/// # Example
///
/// Require a variable's replacement to stay within a caller-supplied basic type:
///
/// ```
/// use phay_typing::tally::Constraint;
/// use phay_typing::types::{TypeConfig, TypeContext};
///
/// fn constrain<T: TypeConfig>(
///     ctx: &mut TypeContext<T>,
///     variable: T::Var,
///     allowed: T::Basic,
/// ) {
///     let alpha = ctx.var(variable);
///     let allowed = ctx.basic(allowed);
///     let constraint = Constraint {
///         subtype: alpha,
///         supertype: allowed,
///     }; // alpha <= allowed
///     let mut solutions = ctx.tally(&[constraint], &[]);
///     let solution = solutions.next(ctx).expect("an upper bound permits the empty type");
///     let replacement = ctx.substitute(solution.substitution(), &alpha);
///     // Result: the replacement contains only values belonging to allowed.
///     assert!(ctx.is_subtype(&replacement, &allowed));
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Constraint {
    /// The type whose values must all belong to [`supertype`](Self::supertype)
    /// after variable replacement.
    pub subtype: Dnfs,
    /// The type that must contain every value of [`subtype`](Self::subtype)
    /// after variable replacement.
    pub supertype: Dnfs,
}

/// A conjunction of input inequalities sharing one substitution.
///
/// Empty means no requirements. Storage order can affect search but not the
/// solution set; repeated inequalities are permitted. Do not use this vector
/// to represent alternative solutions.
pub(crate) type ConstraintSet = Vec<Constraint>;

/// A query-local variable identity and position in the isolation order.
///
/// Substitutable IDs precede protected IDs. This ordering is independent of
/// BDD atom order and of consumer-variable ordering. IDs must not be mixed
/// between registries; equal integer indexes need not identify the same variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct VariableId(usize);

/// Query-specific permission to replace a variable, independent of
/// [`TypeVar::is_free`](crate::types::TypeVar::is_free).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum VariableRole {
    /// May be isolated into bounds and replaced by a solving substitution.
    Substitutable,
    /// Must remain unchanged; corresponds to the paper's protected set `Delta`.
    Protected,
}

/// Maps consumer variables to stable query IDs without requiring `Hash` or `Ord`.
///
/// Construction groups substitutable variables before protected ones, preserving
/// encounter order within each group. Complete all extensions before recording
/// bounds: inserting a variable later would change the meaning of existing IDs.
/// Cursors share the finished registry immutably rather than maintaining copies
/// whose isolation orders could diverge.
#[derive(Clone, Debug)]
pub(crate) struct VariableRegistry<V> {
    /// Unique consumer variables in query isolation order.
    variables: Vec<V>,
    /// Entries before this index are substitutable; the rest are protected.
    protected_start: usize,
}

impl<V: Clone + Eq> VariableRegistry<V> {
    /// Restores fresh variables erased from the combined matching inequality.
    ///
    /// Separate requirements may still contain them. Insert missing variables
    /// in supplied order after existing substitutable variables and before the
    /// protected group. This can shift IDs, so it must run before bounds or
    /// cursors refer to the registry. Existing variables keep their roles.
    fn with_substitutable_variables(mut self, variables: impl IntoIterator<Item = V>) -> Self {
        for variable in variables {
            if self.id(&variable).is_none() {
                self.variables.insert(self.protected_start, variable);
                self.protected_start += 1;
            }
        }
        self
    }

    /// Collects syntactic input variables and fixes their query roles and order.
    ///
    /// Visit each subtype before its supertype using [`TypeContext::all_vars`],
    /// including non-free variables. Keep first encounters within each role,
    /// then place the protected group last. Ignore protected names absent from
    /// the inputs; protection does not introduce new query variables.
    ///
    /// Reference arguments expose all variable dependencies because definitions
    /// cannot capture undeclared variables. No unfolding, BDD allocation, or
    /// variable-source calls are needed. Input handles must belong to `context`.
    pub(crate) fn from_constraints<T: TypeConfig<Var = V>>(
        context: &TypeContext<T>,
        constraints: &[Constraint],
        protected: &[V],
    ) -> Self {
        let mut substitutable = Vec::new();
        let mut fixed = Vec::new();
        for constraint in constraints {
            for ty in [&constraint.subtype, &constraint.supertype] {
                for variable in context.all_vars(ty) {
                    let group = if protected.contains(&variable) {
                        &mut fixed
                    } else {
                        &mut substitutable
                    };
                    if !group.contains(&variable) {
                        group.push(variable);
                    }
                }
            }
        }
        let protected_start = substitutable.len();
        substitutable.extend(fixed);
        Self {
            variables: substitutable,
            protected_start,
        }
    }

    /// Returns an existing ID, or `None`, without changing registry order.
    pub(crate) fn id(&self, variable: &V) -> Option<VariableId> {
        self.variables
            .iter()
            .position(|known| known == variable)
            .map(VariableId)
    }

    /// Resolves an ID from this registry to its consumer variable.
    ///
    /// # Panics
    ///
    /// Panics if the index is out of range. A foreign in-range ID is not detected.
    pub(crate) fn variable(&self, id: VariableId) -> &V {
        &self.variables[id.0]
    }

    /// Returns the permission assigned to an ID from this registry.
    ///
    /// # Panics
    ///
    /// Panics if the index is out of range. A foreign in-range ID is not detected.
    pub(crate) fn role(&self, id: VariableId) -> VariableRole {
        let _ = self.variable(id);
        if id.0 < self.protected_start {
            VariableRole::Substitutable
        } else {
            VariableRole::Protected
        }
    }
}

/// A lower or upper bound on one substitutable variable in the query registry.
///
/// The normalizer guarantees that every top-level variable in `ty` has a larger
/// ID than the isolated variable. Smaller IDs, including self-occurrences, may
/// appear under constructors. This well-ordering permits guarded recursion
/// during equation solving; it is not enforced by constructing a `Bound`.
/// Types remain full, context-local values. A bound alone does not establish
/// consistency with other bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Bound {
    /// `ty <= variable`: every value of `ty` must be admitted.
    Lower { variable: VariableId, ty: Dnfs },
    /// `variable <= ty`: no value outside `ty` may be admitted.
    Upper { variable: VariableId, ty: Dnfs },
}

/// One alternative's conjunction of bounds; consistency is not yet checked.
pub(crate) type NormalizedConstraintSet = Vec<Bound>;

/// One merged interval `lower <= variable <= upper` over a full type variable.
///
/// The isolated variable must be substitutable. Merging preserves the
/// normalizer's well-ordering by unioning lowers and intersecting uppers;
/// it does not prove `lower <= upper`. Saturation must process that obligation
/// under the same substitution as all other rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct BoundsRow {
    /// An ID from the query's fixed registry, never a protected variable.
    pub(crate) variable: VariableId,
    /// Union of lower requirements, defaulting to bottom.
    pub(crate) lower: Dnfs,
    /// Intersection of upper requirements, defaulting to top.
    pub(crate) upper: Dnfs,
}

impl BoundsRow {
    /// Initializes an unconstrained interval using this context's bottom and top.
    ///
    /// `variable` must identify a substitutable variable in the query's registry;
    /// the caller checks that role. No BDD nodes or registry entries are allocated.
    pub(crate) fn new<T: TypeConfig>(variable: VariableId, context: &TypeContext<T>) -> Self {
        Self {
            variable,
            lower: context.bottom(),
            upper: context.top(),
        }
    }
}

#[cfg(test)]
mod tests;
