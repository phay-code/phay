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
mod tests {
    use super::*;
    use crate::testing::{Basic, Ctx, Var, arb_expr};
    use proptest::prelude::*;

    fn node_counts(context: &Ctx) -> (usize, usize, usize, usize) {
        (
            context.basics.node_count(),
            context.products.node_count(),
            context.arrows.node_count(),
            context.records.node_count(),
        )
    }

    #[test]
    fn fixed_subtype_checks_protect_both_variable_classes_and_reference_arguments() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        for variable in [Var::Free(0), Var::Bound(0)] {
            let alpha = ctx.var(variable.clone());
            let smaller = ctx.intersect(&alpha, &int);
            assert_eq!(
                poll_subtype(&mut ctx, &smaller, &alpha, 256),
                Poll::Ready(true)
            );
            assert_eq!(
                poll_subtype(&mut ctx, &alpha, &int, 256),
                Poll::Ready(false)
            );
            assert_eq!(
                poll_subtype(&mut ctx, &int, &alpha, 256),
                Poll::Ready(false)
            );
            let def = ctx.new_def_id();
            ctx.define(def.clone(), vec![variable], alpha);
            let reference = ctx.reference(def, vec![alpha]);
            assert_eq!(
                poll_subtype(&mut ctx, &reference, &int, 256),
                Poll::Ready(false)
            );
            assert_eq!(
                poll_subtype(&mut ctx, &int, &reference, 256),
                Poll::Ready(false)
            );
            assert_eq!(
                poll_subtype(&mut ctx, &reference, &alpha, 256),
                Poll::Ready(true)
            );
        }
    }

    #[test]
    fn fixed_subtype_zero_fuel_is_unknown_except_for_identical_handles() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let alpha = ctx.var(Var::Bound(0));
        let before = node_counts(&ctx);
        assert_eq!(poll_subtype(&mut ctx, &alpha, &alpha, 0), Poll::Ready(true));
        assert_eq!(poll_subtype(&mut ctx, &alpha, &int, 0), Poll::Pending);
        assert_eq!(node_counts(&ctx), before);
    }

    #[test]
    fn registry_collects_and_protects_variables_in_record_values_and_arguments() {
        use crate::types::{FieldType, RecordOpenness};
        let mut ctx = Ctx::new_test();
        let free = ctx.var(Var::Free(0));
        let bound = ctx.var(Var::Bound(1));
        let def = ctx.new_def_id();
        let reference = ctx.reference(def, vec![bound]);
        let body = ctx.record(
            [
                ("x", FieldType::required(free)),
                ("y", FieldType::optional(reference)),
            ],
            RecordOpenness::Open,
        );
        let before = node_counts(&ctx);
        let registry = VariableRegistry::from_constraints(
            &ctx,
            &[Constraint {
                subtype: body,
                supertype: ctx.bottom(),
            }],
            &[Var::Bound(1)],
        );
        assert_eq!(
            registry.role(registry.id(&Var::Free(0)).unwrap()),
            VariableRole::Substitutable
        );
        assert_eq!(
            registry.role(registry.id(&Var::Bound(1)).unwrap()),
            VariableRole::Protected
        );
        assert_eq!(node_counts(&ctx), before);
    }

    #[test]
    fn factored_instance_requirements_share_one_substitution() {
        let mut context = Ctx::new_test();
        let int = context.basic(Basic::Int);
        let bool_ = context.basic(Basic::Bool);
        let alpha = context.var(Var::Bound(0));
        let product_current = context.product(&int, &int);
        let positive = context.product(&alpha, &context.top());
        let excluded = context.product(&alpha, &int);
        let negative = context.not(&excluded);
        let arrow_current = context.arrow(&int, &bool_);
        let domain = context.arrow(&alpha, &context.top());
        let codomain = context.arrow(&int, &alpha);
        for (current, requirements) in [
            (product_current, [positive, negative]),
            (arrow_current, [domain, codomain]),
        ] {
            let ancestor = context.intersect(&requirements[0], &requirements[1]);
            // Separate witnesses exist, but they conflict. Each occurrence of
            // alpha must use the same fresh variable and the same solution.
            for requirement in requirements {
                assert!(is_subtype_of_instance(&mut context, &current, &requirement));
            }
            assert!(!is_subtype_of_instance(&mut context, &current, &ancestor));
            assert!(!is_subtype_of_conjunction_instance(
                &mut context,
                &current,
                &ancestor,
                &requirements
            ));
        }
    }

    #[test]
    fn factoring_keeps_registry_order_from_the_original_inequality() {
        let mut context = Ctx::new_test();
        let int = context.basic(Basic::Int);
        let alpha = context.var(Var::Free(0));
        let beta = context.var(Var::Bound(0));
        let fixed = context.var(Var::Bound(1));
        let first = context.product(&alpha, &int);
        let second = context.product(&beta, &int);
        let ancestor = context.intersect(&first, &second);
        assert_eq!(
            context.all_vars(&ancestor),
            vec![Var::Free(0), Var::Bound(0)]
        );
        let current = context.product(&fixed, &int);
        // Visit beta's requirement first, contrary to original ancestor order.
        let (constraints, registry) =
            instance_constraints(&mut context, &current, &ancestor, &[second, first]);
        let fresh_beta = context.all_vars(&constraints[0].supertype).pop().unwrap();
        let fresh_alpha = context.all_vars(&constraints[1].supertype).pop().unwrap();
        assert_eq!(registry.id(&fresh_alpha), Some(VariableId(0)));
        assert_eq!(registry.id(&fresh_beta), Some(VariableId(1)));
        assert_eq!(registry.id(&Var::Bound(1)), Some(VariableId(2)));
        assert_eq!(registry.role(VariableId(2)), VariableRole::Protected);
        assert_eq!(registry.variables.len(), 3);
    }

    #[test]
    fn factored_requirements_keep_variables_erased_from_the_combined_renaming() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let beta = context.var(Var::Bound(0));
        let int = context.basic(Basic::Int);
        let either = context.union(&alpha, &int);
        let absorbed = context.intersect(&either, &int);
        let first = context.product(&beta, &int);
        let second = context.product(&absorbed, &int);
        let excluded = context.product(&int, &int);
        let negative = context.not(&excluded);
        let positive = context.intersect(&first, &second);
        let ancestor = context.intersect(&positive, &negative);
        let current = context.product(&int, &int);
        let (constraints, registry) = instance_constraints(
            &mut context,
            &current,
            &ancestor,
            &[first, second, negative],
        );
        let recombined = constraints.iter().fold(context.top(), |ty, constraint| {
            context.intersect(&ty, &constraint.supertype)
        });
        assert_eq!(recombined, context.bottom());
        let fresh_beta = context.all_vars(&constraints[0].supertype).pop().unwrap();
        assert_eq!(registry.id(&fresh_beta), Some(VariableId(0)));
        assert_eq!(registry.variables.len(), 2);
        let (reversed, registry) = instance_constraints(
            &mut context,
            &current,
            &ancestor,
            &[negative, second, first],
        );
        let fresh_beta = context.all_vars(&reversed[2].supertype).pop().unwrap();
        assert_eq!(registry.id(&fresh_beta), Some(VariableId(0)));
        assert!(!is_subtype_of_conjunction_instance(
            &mut context,
            &current,
            &ancestor,
            &[first, second, negative]
        ));
    }

    #[test]
    fn instance_subtyping_accepts_exact_repeats_without_processing_bdds() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Bound(0));
        let before = node_counts(&context);
        assert!(is_subtype_of_instance(&mut context, &alpha, &alpha));
        assert_eq!(node_counts(&context), before);
    }

    #[test]
    fn instance_subtyping_protects_every_current_variable() {
        let mut context = Ctx::new_test();
        let int = context.basic(Basic::Int);
        let ancestor = context.product(&int, &int);
        for variable in [Var::Free(0), Var::Bound(0)] {
            let alpha = context.var(variable);
            let current = context.product(&alpha, &int);
            // Instantiating the current alpha to bottom would incorrectly make
            // this succeed. It must remain arbitrary, even when non-free.
            assert!(!is_subtype_of_instance(&mut context, &current, &ancestor));
        }
    }

    #[test]
    fn instance_subtyping_renames_shared_names_apart() {
        let mut context = Ctx::new_test();
        for variable in [Var::Free(0), Var::Bound(0)] {
            let alpha = context.var(variable);
            let ancestor = context.product(&alpha, &alpha);
            let current = context.product(&alpha, &context.top());
            // The ancestor's alpha can become top, independently of the
            // protected current alpha with the same original name.
            assert!(is_subtype_of_instance(&mut context, &current, &ancestor));
        }
    }

    #[test]
    fn instance_subtyping_keeps_the_containment_direction() {
        let mut context = Ctx::new_test();
        let int = context.basic(Basic::Int);
        let bool_ = context.basic(Basic::Bool);
        let both = context.union(&int, &bool_);
        let narrow = context.product(&int, &int);
        let wide = context.product(&both, &int);
        assert!(is_subtype_of_instance(&mut context, &narrow, &wide));
        assert!(!is_subtype_of_instance(&mut context, &wide, &narrow));
    }

    #[test]
    fn arrow_instance_subtyping_respects_variance_and_protects_current_variables() {
        let mut context = Ctx::new_test();
        let int = context.basic(Basic::Int);
        let bool_ = context.basic(Basic::Bool);
        let either = context.union(&int, &bool_);
        let alpha = context.var(Var::Bound(0));
        let domain = context.union(&int, &alpha);
        let ancestor = context.arrow(&domain, &alpha);
        // A solution requires Int <= alpha <= (Int | Bool).
        let current = context.arrow(&either, &int);
        assert!(is_subtype_of_instance(&mut context, &current, &ancestor));
        // This would require Bool <= alpha <= Int, which is inconsistent.
        let incompatible = context.arrow(&int, &bool_);
        assert!(!is_subtype_of_instance(
            &mut context,
            &incompatible,
            &ancestor
        ));
        let fixed = context.arrow(&int, &int);
        for variable in [Var::Free(0), Var::Bound(0)] {
            let beta = context.var(variable);
            let current = context.arrow(&beta, &int);
            assert!(!is_subtype_of_instance(&mut context, &current, &fixed));
            let extra = context.intersect(&fixed, &beta);
            assert!(is_subtype_of_instance(&mut context, &extra, &ancestor));
        }
    }

    #[test]
    fn instance_subtyping_checks_conflicting_bounds_and_compound_instances() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Bound(0));
        let not_alpha = context.not(&alpha);
        let ancestor = context.product(&alpha, &not_alpha);
        let int = context.basic(Basic::Int);
        let bool_ = context.basic(Basic::Bool);
        let str_ = context.basic(Basic::Str);
        let good = context.product(&int, &bool_);
        let bad = context.product(&int, &int);
        assert!(is_subtype_of_instance(&mut context, &good, &ancestor));
        assert!(!is_subtype_of_instance(&mut context, &bad, &ancestor));
        let pair = context.product(&bool_, &str_);
        let replacement = context.union(&int, &pair);
        let complement = context.not(&replacement);
        let instance = context.product(&replacement, &complement);
        let extra = context.var(Var::Free(0));
        let extended = context.intersect(&instance, &extra);
        assert!(is_subtype_of_instance(&mut context, &instance, &ancestor));
        assert!(is_subtype_of_instance(&mut context, &extended, &ancestor));
    }

    #[test]
    fn instance_subtyping_renames_reference_arguments_without_captures() {
        let mut context = Ctx::new_test();
        let def = context.new_def_id();
        let parameter = Var::Bound(1);
        let p = context.var(parameter.clone());
        let not_p = context.not(&p);
        let body = context.product(&p, &not_p);
        context.define(def.clone(), vec![parameter], body);
        let alpha = context.var(Var::Bound(0));
        let ancestor = context.reference(def, vec![alpha]);
        let int = context.basic(Basic::Int);
        let bool_ = context.basic(Basic::Bool);
        let good = context.product(&int, &bool_);
        let bad = context.product(&int, &int);
        assert!(is_subtype_of_instance(&mut context, &good, &ancestor));
        assert!(!is_subtype_of_instance(&mut context, &bad, &ancestor));
    }

    #[test]
    fn instance_subtyping_uses_constructor_semantics_not_structural_equality() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let empty = context.product(&context.bottom(), &alpha);
        let ancestor = context.basic(Basic::Int);
        assert!(is_subtype_of_instance(&mut context, &empty, &ancestor));
    }

    #[test]
    fn instance_subtyping_does_not_force_unneeded_lazy_unions() {
        let mut context = Ctx::new_test();
        let int = context.basic(Basic::Int);
        let mut component = int;
        let mut ancestor = context.bottom();
        for _ in 0..24 {
            let pair = context.product(&component, &int);
            ancestor = context.union(&ancestor, &pair);
            component = pair;
        }
        assert_ne!(
            context.products.lazy(ancestor.products),
            context.products.bottom()
        );
        let before = node_counts(&context);
        let bottom = context.bottom();
        assert!(is_subtype_of_instance(&mut context, &bottom, &ancestor));
        assert_eq!(node_counts(&context), before);
    }

    proptest! {
        #![proptest_config(ProptestConfig { cases: 256, failure_persistence: None, ..ProptestConfig::default() })]

        #[test]
        fn instance_subtyping_accepts_substitution_witnesses_and_extra_intersections(
            ancestor in arb_expr(2), replacements in prop::array::uniform4(arb_expr(1)),
            extra in arb_expr(1),
        ) {
            let mut context = Ctx::new_test();
            let ancestor = ancestor.eval(&mut context);
            let mut sigma = Substitution::new();
            for (index, replacement) in replacements.iter().enumerate() {
                let ty = replacement.eval(&mut context);
                sigma.bind(Var::Free(index as u32), ty);
            }
            let instance = context.substitute(&sigma, &ancestor);
            let extra = extra.eval(&mut context);
            let current = context.intersect(&instance, &extra);
            prop_assert!(is_subtype_of_instance(&mut context, &current, &ancestor));
        }
    }

    #[test]
    fn constraints_store_full_types_without_changing_lazy_bdds() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let beta = context.var(Var::Free(1));
        let either = context.union(&alpha, &beta);
        let before = node_counts(&context);

        let constraints: ConstraintSet = vec![
            Constraint {
                subtype: either,
                supertype: alpha,
            },
            Constraint {
                subtype: beta,
                supertype: either,
            },
        ];
        let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);

        assert_eq!(constraints[0].subtype, either);
        assert_eq!(constraints[0].supertype, alpha);
        assert_eq!(constraints[1].subtype, beta);
        assert_eq!(constraints[1].supertype, either);
        assert_eq!(registry.variables, vec![Var::Free(0), Var::Free(1)]);
        assert_eq!(context.basics.lazy(either.basics), beta.basics);
        assert_eq!(context.products.lazy(either.products), beta.products);
        assert_eq!(context.arrows.lazy(either.arrows), beta.arrows);
        assert_eq!(node_counts(&context), before);
    }

    #[test]
    fn normalized_bounds_distinguish_lower_and_upper_directions() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let constraints = vec![Constraint {
            subtype: alpha,
            supertype: context.top(),
        }];
        let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);
        let variable = registry.id(&Var::Free(0)).unwrap();
        let int = context.basic(Basic::Int);
        let lower = Bound::Lower { variable, ty: int };
        let upper = Bound::Upper { variable, ty: int };
        let normalized: NormalizedConstraintSet = vec![lower, upper];

        assert_ne!(lower, upper);
        assert_eq!(normalized, vec![lower, upper]);
        assert!(matches!(normalized[0], Bound::Lower { ty, .. } if ty == int));
        assert!(matches!(normalized[1], Bound::Upper { ty, .. } if ty == int));
    }

    #[test]
    fn bounds_rows_default_to_the_full_type_universe() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let constraints = vec![Constraint {
            subtype: alpha,
            supertype: context.top(),
        }];
        let registry = VariableRegistry::from_constraints(&context, &constraints, &[]);
        let variable = registry.id(&Var::Free(0)).unwrap();
        let before = node_counts(&context);
        let row = BoundsRow::new(variable, &context);

        assert_eq!(row.variable, variable);
        assert_eq!(row.lower, context.bottom());
        assert_eq!(row.upper, context.top());
        assert_eq!(node_counts(&context), before);
    }

    #[test]
    fn registry_orders_substitutable_variables_before_protected_ones() {
        let mut context = Ctx::new_test();
        let protected_free = context.var(Var::Free(0));
        let substitutable_free = context.var(Var::Free(1));
        let substitutable_bound = context.var(Var::Bound(0));
        let protected_bound = context.var(Var::Bound(1));
        let constraints = vec![
            Constraint {
                subtype: protected_free,
                supertype: substitutable_free,
            },
            Constraint {
                subtype: substitutable_bound,
                supertype: protected_bound,
            },
        ];
        // Protected-list order does not override first-encounter order.
        let registry = VariableRegistry::from_constraints(
            &context,
            &constraints,
            &[Var::Bound(1), Var::Free(0)],
        );
        let expected = [Var::Free(1), Var::Bound(0), Var::Free(0), Var::Bound(1)];

        for (index, variable) in expected.iter().enumerate() {
            let id = registry.id(variable).unwrap();
            assert_eq!(id, VariableId(index));
            assert_eq!(registry.variable(id), variable);
            assert_eq!(
                registry.role(id),
                if index < 2 {
                    VariableRole::Substitutable
                } else {
                    VariableRole::Protected
                }
            );
        }
        let ids = expected.map(|variable| registry.id(&variable).unwrap());
        assert!(ids.windows(2).all(|pair| pair[0] < pair[1]));
    }

    #[test]
    fn registry_deduplicates_variables_across_constraints_and_fields() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let constraint = Constraint {
            subtype: alpha,
            supertype: alpha,
        };
        let registry = VariableRegistry::from_constraints(
            &context,
            &[constraint, constraint],
            &[Var::Free(0), Var::Free(0)],
        );

        assert_eq!(registry.variables, vec![Var::Free(0)]);
        let id = registry.id(&Var::Free(0)).unwrap();
        assert_eq!(registry.role(id), VariableRole::Protected);
        assert_eq!(registry.id(&Var::Bound(0)), None);
    }

    #[test]
    fn registry_collects_non_free_variables_in_nested_reference_arguments() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Bound(0));
        let beta = context.var(Var::Bound(1));
        let gamma = context.var(Var::Free(0));
        let int = context.basic(Basic::Int);
        let pair = context.product(&int, &alpha);
        let arrow = context.arrow(&beta, &gamma);
        let def = context.new_def_id();
        let reference = context.reference(def, vec![pair, arrow]);
        let constraints = vec![Constraint {
            subtype: reference,
            supertype: context.bottom(),
        }];
        let before = node_counts(&context);
        let registry = VariableRegistry::from_constraints(&context, &constraints, &[Var::Bound(1)]);

        assert_eq!(
            registry.variables,
            vec![Var::Bound(0), Var::Free(0), Var::Bound(1)]
        );
        assert_eq!(node_counts(&context), before);
        // The referenced definition is intentionally not registered: collection
        // must only inspect its arguments, not attempt to unfold it.
    }

    #[test]
    fn registry_ignores_protected_variables_absent_from_constraints() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let constraints = vec![Constraint {
            subtype: alpha,
            supertype: context.top(),
        }];
        let registry = VariableRegistry::from_constraints(&context, &constraints, &[Var::Free(9)]);

        assert_eq!(registry.variables, vec![Var::Free(0)]);
        assert_eq!(registry.id(&Var::Free(9)), None);
        assert_eq!(
            registry.role(registry.id(&Var::Free(0)).unwrap()),
            VariableRole::Substitutable
        );
    }

    #[test]
    fn registry_of_an_empty_constraint_set_has_no_variables() {
        let context = Ctx::new_test();
        let constraints: ConstraintSet = Vec::new();
        let registry = VariableRegistry::from_constraints(&context, &constraints, &[Var::Bound(0)]);

        assert!(registry.variables.is_empty());
        assert_eq!(registry.id(&Var::Bound(0)), None);
    }

    #[test]
    fn building_the_same_registry_reproduces_its_order() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(2));
        let beta = context.var(Var::Free(1));
        let constraints = vec![Constraint {
            subtype: alpha,
            supertype: beta,
        }];
        let first = VariableRegistry::from_constraints(&context, &constraints, &[]);
        let second = VariableRegistry::from_constraints(&context, &constraints, &[]);

        assert_eq!(first.variables, vec![Var::Free(2), Var::Free(1)]);
        assert_eq!(first.variables, second.variables);
        assert_eq!(first.id(&Var::Free(2)), second.id(&Var::Free(2)));
        assert_eq!(first.id(&Var::Free(1)), second.id(&Var::Free(1)));
    }
}
