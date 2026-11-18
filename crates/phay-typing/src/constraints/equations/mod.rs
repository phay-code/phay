//! Represent the solution freedom of one saturated alternative as equations.
//!
//! For each interval `L <= alpha <= U`, construct
//! `alpha = (L | beta) & U` with a fresh parameter `beta`. Replacing `beta`
//! with arbitrary types covers the interval rather than selecting one endpoint.
//! Saturation and well-ordering are preconditions, not checks performed here.
//!
//! Right-hand sides may still reference equation variables. Conversion is not
//! substitution extraction: [`EquationSystem::solve`] separately delegates to
//! the dependency solver, which can register recursive definitions.
//! Ancestor matching and Boolean solvability do not need either stage.
//!
//! Conversion uses ordinary Boolean type operations and `VarSource`, but never
//! unfolds definitions, allocates definition IDs, checks semantic subtyping,
//! normalizes BDDs, or requests another solver alternative. Fresh parameters
//! remain outside the immutable query registry and equation domain.
//!
//! This is the constraints-to-equations step of [Polymorphic Functions, Part 2],
//! Appendix C.1.3.
//!
//! [Polymorphic Functions, Part 2]: https://www.irif.fr/~gc/papers/polydeuces-part2.pdf

use super::merge::MergedConstraintSet;
use super::{VariableRegistry, VariableRole};
use crate::poly::Substitution;
use crate::types::{Dnfs, TypeConfig, TypeContext};

/// An unsolved equation `variable = ty`, with a consumer-owned left-hand side.
///
/// `ty` can contain other equation variables or guarded self-occurrences.
/// Do not apply this as a simultaneous substitution binding before solving
/// those dependencies. Derived equality compares stored variables and handles,
/// not semantic equation equivalence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Equation<V> {
    /// One of the distinct variables in the equation domain.
    pub(crate) variable: V,
    /// Full type in the solving context; equation-domain occurrences remain unresolved.
    pub(crate) ty: Dnfs,
}

/// Owns one alternative's equations and the fresh parameters describing its family.
///
/// Left-hand sides are distinct consumer variables in input-registry order,
/// not borrowed registry IDs. Each equation has one corresponding fresh
/// parameter outside the domain and input registry. Record that parameter even
/// if Boolean reduction erases its occurrence; optional public postprocessing
/// can remove irrelevant parameter metadata later.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct EquationSystem<V> {
    /// Dependency-bearing equations, not yet valid substitution bindings.
    equations: Vec<Equation<V>>,
    /// One generated parameter per equation, in the same order.
    parameters: Vec<V>,
}

impl<V: Clone + Eq> EquationSystem<V> {
    /// Converts one already-saturated alternative into parameterized equations.
    ///
    /// `bounds`, `registry`, and `context` must belong to the same query. Rows
    /// must already be well-ordered and saturated; this is not validated.
    /// Only present, substitutable rows generate equations. Missing variables
    /// remain outside the domain, and interval defaults already come from merging.
    ///
    /// For each `L <= alpha <= U`, generate a parameter through `VarSource`
    /// and form `alpha = (L | beta) & U`. Its uniqueness contract must keep
    /// parameters distinct from query variables and one another. Do not register
    /// them as equation unknowns or derive their role from `TypeVar::is_free`:
    /// staying outside the domain preserves isolation order and well-ordering.
    /// No consistency solve or additional alternative is requested.
    ///
    /// # Panics
    ///
    /// Panics for an out-of-range row ID or a protected left-hand-side variable.
    /// Context/registry mixing and malformed unsaturated inputs are unsupported.
    pub(crate) fn from_saturated<T: TypeConfig<Var = V>>(
        context: &mut TypeContext<T>,
        registry: &VariableRegistry<V>,
        bounds: &MergedConstraintSet,
    ) -> Self {
        let mut equations = Vec::with_capacity(bounds.rows().len());
        let mut parameters = Vec::with_capacity(bounds.rows().len());
        for row in bounds.rows() {
            assert_eq!(
                registry.role(row.variable),
                VariableRole::Substitutable,
                "cannot construct an equation for a protected variable"
            );
            let parameter = context.fresh_var();
            let parameter_type = context.var(parameter.clone());
            let lower_or_parameter = context.union(&row.lower, &parameter_type);
            let ty = context.intersect(&lower_or_parameter, &row.upper);
            equations.push(Equation {
                variable: registry.variable(row.variable).clone(),
                ty,
            });
            parameters.push(parameter);
        }
        Self {
            equations,
            parameters,
        }
    }

    /// Returns the equations in increasing input-registry order of left-hand sides.
    pub(crate) fn equations(&self) -> &[Equation<V>] {
        &self.equations
    }

    /// Returns generated parameters in equation order, including erased occurrences.
    /// This is metadata for the solution family, not a list of equation unknowns.
    pub(crate) fn parameters(&self) -> &[V] {
        &self.parameters
    }

    /// Resolves equation dependencies into one simultaneous substitution.
    ///
    /// The returned domain is exactly the left-hand-side variables; outside
    /// variables remain unchanged. Recursive groups become generated definitions
    /// with explicit outside-variable arguments. Parameter metadata stays on
    /// this system, even if some parameters disappear from the solved types.
    ///
    /// The input, side-effect, and panic contracts of [`super::solve::solve`]
    /// apply. This does not check satisfiability or pull another alternative.
    pub(crate) fn solve<T: TypeConfig<Var = V>>(
        &self,
        context: &mut TypeContext<T>,
    ) -> Substitution<T> {
        super::solve::solve(context, &self.equations)
    }
}

#[cfg(test)]
mod tests;
