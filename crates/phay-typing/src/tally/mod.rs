//! Find replacements for type variables that satisfy subtype constraints.
//!
//! A [`Constraint`] asks for one type to be a subtype of another. Supply several
//! constraints to [`TypeContext::tally`] to find replacements that satisfy all
//! of them together. This search is called **tallying**. Unlike
//! [`subtype`](crate::subtype) checks, the relationships need not hold for every
//! possible assignment of the variables. You can protect selected variables
//! from replacement, regardless of whether they are marked free.
//!
//! # Getting solutions
//!
//! [`TypeContext::tally`] returns a [`Tally`] cursor; searching starts when you
//! request results. [`Tally::next`] returns one [`TallySolution`] at a time, or
//! `None` when no more solutions remain. Stop early if one result is enough, or
//! keep requesting results to cover all solutions.
//!
//! Use [`Tally::poll_next`] to advance the search incrementally with a search-step
//! allowance per call. If more work is needed, it returns `Pending` and retains
//! its progress for the next call.
//!
//! Each result contains a substitution (a mapping from variables to types) and
//! fresh type parameters. Choosing types for those parameters gives a family
//! of solutions, rather than just one fixed assignment. Results may overlap or
//! repeat. You can optionally simplify their replacement types with
//! [`TallySolution::simplify_replacements`] and remove unused or irrelevant
//! parameters with [`TallySolution::cleanup_parameters`].
//!
//! Use the same context for constructing constraints and requesting results.
//! Do not redefine named types used by the constraints while you are still
//! requesting results from the cursor.
//! See [`Tally`] for recursive-input and uniqueness requirements for generated
//! variables and definition identifiers.
//!
//! # Example
//!
//! Find replacements for a variable that include every value of `lower` and
//! contain only values of `upper`:
//!
//! ```
//! use phay_typing::tally::{Constraint, TallySolution};
//! use phay_typing::types::{Dnfs, TypeConfig, TypeContext};
//!
//! fn between<T: TypeConfig>(
//!     context: &mut TypeContext<T>,
//!     variable: T::Var,
//!     lower: Dnfs,
//!     upper: Dnfs,
//! ) -> Option<TallySolution<T>> {
//!     let unknown = context.var(variable); // The type variable to solve for.
//!     let inputs = [
//!         // lower <= unknown <= upper
//!         Constraint { subtype: lower, supertype: unknown },
//!         Constraint { subtype: unknown, supertype: upper },
//!     ];
//!     let mut solutions = context.tally(&inputs, &[]);
//!     // Result: Some(solution) if possible; None if the bounds cannot be met.
//!     solutions.next(context)
//! }
//! ```

pub use crate::constraints::Constraint;
use crate::constraints::VariableRegistry;
use crate::constraints::equations::EquationSystem;
use crate::constraints::saturate::Saturator;
use crate::poly::Substitution;
use crate::types::{TypeConfig, TypeContext};
use std::rc::Rc;
use std::task::Poll;

/// A substitution describing a family of solutions to the input constraints.
///
/// The substitution satisfies every constraint. Replacing its fresh parameters
/// with chosen types gives more solutions in the same family. Parameters are
/// not unsolved input variables: they express choices the constraints allow.
/// Protected variables stay unchanged. Input variables needing no restriction
/// may have no binding and also stay unchanged.
///
/// Replacement types belong to the context that produced this result. They may
/// reference generated recursive definitions registered there. Those definitions
/// and the type handles remain valid after the solution or cursor is dropped.
pub struct TallySolution<T: TypeConfig> {
    /// Solved simultaneous bindings, with no unresolved equation-domain variables
    /// in replacements or generated bodies. Missing input variables stay arbitrary.
    substitution: Substitution<T>,
    /// Generated family parameters in equation order, including erased or
    /// irrelevant ones until explicit cleanup. Not the substitution domain or
    /// every variable in its replacements; is_free does not determine membership.
    parameters: Vec<T::Var>,
}

impl<T: TypeConfig> TallySolution<T> {
    /// Returns the variable replacements that satisfy all input constraints.
    ///
    /// Apply them with [`TypeContext::substitute`]. Variables with no binding
    /// stay unchanged; parameter choices can be applied with another substitution.
    pub fn substitution(&self) -> &Substitution<T> {
        &self.substitution
    }

    /// Returns the fresh parameters describing choices within this solution family.
    ///
    /// Some may not occur in the replacements or affect their meaning; call
    /// [`Self::cleanup_parameters`] to remove them. This is not a list of all
    /// variables in the replacements: protected and unconstrained input
    /// variables are not parameters. Parameter status does not depend on
    /// `TypeVar::is_free`. Cleanup preserves the order of retained parameters.
    pub fn parameters(&self) -> &[T::Var] {
        &self.parameters
    }

    /// Simplifies the replacement types in place, preserving the solution family.
    ///
    /// The variables with bindings, their order, and the parameter list stay
    /// unchanged.
    /// Call [`Self::cleanup_parameters`] separately to remove irrelevant
    /// parameters. Neither operation requests more solutions or changes later
    /// results from the cursor.
    ///
    /// Use the context that produced this solution, without redefining types
    /// used by it. The input requirements, costs, limitations, and panic
    /// conditions of [`TypeContext::simplify`] apply. This is optional and has
    /// no work or time limit; registered definitions are not changed.
    ///
    /// ```
    /// # use phay_typing::tally::TallySolution;
    /// # use phay_typing::types::{TypeConfig, TypeContext};
    /// # fn simplify<T: TypeConfig>(ctx: &mut TypeContext<T>, mut solution: TallySolution<T>) {
    /// solution.simplify_replacements(ctx);
    /// solution.cleanup_parameters(ctx); // Optional, separate metadata cleanup.
    /// # }
    /// ```
    pub fn simplify_replacements(&mut self, context: &mut TypeContext<T>) {
        // Share memoized component work across roots while definitions are fixed.
        // Rebuild bindings in their original order; simplifying types must not
        // silently remove parameter metadata or change the substitution domain.
        let mut simplifier = crate::simplify::Simplifier::default();
        let mut substitution = Substitution::new();
        for (variable, ty) in self.substitution.bindings() {
            substitution.bind(variable.clone(), simplifier.simplify(context, ty));
        }
        self.substitution = substitution;
    }

    /// Removes parameters that affect none of the replacement types.
    ///
    /// Returns the number removed. A parameter matters if replacing it with the
    /// empty type changes any replacement's meaning; see
    /// [`TypeContext::is_meaningful`]. Irrelevant parameters are replaced with
    /// the empty type and removed from [`Self::parameters`]. Every replacement
    /// remains equivalent, so the solution family is preserved.
    ///
    /// Only this solution's listed parameters are candidates, regardless of
    /// `TypeVar::is_free`. The variables with bindings, their order, and retained
    /// parameter order stay unchanged. Protected and unconstrained input variables
    /// are not removed. For references, cleanup rewrites arguments, not registered
    /// definition bodies or their formal parameter lists.
    ///
    /// Call this explicitly with the context that produced the solution and
    /// without redefining types it uses. It does not request more solutions,
    /// affect later cursor results, simplify other parts of the types, merge
    /// families, or combine meaningful parameters into fewer parameters.
    ///
    /// There is no work or time limit. A parameter may need two subtype checks
    /// per replacement, with the input and panic contracts of
    /// [`TypeContext::is_subtype`]. Cleanup can allocate type storage and generate
    /// internal variables, but generates no definition identifiers.
    ///
    /// ```
    /// # use phay_typing::tally::TallySolution;
    /// # use phay_typing::types::{TypeConfig, TypeContext};
    /// # fn clean<T: TypeConfig>(ctx: &mut TypeContext<T>, mut solution: TallySolution<T>) {
    /// let removed = solution.cleanup_parameters(ctx);
    /// // solution.parameters() now contains only parameters that affect a replacement.
    /// # }
    /// ```
    pub fn cleanup_parameters(&mut self, context: &mut TypeContext<T>) -> usize {
        if self.parameters.is_empty() {
            return 0;
        }
        // One syntactic scan per replacement supplies an absence fast path for
        // every candidate. Use all_vars, not free_vars: a source may issue
        // non-free parameters, and protected input variables are not candidates.
        let variables: Vec<_> = self
            .substitution
            .bindings()
            .iter()
            .map(|(_, ty)| context.all_vars(ty))
            .collect();
        let mut retained = Vec::with_capacity(self.parameters.len());
        let mut removed = Substitution::new();
        for parameter in &self.parameters {
            let meaningful =
                self.substitution
                    .bindings()
                    .iter()
                    .zip(&variables)
                    .any(|((_, ty), variables)| {
                        variables.contains(parameter) && context.is_meaningful(ty, parameter)
                    });
            if meaningful {
                retained.push(parameter.clone());
            } else {
                removed.bind(parameter.clone(), context.bottom());
            }
        }
        let count = removed.bindings().len();
        if count == 0 {
            return 0;
        }
        // Test candidates against the original replacements before rewriting.
        // Equivalence is stable under substitution, so individually irrelevant
        // parameters can all be replaced with bottom simultaneously. This keeps
        // each replacement equivalent and each retained parameter meaningful.
        let mut substitution = Substitution::new();
        for ((variable, ty), variables) in self.substitution.bindings().iter().zip(&variables) {
            let affected = removed
                .bindings()
                .iter()
                .any(|(parameter, _)| variables.contains(parameter));
            let replacement = if affected {
                context.substitute(&removed, ty)
            } else {
                *ty
            };
            substitution.bind(variable.clone(), replacement);
        }
        // Publish matching bindings and metadata only after every replacement
        // has been built. The cursor and its deferred alternatives are untouched.
        self.substitution = substitution;
        self.parameters = retained;
        count
    }

    /// Consumes this solution, returning its substitution and fresh parameter list.
    pub fn into_parts(self) -> (Substitution<T>, Vec<T::Var>) {
        (self.substitution, self.parameters)
    }
}

/// A search that returns solution families one at a time.
///
/// Create one with [`TypeContext::tally`]. Use [`Self::next`] to get the next
/// solution or [`Self::poll_next`] to advance with a search-step allowance.
/// Exhausting the cursor covers all solutions, but returned families may overlap
/// or repeat; they are not guaranteed to be minimal or distinct.
///
/// The cursor owns its search state and borrows neither the inputs nor the
/// context between calls. Always request results using the context that created
/// it; mixing contexts is unsupported and not detected. Do not redefine named
/// types used by the constraints while still requesting results. Adding unrelated
/// definitions is allowed, including definitions generated for the results.
///
/// Recursive inputs must be regular and contractive as described by
/// [`TypeContext::is_subtype`], with finitely many distinct components reachable
/// after instantiating definitions. These properties are not validated.
/// Generated variables and definition identifiers must satisfy
/// [`VarSource`](crate::types::VarSource) and [`DefSource`](crate::types::DefSource)
/// uniqueness requirements, including avoiding names in earlier results.
#[must_use = "tallying starts only when the cursor is pulled"]
pub struct Tally<T: TypeConfig> {
    /// Owns the shared registry and deferred normalization/saturation frontier.
    /// Keep equations, generated names, and postprocessing out of suspended
    /// search state: Boolean existence checks use this same core independently.
    saturator: Saturator<T::Var>,
}

impl<T: TypeConfig> TypeContext<T> {
    /// Starts a search for variable replacements satisfying every constraint.
    ///
    /// One substitution must satisfy all constraints together. Variables in
    /// `protected` must stay unchanged, regardless of `TypeVar::is_free`.
    /// Protected variables absent from the inputs are ignored.
    ///
    /// All input types must belong to this context and meet [`Tally`]'s
    /// recursive-input and name-uniqueness requirements. Construction does not
    /// check the constraints, unfold references, allocate type storage, or call
    /// either name source. Searching begins when a result is requested.
    pub fn tally(&self, constraints: &[Constraint], protected: &[T::Var]) -> Tally<T> {
        let registry = Rc::new(VariableRegistry::from_constraints(
            self,
            constraints,
            protected,
        ));
        Tally {
            saturator: Saturator::with_registry(constraints, registry),
        }
    }
}

impl<T: TypeConfig> Tally<T> {
    /// Searches until the next solution family is found, or returns `None` if exhausted.
    ///
    /// With no input constraints, returns one empty substitution; inconsistent
    /// constraints yield no solutions. After exhaustion, every later call
    /// returns `None`. Each call needs mutable access to the original context,
    /// so the cursor is not an `Iterator`.
    ///
    /// There is no work or time limit. Searching may allocate type storage;
    /// producing a solution can generate parameters and register new recursive
    /// definitions. Later alternatives are left for later calls. The context,
    /// definition, and name-uniqueness requirements on [`Tally`] apply.
    ///
    /// # Panics
    ///
    /// Panics if a reached reference is undefined or has the wrong number of
    /// arguments, or the definition source returns an identifier already known
    /// to the context.
    pub fn next(&mut self, context: &mut TypeContext<T>) -> Option<TallySolution<T>> {
        loop {
            let mut fuel = usize::MAX;
            if let Poll::Ready(result) = self.poll_next(context, &mut fuel) {
                return result;
            }
        }
    }

    /// Advances the search using the search-step allowance in `fuel`.
    ///
    /// Decrements `fuel` as search steps are performed. The result is:
    /// - `Ready(Some(solution))` when a solution family is available;
    /// - `Ready(None)` when no more solutions remain;
    /// - `Pending` when more search work is needed. Progress is retained; call
    ///   again with another allowance. This does not mean the constraints failed.
    ///
    /// The allowance is not a timeout: individual type operations and consumer
    /// callbacks are not preempted. Once the search finds a consistent set of
    /// bounds, constructing the solution also runs without interruption or
    /// further allowance. Parameters and definition identifiers are generated
    /// only at that point, not for suspended search work.
    /// The context, side-effect, and panic contracts of [`Self::next`] apply.
    pub fn poll_next(
        &mut self,
        context: &mut TypeContext<T>,
        fuel: &mut usize,
    ) -> Poll<Option<TallySolution<T>>> {
        let bounds = match self.saturator.poll_next(context, fuel) {
            Poll::Pending => return Poll::Pending,
            Poll::Ready(None) => return Poll::Ready(None),
            Poll::Ready(Some(bounds)) => bounds,
        };
        // Only a ready alternative crosses from search to witness construction.
        // This work is unbudgeted and must not run on Pending: it generates
        // parameters and may register recursive definitions in the caller's
        // context. No later alternative is pulled to construct this one witness.
        let equations = EquationSystem::from_saturated(context, self.saturator.registry(), &bounds);
        let substitution = equations.solve(context);
        Poll::Ready(Some(TallySolution {
            substitution,
            parameters: equations.parameters().to_vec(),
        }))
    }
}

#[cfg(test)]
mod tests;
