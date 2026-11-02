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
//! Record constraints use exact normalization and share one substitution with
//! all other value kinds. Recursive records follow [`Tally`]'s regularity,
//! contractivity, and finite-component requirements.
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
mod tests {
    use super::*;
    use crate::testing::{Basic, Name, Var};
    use crate::types::{BasicAtom, DefSource, Dnfs, FieldType, RecordOpenness, VarSource};
    use std::cell::Cell;

    // Deliberately return non-free parameters: tallying must not classify them
    // using TypeVar::is_free. Test consumer names implement neither Hash nor Ord.
    struct Vars(Rc<Cell<u32>>);
    impl VarSource for Vars {
        type Var = Var;
        fn fresh(&mut self) -> Var {
            let next = self.0.get();
            self.0.set(next + 1);
            Var::Bound(1000 + next)
        }
    }

    struct Defs(Rc<Cell<u32>>);
    impl DefSource for Defs {
        type DefId = Name;
        fn fresh(&mut self) -> Name {
            let next = self.0.get();
            self.0.set(next + 1);
            Name(1000 + next)
        }
    }

    struct Config;
    impl TypeConfig for Config {
        type Label = &'static str;
        type Var = Var;
        type Basic = Basic;
        type DefId = Name;
        type Vars = Vars;
        type Defs = Defs;
    }

    type Context = TypeContext<Config>;

    fn context() -> (Context, Rc<Cell<u32>>, Rc<Cell<u32>>) {
        let vars = Rc::new(Cell::new(0));
        let defs = Rc::new(Cell::new(0));
        (
            Context::new(Vars(vars.clone()), Defs(defs.clone())),
            vars,
            defs,
        )
    }

    fn c(subtype: Dnfs, supertype: Dnfs) -> Constraint {
        Constraint { subtype, supertype }
    }

    fn nodes(context: &Context) -> usize {
        context.basics.node_count()
            + context.products.node_count()
            + context.arrows.node_count()
            + context.records.node_count()
    }

    fn equal(context: &mut Context, left: Dnfs, right: Dnfs) -> bool {
        context.is_subtype(&left, &right) && context.is_subtype(&right, &left)
    }

    fn satisfies(
        context: &mut Context,
        inputs: &[Constraint],
        solution: &Substitution<Config>,
    ) -> bool {
        inputs.iter().all(|input| {
            let left = context.substitute(solution, &input.subtype);
            let right = context.substitute(solution, &input.supertype);
            context.is_subtype(&left, &right)
        })
    }

    fn record_cons(context: &mut Context, head: Dnfs, tail: Dnfs) -> Dnfs {
        context.record(
            [
                ("head", FieldType::required(head)),
                ("tail", FieldType::required(tail)),
            ],
            RecordOpenness::Closed,
        )
    }

    #[test]
    fn record_list_tallying_generates_closed_definitions_only_when_ready() {
        let (mut ctx, vars, defs) = context();
        let alpha = ctx.var(Var::Bound(0));
        let element = ctx.var(Var::Free(0));
        let empty = ctx.record([], RecordOpenness::Closed);
        let cons = record_cons(&mut ctx, element, alpha);
        let body = ctx.union(&empty, &cons);
        let inputs = [c(body, alpha), c(alpha, body)];
        let mut cursor = ctx.tally(&inputs, &[Var::Free(0)]);
        let before = nodes(&ctx);
        assert!(cursor.poll_next(&mut ctx, &mut 0).is_pending());
        assert_eq!(nodes(&ctx), before);
        let mut ready = None;
        let mut suspended = false;
        for _ in 0..4096 {
            match cursor.poll_next(&mut ctx, &mut 1) {
                Poll::Pending => {
                    suspended = true;
                    assert_eq!((vars.get(), defs.get()), (0, 0));
                }
                Poll::Ready(solution) => {
                    ready = solution;
                    break;
                }
            }
        }
        assert!(suspended);
        let solution = ready.expect("record equality must yield a recursive solution");
        assert_eq!((vars.get(), defs.get()), (1, 1));
        assert_eq!(solution.substitution().bindings().len(), 1);
        assert_eq!(solution.substitution().bindings()[0].0, Var::Bound(0));
        let result = ctx.substitute(solution.substitution(), &alpha);
        assert_eq!(ctx.substitute(solution.substitution(), &element), element);
        let (parameters, closed_body) = ctx.definition(&Name(1000)).unwrap();
        assert!(parameters.contains(&Var::Free(0)));
        assert!(
            ctx.all_vars(&closed_body)
                .iter()
                .all(|var| parameters.contains(var))
        );
        assert!(!ctx.all_vars(&closed_body).contains(&Var::Bound(0)));
        assert!(satisfies(&mut ctx, &inputs, solution.substitution()));
        let expected = ctx.substitute(solution.substitution(), &body);
        let unfolded = ctx.unfold_references(&result);
        assert!(equal(&mut ctx, unfolded, expected));
        drop(cursor);
        let definition = ctx.definition(&Name(1000));
        let int = ctx.basic(Basic::Int);
        let str_ = ctx.basic(Basic::Str);
        let mut specialize = Substitution::new();
        specialize.bind(Var::Free(0), int);
        let int_list = ctx.substitute(&specialize, &result);
        let mut witness = empty;
        for _ in 0..5 {
            assert!(ctx.is_subtype(&witness, &int_list));
            let wrong = record_cons(&mut ctx, str_, witness);
            assert!(!ctx.is_subtype(&wrong, &int_list));
            witness = record_cons(&mut ctx, int, witness);
        }
        assert_eq!(ctx.definition(&Name(1000)), definition);
    }

    #[test]
    fn mutually_recursive_record_solutions_reserve_the_whole_group_and_keep_negative_parameters() {
        let (mut ctx, vars, defs) = context();
        let alpha = ctx.var(Var::Bound(0));
        let beta = ctx.var(Var::Free(1));
        let protected = ctx.var(Var::Free(0));
        let negative = ctx.not(&protected);
        let first = ctx.record(
            [
                ("next", FieldType::optional(beta)),
                ("value", FieldType::required(negative)),
            ],
            RecordOpenness::Closed,
        );
        let second = ctx.record([("back", FieldType::optional(alpha))], RecordOpenness::Open);
        let inputs = [
            c(first, alpha),
            c(alpha, first),
            c(second, beta),
            c(beta, second),
        ];
        let mut solution = ctx.tally(&inputs, &[Var::Free(0)]).next(&mut ctx).unwrap();
        assert_eq!((vars.get(), defs.get()), (2, 2));
        assert_eq!(solution.substitution().bindings().len(), 2);
        let domain = [Var::Bound(0), Var::Free(1)];
        for def in [Name(1000), Name(1001)] {
            let (parameters, body) = ctx
                .definition(&def)
                .expect("both forward definitions must resolve");
            assert!(parameters.contains(&Var::Free(0)));
            assert!(
                ctx.all_vars(&body)
                    .iter()
                    .all(|var| parameters.contains(var) && !domain.contains(var))
            );
        }
        for input in [&alpha, &beta] {
            let result = ctx.substitute(solution.substitution(), input);
            let BasicAtom::Ref(def, args) = ctx.basics.node_atom(result.basics) else {
                panic!("expected a recursive reference")
            };
            assert!(ctx.definition(def).is_some());
            assert!(args.contains(&protected));
            assert!(
                ctx.all_vars(&result)
                    .iter()
                    .all(|var| !domain.contains(var))
            );
        }
        assert_eq!(
            ctx.substitute(solution.substitution(), &protected),
            protected
        );
        assert!(satisfies(&mut ctx, &inputs, solution.substitution()));
        let definitions = [Name(1000), Name(1001)].map(|def| ctx.definition(&def));
        let parameters = solution.parameters().to_vec();
        let before = solution.substitution().bindings().to_vec();
        solution.simplify_replacements(&mut ctx);
        assert_eq!(solution.parameters(), parameters);
        for ((variable, old), (after_variable, new)) in
            before.iter().zip(solution.substitution().bindings())
        {
            assert_eq!(variable, after_variable);
            assert!(equal(&mut ctx, *old, *new));
        }
        assert!(satisfies(&mut ctx, &inputs, solution.substitution()));
        assert_eq!(
            [Name(1000), Name(1001)].map(|def| ctx.definition(&def)),
            definitions
        );
        assert_eq!(defs.get(), 2);
        for parameter_value in [ctx.bottom(), ctx.top()] {
            let mut instantiate = Substitution::new();
            for parameter in solution.parameters() {
                instantiate.bind(parameter.clone(), parameter_value);
            }
            let specialized = ctx.compose(solution.substitution(), &instantiate);
            assert!(satisfies(&mut ctx, &inputs, &specialized));
        }
    }

    #[test]
    fn recursive_record_family_parameters_remain_meaningful_and_can_be_instantiated() {
        let (mut ctx, vars, defs) = context();
        let alpha = ctx.var(Var::Bound(0));
        let element = ctx.var(Var::Free(0));
        let empty = ctx.record([], RecordOpenness::Closed);
        let cons = record_cons(&mut ctx, element, alpha);
        let upper = ctx.union(&empty, &cons);
        let inputs = [c(alpha, upper)];
        let mut solution = ctx.tally(&inputs, &[Var::Free(0)]).next(&mut ctx).unwrap();
        assert_eq!((vars.get(), defs.get()), (1, 1));
        assert_eq!(solution.parameters().len(), 1);
        let parameter = solution.parameters()[0].clone();
        let result = ctx.substitute(solution.substitution(), &alpha);
        assert!(ctx.all_vars(&result).contains(&parameter));
        assert!(ctx.all_vars(&result).contains(&Var::Free(0)));
        let definition = ctx.definition(&Name(1000));
        let parameters = solution.parameters().to_vec();
        let before = solution.substitution().bindings().to_vec();
        solution.simplify_replacements(&mut ctx);
        assert_eq!(solution.parameters(), parameters);
        for ((variable, old), (after_variable, new)) in
            before.iter().zip(solution.substitution().bindings())
        {
            assert_eq!(variable, after_variable);
            assert!(equal(&mut ctx, *old, *new));
        }
        assert!(satisfies(&mut ctx, &inputs, solution.substitution()));
        assert_eq!(solution.cleanup_parameters(&mut ctx), 0);
        assert_eq!(ctx.definition(&Name(1000)), definition);
        let formal = ctx.var(Var::Free(99));
        let recursive = ctx.reference(Name(0), vec![formal]);
        let cons = record_cons(&mut ctx, formal, recursive);
        let body = ctx.union(&empty, &cons);
        ctx.define(Name(0), vec![Var::Free(99)], body);
        let full_list = ctx.reference(Name(0), vec![element]);
        for choice in [ctx.bottom(), ctx.top(), empty] {
            let mut instantiate = Substitution::new();
            instantiate.bind(parameter.clone(), choice);
            let specialized = ctx.compose(solution.substitution(), &instantiate);
            assert!(satisfies(&mut ctx, &inputs, &specialized));
            let result = ctx.substitute(&specialized, &alpha);
            let expected = if choice == ctx.bottom() {
                ctx.bottom()
            } else if choice == empty {
                empty
            } else {
                full_list
            };
            assert!(equal(&mut ctx, result, expected));
        }
        assert_eq!(ctx.definition(&Name(1000)), definition);
    }

    #[test]
    fn record_tallying_saturates_shared_fields_and_respects_presence_and_protection() {
        let (mut ctx, _, _) = context();
        let alpha = ctx.var(Var::Bound(0));
        let fixed = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);
        let str_ = ctx.basic(Basic::Str);
        let universe = ctx.union(&int, &str_);
        let actual = ctx.record(
            [
                ("x", FieldType::required(int)),
                ("y", FieldType::required(str_)),
            ],
            RecordOpenness::Closed,
        );
        let target = ctx.record(
            [
                ("x", FieldType::required(alpha)),
                ("y", FieldType::required(alpha)),
            ],
            RecordOpenness::Open,
        );
        let inputs = [c(actual, target), c(alpha, universe)];
        let mut cursor = ctx.tally(&inputs, &[]);
        let mut count = 0;
        while let Some(solution) = cursor.next(&mut ctx) {
            count += 1;
            assert!(count <= 16);
            assert!(satisfies(&mut ctx, &inputs, solution.substitution()));
            let solved = ctx.substitute(solution.substitution(), &alpha);
            assert!(equal(&mut ctx, solved, universe));
        }
        assert!(count > 0);
        assert!(
            ctx.tally(&inputs, &[Var::Bound(0)])
                .next(&mut ctx)
                .is_none()
        );
        let optional = ctx.record([("x", FieldType::optional(alpha))], RecordOpenness::Closed);
        let required = ctx.record(
            [("x", FieldType::required(ctx.top()))],
            RecordOpenness::Open,
        );
        assert!(
            ctx.tally(&[c(optional, required)], &[])
                .next(&mut ctx)
                .is_none()
        );
        let target = ctx.record([("x", FieldType::required(fixed))], RecordOpenness::Closed);
        let source = ctx.record([("x", FieldType::required(alpha))], RecordOpenness::Closed);
        let inputs = [c(source, target), c(int, alpha)];
        assert!(ctx.tally(&inputs, &[Var::Free(0)]).next(&mut ctx).is_none());
    }

    #[test]
    fn record_saturation_backtracks_with_recursive_consistency_consequences() {
        let (mut ctx, _, _) = context();
        let unknown = ctx.var(Var::Bound(0));
        let alpha = ctx.var(Var::Free(0));
        let beta = ctx.var(Var::Bound(1));
        let p = ctx.var(Var::Free(99));
        let recursive = ctx.reference(Name(0), vec![p]);
        let next = ctx.record(
            [("next", FieldType::required(recursive))],
            RecordOpenness::Closed,
        );
        let body = ctx.union(&p, &next);
        ctx.define(Name(0), vec![Var::Free(99)], body);
        let recursive_beta = ctx.reference(Name(0), vec![beta]);
        let lower = ctx.record(
            [
                ("x", FieldType::required(alpha)),
                ("y", FieldType::required(recursive_beta)),
            ],
            RecordOpenness::Open,
        );
        let int = ctx.basic(Basic::Int);
        let inputs = [c(lower, unknown), c(unknown, ctx.bottom()), c(int, alpha)];
        let mut cursor = ctx.tally(&inputs, &[]);
        let mut count = 0;
        loop {
            let result = match cursor.poll_next(&mut ctx, &mut 16_384) {
                Poll::Ready(result) => result,
                Poll::Pending => {
                    panic!("recursive record consistency exceeded its continuation budget")
                }
            };
            let Some(solution) = result else {
                break;
            };
            count += 1;
            assert!(count <= 8);
            assert!(satisfies(&mut ctx, &inputs, solution.substitution()));
            let bottom = ctx.bottom();
            let actual = ctx.substitute(solution.substitution(), &beta);
            assert!(equal(&mut ctx, actual, bottom));
            let actual = ctx.substitute(solution.substitution(), &unknown);
            assert!(equal(&mut ctx, actual, bottom));
        }
        assert!(count > 0);
        // The alpha-empty alternative conflicts with Int <= alpha. The other
        // alternative cannot empty the recursive base when beta is protected.
        let mut protected = ctx.tally(&inputs, &[Var::Bound(1)]);
        assert!(matches!(
            protected.poll_next(&mut ctx, &mut 16_384),
            Poll::Ready(None)
        ));
    }

    #[test]
    fn early_record_solution_does_not_enter_an_unneeded_recursive_field_alternative() {
        let (mut ctx, vars, defs) = context();
        let recursive = ctx.reference(Name(0), vec![]);
        let body = ctx.record(
            [("next", FieldType::required(recursive))],
            RecordOpenness::Closed,
        );
        ctx.define(Name(0), vec![], body);
        let unresolved = ctx.reference(Name(1), vec![]);
        let outer = ctx.record(
            [
                ("cycle", FieldType::required(recursive)),
                ("later", FieldType::required(unresolved)),
            ],
            RecordOpenness::Closed,
        );
        let inputs = [c(outer, ctx.bottom())];
        let before = nodes(&ctx);
        let mut cursor = ctx.tally(&inputs, &[]);
        assert_eq!(nodes(&ctx), before);
        assert_eq!((vars.get(), defs.get()), (0, 0));
        let solution = cursor.next(&mut ctx).unwrap();
        assert!(solution.substitution().bindings().is_empty());
        assert!(solution.parameters().is_empty());
        assert_eq!((vars.get(), defs.get()), (0, 0));
        assert!(satisfies(&mut ctx, &inputs, solution.substitution()));
        let after = (nodes(&ctx), vars.get(), defs.get());
        drop(cursor);
        assert_eq!((nodes(&ctx), vars.get(), defs.get()), after);
        assert!(ctx.definition(&Name(1)).is_none());
    }

    #[test]
    fn record_solution_families_cover_the_finite_basic_boolean_fragment() {
        for optional in [false, true] {
            let (mut ctx, _, _) = context();
            let alpha = ctx.var(Var::Bound(0));
            let beta = ctx.var(Var::Free(0));
            let int = ctx.basic(Basic::Int);
            let str_ = ctx.basic(Basic::Str);
            let union = ctx.union(&int, &str_);
            let types = [ctx.bottom(), int, str_, union];
            let field = |value_type| FieldType {
                value_type,
                may_be_absent: optional,
            };
            let subject = ctx.record(
                [("x", field(alpha)), ("y", field(beta))],
                RecordOpenness::Closed,
            );
            let first = ctx.record(
                [("x", field(int)), ("y", field(int))],
                RecordOpenness::Closed,
            );
            let second = ctx.record(
                [("x", field(str_)), ("y", field(str_))],
                RecordOpenness::Closed,
            );
            let diagonal = ctx.union(&first, &second);
            let inputs = [c(subject, diagonal), c(alpha, union), c(beta, union)];
            let mut cursor = ctx.tally(&inputs, &[]);
            let mut covered = [[false; 4]; 4];
            let mut count = 0;
            loop {
                let solution = match cursor.poll_next(&mut ctx, &mut 50_000) {
                    Poll::Ready(solution) => solution,
                    Poll::Pending => {
                        panic!("finite record fixture exceeded its continuation budget")
                    }
                };
                let Some(solution) = solution else {
                    break;
                };
                count += 1;
                assert!(count <= 64);
                assert!(solution.parameters().len() <= 2);
                assert!(satisfies(&mut ctx, &inputs, solution.substitution()));
                let solved_a = ctx.substitute(solution.substitution(), &alpha);
                let solved_b = ctx.substitute(solution.substitution(), &beta);
                // Exhaust the Boolean algebra of these two basic types, not
                // arbitrary parameter choices that split a basic type further.
                for assignment in 0..4usize.pow(solution.parameters().len() as u32) {
                    let mut instantiate = Substitution::new();
                    let mut assignment = assignment;
                    for parameter in solution.parameters() {
                        instantiate.bind(parameter.clone(), types[assignment % 4]);
                        assignment /= 4;
                    }
                    let a = ctx.substitute(&instantiate, &solved_a);
                    let b = ctx.substitute(&instantiate, &solved_b);
                    let i = types.iter().position(|ty| equal(&mut ctx, a, *ty)).unwrap();
                    let j = types.iter().position(|ty| equal(&mut ctx, b, *ty)).unwrap();
                    covered[i][j] = true;
                }
            }
            assert!(count > 0);
            for (a, row) in covered.iter().enumerate() {
                for (b, &found) in row.iter().enumerate() {
                    // Independent finite-set oracle: membership fails exactly
                    // when a record can have an Int/Str or Str/Int cross pair.
                    let expected = !(a & 1 != 0 && b & 2 != 0 || a & 2 != 0 && b & 1 != 0);
                    assert_eq!(found, expected, "optional={optional} a={a} b={b}");
                }
            }
        }
    }

    #[test]
    fn empty_unconditional_and_contradictory_inputs() {
        let (mut context, vars, defs) = context();
        let int = context.basic(Basic::Int);
        let top = context.top();
        let bottom = context.bottom();
        for inputs in [
            vec![],
            vec![c(int, top)],
            vec![c(bottom, int)],
            vec![c(int, int)],
        ] {
            let mut cursor = context.tally(&inputs, &[]);
            let solution = cursor.next(&mut context).unwrap();
            assert!(solution.substitution().bindings().is_empty());
            assert!(solution.parameters().is_empty());
            for _ in 0..3 {
                assert!(cursor.next(&mut context).is_none());
            }
            let mut zero = 0;
            assert!(matches!(
                cursor.poll_next(&mut context, &mut zero),
                Poll::Ready(None)
            ));
        }
        assert!(
            context
                .tally(&[c(int, bottom)], &[])
                .next(&mut context)
                .is_none()
        );
        assert_eq!((vars.get(), defs.get()), (0, 0));
    }

    #[test]
    fn protection_is_query_local_and_independent_of_free_status() {
        let (mut context, _, _) = context();
        let unknown = context.var(Var::Bound(0));
        let fixed = context.var(Var::Free(0));
        let int = context.basic(Basic::Int);
        let inputs = [c(int, unknown)];
        assert!(
            context
                .tally(&inputs, &[Var::Bound(0)])
                .next(&mut context)
                .is_none()
        );
        let solution = context
            .tally(&inputs, &[Var::Free(99)])
            .next(&mut context)
            .unwrap();
        assert!(
            solution
                .substitution()
                .bindings()
                .iter()
                .any(|(var, _)| *var == Var::Bound(0))
        );
        assert!(satisfies(&mut context, &inputs, solution.substitution()));
        let lower = context.intersect(&fixed, &int);
        let inputs = [c(lower, unknown), c(unknown, fixed)];
        let solution = context
            .tally(&inputs, &[Var::Free(0)])
            .next(&mut context)
            .unwrap();
        assert!(satisfies(&mut context, &inputs, solution.substitution()));
        assert_eq!(context.substitute(solution.substitution(), &fixed), fixed);
        assert!(
            solution
                .substitution()
                .bindings()
                .iter()
                .all(|(var, _)| *var != Var::Free(0))
        );
        assert!(
            context
                .tally(&[c(int, unknown), c(unknown, fixed)], &[Var::Free(0)])
                .next(&mut context)
                .is_none()
        );
    }

    #[test]
    fn construction_and_unpulled_drop_are_lazy_and_own_their_inputs() {
        let (mut context, vars, defs) = context();
        let a = context.var(Var::Bound(0));
        let unresolved = context.reference(Name(0), vec![a]);
        let arms: Vec<_> = (1..=256).map(|i| context.var(Var::Bound(i))).collect();
        let union = arms
            .iter()
            .rev()
            .fold(unresolved, |ty, arm| context.union(arm, &ty));
        let before = nodes(&context);
        let cursor = {
            let inputs = vec![c(union, context.bottom())];
            let protected = vec![Var::Bound(1)];
            context.tally(&inputs, &protected)
        };
        assert_eq!(nodes(&context), before);
        assert_eq!((vars.get(), defs.get()), (0, 0));
        drop(cursor);
        assert_eq!(nodes(&context), before);
        assert!(context.definition(&Name(0)).is_none());
        assert_eq!((vars.get(), defs.get()), (0, 0));
    }

    #[test]
    fn early_stop_does_not_visit_a_later_undefined_component_or_allocate_its_solution() {
        let (mut context, vars, defs) = context();
        let a = context.var(Var::Bound(0));
        let unresolved = context.reference(Name(0), vec![]);
        let pair = context.product(&a, &unresolved);
        let mut cursor = context.tally(&[c(pair, context.bottom())], &[]);
        let solution = cursor.next(&mut context).unwrap();
        assert_eq!((vars.get(), defs.get()), (1, 0));
        assert_eq!(solution.substitution().bindings().len(), 1);
        let actual = context.substitute(solution.substitution(), &a);
        let bottom = context.bottom();
        assert!(equal(&mut context, actual, bottom));
        let before = (nodes(&context), vars.get(), defs.get());
        drop(cursor);
        assert_eq!((nodes(&context), vars.get(), defs.get()), before);
        assert!(context.definition(&Name(0)).is_none());
    }

    #[test]
    #[should_panic(expected = "reference to an undefined definition")]
    fn later_undefined_component_is_reached_only_on_the_next_pull() {
        let (mut context, _, _) = context();
        let a = context.var(Var::Bound(0));
        let unresolved = context.reference(Name(0), vec![]);
        let pair = context.product(&a, &unresolved);
        let mut cursor = context.tally(&[c(pair, context.bottom())], &[]);
        assert!(cursor.next(&mut context).is_some());
        cursor.next(&mut context);
    }

    #[test]
    fn alternatives_and_cursors_have_independent_fresh_parameters() {
        let (mut context, vars, defs) = context();
        let a = context.var(Var::Bound(0));
        let b = context.var(Var::Free(0));
        let pair = context.product(&a, &b);
        let inputs = [c(pair, context.bottom())];
        let mut cursor = context.tally(&inputs, &[]);
        let mut other = context.tally(&inputs, &[]);
        let first = cursor.next(&mut context).unwrap();
        assert_eq!((vars.get(), defs.get()), (1, 0));
        let first_bindings = first.substitution().bindings().to_vec();
        let parallel = other.next(&mut context).unwrap();
        let second = cursor.next(&mut context).unwrap();
        assert_eq!((vars.get(), defs.get()), (3, 0));
        for (i, solution) in [&first, &parallel, &second].iter().enumerate() {
            assert_eq!(solution.parameters().len(), 1);
            assert_eq!(solution.parameters()[0], Var::Bound(1000 + i as u32));
            assert!(satisfies(&mut context, &inputs, solution.substitution()));
        }
        assert_ne!(
            first.substitution().bindings()[0].0,
            second.substitution().bindings()[0].0
        );
        assert_eq!(first.substitution().bindings(), first_bindings);
        assert!(cursor.next(&mut context).is_none());
        let (substitution, parameters) = second.into_parts();
        assert_eq!(parameters, vec![Var::Bound(1002)]);
        assert!(satisfies(&mut context, &inputs, &substitution));
    }

    #[test]
    fn one_step_polling_preserves_all_alternatives_and_distinguishes_exhaustion() {
        let (mut context, vars, defs) = context();
        let a = context.var(Var::Bound(0));
        let b = context.var(Var::Free(0));
        let pair = context.product(&a, &b);
        let inputs = [c(pair, context.bottom())];
        let mut cursor = context.tally(&inputs, &[]);
        let before = nodes(&context);
        let mut zero = 0;
        assert!(cursor.poll_next(&mut context, &mut zero).is_pending());
        assert_eq!(nodes(&context), before);
        assert_eq!((vars.get(), defs.get()), (0, 0));
        let mut solutions = Vec::new();
        let mut suspensions = 0;
        for _ in 0..1000 {
            let mut one = 1;
            match cursor.poll_next(&mut context, &mut one) {
                Poll::Pending => {
                    suspensions += 1;
                    assert_eq!(vars.get(), solutions.len() as u32);
                    assert_eq!(defs.get(), 0);
                }
                Poll::Ready(Some(solution)) => solutions.push(solution),
                Poll::Ready(None) => break,
            }
        }
        assert!(suspensions > 0);
        assert_eq!(solutions.len(), 2);
        assert!(matches!(
            cursor.poll_next(&mut context, &mut zero),
            Poll::Ready(None)
        ));
        for solution in solutions {
            assert!(satisfies(&mut context, &inputs, solution.substitution()));
        }
        assert!(cursor.next(&mut context).is_none());
    }

    #[test]
    fn recursive_list_is_generated_without_an_input_definition_and_survives_cursor_drop() {
        let (mut context, _, defs) = context();
        let a = context.var(Var::Bound(0));
        let int = context.basic(Basic::Int);
        let nil = context.basic(Basic::Bool);
        let pair = context.product(&int, &a);
        let body = context.union(&nil, &pair);
        let inputs = [c(body, a), c(a, body)];
        let mut cursor = context.tally(&inputs, &[]);
        let solution = cursor.next(&mut context).unwrap();
        assert_eq!(defs.get(), 1);
        drop(cursor);
        assert!(satisfies(&mut context, &inputs, solution.substitution()));
        let actual = context.substitute(solution.substitution(), &a);
        assert!(!context.all_vars(&actual).contains(&Var::Bound(0)));
        let expected = context.reference(Name(0), vec![]);
        let expected_pair = context.product(&int, &expected);
        let expected_body = context.union(&nil, &expected_pair);
        context.define(Name(0), vec![], expected_body);
        assert!(equal(&mut context, actual, expected));
        drop(solution);
        assert!(equal(&mut context, actual, expected));
    }

    #[test]
    fn generated_definition_parameters_can_be_instantiated_later_without_changing_bodies() {
        let (mut context, _, defs) = context();
        let a = context.var(Var::Bound(0));
        let element = context.var(Var::Free(0));
        let nil = context.basic(Basic::Bool);
        let pair = context.product(&element, &a);
        let upper = context.union(&nil, &pair);
        let inputs = [c(a, upper)];
        let mut cursor = context.tally(&inputs, &[Var::Free(0)]);
        let solution = cursor.next(&mut context).unwrap();
        assert_eq!(defs.get(), 1);
        assert_eq!(solution.parameters().len(), 1);
        let definition = context.definition(&Name(1000)).unwrap();
        assert!(definition.0.contains(&Var::Free(0)));
        assert!(definition.0.contains(&solution.parameters()[0]));
        drop(cursor);
        assert!(satisfies(&mut context, &inputs, solution.substitution()));
        let actual = context.substitute(solution.substitution(), &a);
        let int = context.basic(Basic::Int);
        let mut instantiate = Substitution::new();
        instantiate.bind(Var::Free(0), int);
        instantiate.bind(solution.parameters()[0].clone(), context.top());
        let specialized = context.substitute(&instantiate, &actual);
        let expected = context.reference(Name(0), vec![]);
        let pair = context.product(&int, &expected);
        let body = context.union(&nil, &pair);
        context.define(Name(0), vec![], body);
        assert!(equal(&mut context, specialized, expected));
        instantiate.bind(solution.parameters()[0].clone(), context.bottom());
        let empty = context.substitute(&instantiate, &actual);
        let bottom = context.bottom();
        assert!(equal(&mut context, empty, bottom));
        assert_eq!(context.definition(&Name(1000)), Some(definition));
    }

    #[test]
    fn finite_basic_solution_families_are_sound_and_exhaustively_complete() {
        let (mut context, _, _) = context();
        let a = context.var(Var::Bound(0));
        let b = context.var(Var::Free(0));
        let basics = [Basic::Int, Basic::Str, Basic::Bool].map(|tag| context.basic(tag));
        let types: Vec<_> = (0..8)
            .map(|mask| {
                basics
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask & (1 << i) != 0)
                    .fold(context.bottom(), |ty, (_, basic)| context.union(&ty, basic))
            })
            .collect();
        let product = context.product(&a, &b);
        let cases = [
            vec![c(a, b), c(b, types[5])],
            vec![c(types[1], a), c(a, b), c(b, types[7])],
            vec![c(product, context.bottom()), c(a, types[7]), c(b, types[7])],
            vec![c(types[1], a), c(a, types[2]), c(b, types[7])],
        ];
        for (inputs, mode) in cases
            .iter()
            .flat_map(|inputs| (0..4).map(move |mode| (inputs, mode)))
        {
            let mut covered = [[false; 8]; 8];
            let mut cursor = context.tally(inputs, &[]);
            while let Some(mut solution) = cursor.next(&mut context) {
                assert!(satisfies(&mut context, inputs, solution.substitution()));
                assert_eq!(solution.parameters().len(), 2);
                if mode != 0 {
                    let before = solution.substitution().bindings().to_vec();
                    if mode & 2 != 0 {
                        solution.simplify_replacements(&mut context);
                    }
                    if mode & 1 != 0 {
                        solution.cleanup_parameters(&mut context);
                    }
                    for ((variable, original), (after_variable, after)) in
                        before.iter().zip(solution.substitution().bindings())
                    {
                        assert_eq!(variable, after_variable);
                        assert!(equal(&mut context, *original, *after));
                    }
                    assert!(satisfies(&mut context, inputs, solution.substitution()));
                }
                let solved_a = context.substitute(solution.substitution(), &a);
                let solved_b = context.substitute(solution.substitution(), &b);
                for p in &types {
                    for q in &types {
                        let mut instantiate = Substitution::new();
                        for (parameter, ty) in solution.parameters().iter().zip([p, q]) {
                            instantiate.bind(parameter.clone(), *ty);
                        }
                        let actual_a = context.substitute(&instantiate, &solved_a);
                        let actual_b = context.substitute(&instantiate, &solved_b);
                        let i = types
                            .iter()
                            .position(|ty| equal(&mut context, actual_a, *ty))
                            .unwrap();
                        let j = types
                            .iter()
                            .position(|ty| equal(&mut context, actual_b, *ty))
                            .unwrap();
                        covered[i][j] = true;
                        let mut witness = Substitution::new();
                        witness.bind(Var::Bound(0), actual_a);
                        witness.bind(Var::Free(0), actual_b);
                        assert!(satisfies(&mut context, inputs, &witness));
                    }
                }
            }
            for (i, row) in covered.iter().enumerate() {
                for (j, covered) in row.iter().enumerate() {
                    let mut witness = Substitution::new();
                    witness.bind(Var::Bound(0), types[i]);
                    witness.bind(Var::Free(0), types[j]);
                    assert_eq!(*covered, satisfies(&mut context, inputs, &witness));
                }
            }
        }
    }

    #[test]
    fn fixed_intervals_keep_unused_parameters_and_omit_unconstrained_inputs() {
        let (mut context, vars, defs) = context();
        let a = context.var(Var::Bound(0));
        let b = context.var(Var::Free(0));
        let int = context.basic(Basic::Int);
        let inputs = [c(int, a), c(a, int), c(b, b)];
        let solution = context.tally(&inputs, &[]).next(&mut context).unwrap();
        assert_eq!((vars.get(), defs.get()), (1, 0));
        assert_eq!(solution.parameters(), &[Var::Bound(1000)]);
        assert_eq!(solution.substitution().bindings().len(), 1);
        let actual = context.substitute(solution.substitution(), &a);
        assert!(equal(&mut context, actual, int));
        assert!(context.all_vars(&actual).is_empty());
        assert_eq!(context.substitute(solution.substitution(), &b), b);
        assert!(satisfies(&mut context, &inputs, solution.substitution()));
    }

    #[test]
    fn saturation_backtracks_and_obeys_arrow_variance_before_extracting_solutions() {
        let (mut context, _, _) = context();
        let a = context.var(Var::Bound(0));
        let b = context.var(Var::Free(0));
        let g = context.var(Var::Free(1));
        let int = context.basic(Basic::Int);
        let bool_ = context.basic(Basic::Bool);
        let pair = context.product(&b, &g);
        let inputs = [c(pair, a), c(a, context.bottom()), c(int, b)];
        let mut cursor = context.tally(&inputs, &[]);
        let solution = cursor.next(&mut context).unwrap();
        assert!(satisfies(&mut context, &inputs, solution.substitution()));
        let actual = context.substitute(solution.substitution(), &g);
        let bottom = context.bottom();
        assert!(equal(&mut context, actual, bottom));
        assert!(cursor.next(&mut context).is_none());
        let function = context.arrow(&b, &int);
        let expected = context.arrow(&bool_, &context.top());
        // Matching the domain requires Bool <= b, not b <= Bool.
        let inputs = [c(function, a), c(a, expected), c(b, int)];
        assert!(context.tally(&inputs, &[]).next(&mut context).is_none());
        let inputs = [inputs[0], inputs[1], c(bool_, b)];
        let mut cursor = context.tally(&inputs, &[]);
        let mut count = 0;
        while let Some(solution) = cursor.next(&mut context) {
            count += 1;
            assert!(satisfies(&mut context, &inputs, solution.substitution()));
        }
        assert!(count > 0);
    }

    #[test]
    fn pending_recursive_search_allocates_sources_only_when_a_branch_is_ready() {
        let (mut context, vars, defs) = context();
        let a = context.var(Var::Bound(0));
        let int = context.basic(Basic::Int);
        let nil = context.basic(Basic::Bool);
        let pair = context.product(&int, &a);
        let body = context.union(&nil, &pair);
        let inputs = [c(body, a), c(a, body)];
        let mut cursor = context.tally(&inputs, &[]);
        let mut result = None;
        for _ in 0..1000 {
            let mut one = 1;
            match cursor.poll_next(&mut context, &mut one) {
                Poll::Pending => assert_eq!((vars.get(), defs.get()), (0, 0)),
                Poll::Ready(solution) => {
                    result = solution;
                    break;
                }
            }
        }
        let solution = result.expect("one-step pulls must reach the recursive solution");
        assert_eq!((vars.get(), defs.get()), (1, 1));
        assert!(satisfies(&mut context, &inputs, solution.substitution()));
    }

    #[test]
    fn cleanup_handles_empty_solutions_and_erased_parameters_idempotently() {
        let (mut context, vars, defs) = context();
        let mut empty = context.tally(&[], &[]).next(&mut context).unwrap();
        let before = nodes(&context);
        assert_eq!(empty.cleanup_parameters(&mut context), 0);
        assert_eq!(nodes(&context), before);
        assert_eq!((vars.get(), defs.get()), (0, 0));

        let a = context.var(Var::Bound(0));
        let int = context.basic(Basic::Int);
        let inputs = [c(int, a), c(a, int)];
        let mut solution = context.tally(&inputs, &[]).next(&mut context).unwrap();
        assert_eq!(solution.parameters().len(), 1);
        let bindings = solution.substitution().bindings().to_vec();
        let before = (nodes(&context), vars.get(), defs.get());
        assert_eq!(solution.cleanup_parameters(&mut context), 1);
        assert!(solution.parameters().is_empty());
        assert_eq!(solution.substitution().bindings(), bindings);
        assert_eq!(solution.cleanup_parameters(&mut context), 0);
        assert_eq!((nodes(&context), vars.get(), defs.get()), before);
        assert!(satisfies(&mut context, &inputs, solution.substitution()));
    }

    #[test]
    fn cleanup_removes_semantic_occurrences_but_preserves_other_input_variables() {
        let (mut context, _, _) = context();
        let parameters = [context.fresh_var(), context.fresh_var()];
        let first = context.var(parameters[0].clone());
        let second = context.var(parameters[1].clone());
        let fixed = context.var(Var::Free(0));
        let unconstrained = context.var(Var::Bound(99));
        let base = context.union(&fixed, &unconstrained);
        let bottom = context.bottom();
        let first_empty = context.product(&first, &bottom);
        let second_empty = context.product(&second, &bottom);
        let empty = context.union(&first_empty, &second_empty);
        let original = context.union(&base, &empty);
        assert!(
            parameters
                .iter()
                .all(|parameter| context.all_vars(&original).contains(parameter))
        );
        let mut substitution = Substitution::new();
        substitution.bind(Var::Bound(0), original);
        let mut solution = TallySolution {
            substitution,
            parameters: parameters.to_vec(),
        };
        assert_eq!(solution.cleanup_parameters(&mut context), 2);
        assert!(solution.parameters().is_empty());
        let bindings = solution.substitution().bindings();
        assert_eq!(bindings.len(), 1);
        assert_eq!(bindings[0].0, Var::Bound(0));
        let cleaned = bindings[0].1;
        assert!(equal(&mut context, original, cleaned));
        let remaining = context.all_vars(&cleaned);
        assert!(
            parameters
                .iter()
                .all(|parameter| !remaining.contains(parameter))
        );
        assert!(remaining.contains(&Var::Free(0)));
        assert!(remaining.contains(&Var::Bound(99)));
        assert_eq!(context.substitute(solution.substitution(), &fixed), fixed);
        assert_eq!(
            context.substitute(solution.substitution(), &unconstrained),
            unconstrained
        );
        assert_eq!(solution.cleanup_parameters(&mut context), 0);
    }

    #[test]
    fn cleanup_keeps_non_free_negative_parameters_relevant_only_in_a_later_binding() {
        let (mut context, _, _) = context();
        let parameters = vec![
            context.fresh_var(),
            context.fresh_var(),
            context.fresh_var(),
        ];
        let complement_parameter = context.var(parameters[1].clone());
        let domain_parameter = context.var(parameters[2].clone());
        let not_parameter = context.not(&complement_parameter);
        let int = context.basic(Basic::Int);
        let arrow = context.arrow(&domain_parameter, &int);
        let pair = context.product(&not_parameter, &arrow);
        let mut substitution = Substitution::new();
        substitution.bind(Var::Bound(0), int);
        substitution.bind(Var::Bound(1), pair);
        let bindings = substitution.bindings().to_vec();
        let expected = parameters[1..].to_vec();
        let mut solution = TallySolution {
            substitution,
            parameters,
        };
        assert_eq!(solution.cleanup_parameters(&mut context), 1);
        assert_eq!(solution.parameters(), expected);
        assert_eq!(solution.substitution().bindings(), bindings);
        assert_eq!(solution.cleanup_parameters(&mut context), 0);
    }

    #[test]
    fn cleanup_rewrites_generated_recursive_arguments_without_changing_definitions() {
        let (mut context, _, defs) = context();
        let a = context.var(Var::Bound(0));
        let int = context.basic(Basic::Int);
        let nil = context.basic(Basic::Bool);
        let pair = context.product(&int, &a);
        let body = context.union(&nil, &pair);
        // Equivalent but structurally distinct bounds leave a fresh parameter
        // syntactically present in the generated definition's arguments.
        let str_ = context.basic(Basic::Str);
        let impossible = context.intersect(&int, &str_);
        let upper = context.union(&body, &impossible);
        let inputs = [c(body, a), c(a, upper)];
        let mut cursor = context.tally(&inputs, &[]);
        let mut solution = cursor.next(&mut context).unwrap();
        drop(cursor);
        let definition = context.definition(&Name(1000)).unwrap();
        let parameters = solution.parameters().to_vec();
        assert_eq!(parameters.len(), 1);
        let original = context.substitute(solution.substitution(), &a);
        assert!(context.all_vars(&original).contains(&parameters[0]));
        assert_eq!(solution.cleanup_parameters(&mut context), 1);
        assert!(solution.parameters().is_empty());
        let cleaned = context.substitute(solution.substitution(), &a);
        assert!(context.all_vars(&cleaned).is_empty());
        assert!(equal(&mut context, original, cleaned));
        assert!(satisfies(&mut context, &inputs, solution.substitution()));
        assert_eq!(context.definition(&Name(1000)), Some(definition));
        assert_eq!(defs.get(), 1);
        assert_eq!(solution.cleanup_parameters(&mut context), 0);
    }

    #[test]
    fn cleanup_retains_meaningful_generated_recursive_parameters() {
        let (mut context, _, defs) = context();
        let a = context.var(Var::Bound(0));
        let element = context.var(Var::Free(0));
        let nil = context.basic(Basic::Bool);
        let pair = context.product(&element, &a);
        let upper = context.union(&nil, &pair);
        let inputs = [c(a, upper)];
        let mut solution = context
            .tally(&inputs, &[Var::Free(0)])
            .next(&mut context)
            .unwrap();
        let definition = context.definition(&Name(1000)).unwrap();
        let parameters = solution.parameters().to_vec();
        let bindings = solution.substitution().bindings().to_vec();
        assert_eq!(parameters.len(), 1);
        assert_eq!(solution.cleanup_parameters(&mut context), 0);
        assert_eq!(solution.parameters(), parameters);
        assert_eq!(solution.substitution().bindings(), bindings);
        assert_eq!(
            context.substitute(solution.substitution(), &element),
            element
        );
        assert_eq!(context.definition(&Name(1000)), Some(definition));
        assert_eq!(defs.get(), 1);
        assert!(satisfies(&mut context, &inputs, solution.substitution()));
    }

    #[test]
    fn cleanup_does_not_advance_the_cursor_or_change_later_raw_results() {
        let (mut context, vars, defs) = context();
        let a = context.var(Var::Bound(0));
        let b = context.var(Var::Free(0));
        let pair = context.product(&a, &b);
        let inputs = [c(pair, context.bottom())];
        let mut cursor = context.tally(&inputs, &[]);
        let mut first = cursor.next(&mut context).unwrap();
        assert_eq!(first.parameters(), &[Var::Bound(1000)]);
        assert_eq!(first.cleanup_parameters(&mut context), 1);
        assert_eq!((vars.get(), defs.get()), (1, 0));
        let mut second = cursor.next(&mut context).unwrap();
        assert_eq!(second.parameters(), &[Var::Bound(1001)]);
        assert_eq!(second.cleanup_parameters(&mut context), 1);
        assert_eq!((vars.get(), defs.get()), (2, 0));
        assert!(cursor.next(&mut context).is_none());
        for solution in [first, second] {
            assert!(satisfies(&mut context, &inputs, solution.substitution()));
        }
    }

    #[test]
    fn cleanup_of_an_early_result_leaves_a_later_undefined_component_unvisited() {
        let (mut context, vars, defs) = context();
        let a = context.var(Var::Bound(0));
        let unresolved = context.reference(Name(0), vec![]);
        let pair = context.product(&a, &unresolved);
        let mut cursor = context.tally(&[c(pair, context.bottom())], &[]);
        let mut solution = cursor.next(&mut context).unwrap();
        assert_eq!(solution.cleanup_parameters(&mut context), 1);
        assert_eq!((vars.get(), defs.get()), (1, 0));
        assert!(context.definition(&Name(0)).is_none());
        drop(cursor);
    }

    #[test]
    fn simplification_preserves_domains_parameters_and_unconstrained_variables() {
        let (mut context, _, defs) = context();
        let parameter = context.fresh_var();
        let p = context.var(parameter.clone());
        let fixed = context.var(Var::Free(0));
        let unconstrained = context.var(Var::Bound(99));
        let int = context.basic(Basic::Int);
        let base = context.union(&int, &fixed);
        let empty = context.product(&p, &context.bottom());
        let replacement = context.union(&base, &empty);
        let mut substitution = Substitution::new();
        substitution.bind(Var::Bound(0), replacement);
        substitution.bind(Var::Bound(1), replacement);
        let mut solution = TallySolution {
            substitution,
            parameters: vec![parameter.clone()],
        };
        solution.simplify_replacements(&mut context);
        assert_eq!(solution.parameters(), &[parameter]);
        let bindings = solution.substitution().bindings();
        assert_eq!(bindings.len(), 2);
        assert_eq!(bindings[0].0, Var::Bound(0));
        assert_eq!(bindings[1].0, Var::Bound(1));
        assert_eq!(bindings[0].1, bindings[1].1);
        assert!(equal(&mut context, bindings[0].1, replacement));
        assert!(equal(&mut context, bindings[0].1, base));
        assert!(
            !context
                .all_vars(&bindings[0].1)
                .contains(&solution.parameters()[0])
        );
        assert_eq!(context.substitute(solution.substitution(), &fixed), fixed);
        assert_eq!(
            context.substitute(solution.substitution(), &unconstrained),
            unconstrained
        );
        assert_eq!(solution.cleanup_parameters(&mut context), 1);
        assert_eq!(defs.get(), 0);
    }

    #[test]
    fn record_solution_postprocessing_preserves_shared_bindings_and_exact_exclusions() {
        let (mut ctx, _, defs) = context();
        let parameter = ctx.fresh_var();
        let irrelevant = ctx.fresh_var();
        let p = ctx.var(parameter.clone());
        let q = ctx.var(irrelevant.clone());
        let int = ctx.basic(Basic::Int);
        let dead = ctx.product(&q, &ctx.bottom());
        let value = ctx.union(&p, &dead);
        let open = ctx.record([], RecordOpenness::Open);
        let empty = ctx.record([], RecordOpenness::Closed);
        let nonempty = ctx.diff(&open, &empty);
        let body = ctx.record(
            [("recursive", FieldType::optional(p))],
            RecordOpenness::Closed,
        );
        ctx.define(Name(0), vec![parameter.clone()], body);
        let reference = ctx.reference(Name(0), vec![value]);
        let replacement = ctx.record(
            [
                ("value", FieldType::required(value)),
                ("absent", FieldType::optional(dead)),
                ("nested", FieldType::required(nonempty)),
                ("reference", FieldType::required(reference)),
            ],
            RecordOpenness::Closed,
        );
        let mut substitution = Substitution::new();
        substitution.bind(Var::Bound(1), replacement);
        substitution.bind(Var::Bound(0), replacement);
        let mut solution = TallySolution {
            substitution,
            parameters: vec![parameter.clone(), irrelevant.clone()],
        };
        solution.simplify_replacements(&mut ctx);
        assert_eq!(solution.parameters(), &[parameter.clone(), irrelevant]);
        let bindings = solution.substitution().bindings();
        assert_eq!(
            bindings
                .iter()
                .map(|(var, _)| var.clone())
                .collect::<Vec<_>>(),
            [Var::Bound(1), Var::Bound(0)]
        );
        assert_eq!(bindings[0].1, bindings[1].1);
        let simplified = bindings[0].1;
        assert!(equal(&mut ctx, replacement, simplified));
        let bad = ctx.record(
            [
                ("value", FieldType::required(int)),
                ("nested", FieldType::required(empty)),
                ("reference", FieldType::required(reference)),
            ],
            RecordOpenness::Closed,
        );
        assert!(!ctx.is_subtype(&bad, &simplified));
        assert_eq!(solution.cleanup_parameters(&mut ctx), 1);
        assert_eq!(solution.parameters(), std::slice::from_ref(&parameter));
        for choice in [ctx.bottom(), ctx.top(), int] {
            let mut instantiate = Substitution::new();
            instantiate.bind(parameter.clone(), choice);
            let before = ctx.substitute(&instantiate, &replacement);
            let after = ctx.substitute(&instantiate, &solution.substitution().bindings()[0].1);
            assert!(equal(&mut ctx, before, after));
        }
        assert_eq!(ctx.definition(&Name(0)), Some((vec![parameter], body)));
        assert_eq!(defs.get(), 0);
    }

    #[test]
    fn simplifying_a_generated_recursive_solution_keeps_definitions_and_parameter_metadata() {
        let (mut context, _, defs) = context();
        let a = context.var(Var::Bound(0));
        let int = context.basic(Basic::Int);
        let str_ = context.basic(Basic::Str);
        let nil = context.basic(Basic::Bool);
        let pair = context.product(&int, &a);
        let body = context.union(&nil, &pair);
        let impossible = context.intersect(&int, &str_);
        let upper = context.union(&body, &impossible);
        let inputs = [c(body, a), c(a, upper)];
        let mut solution = context.tally(&inputs, &[]).next(&mut context).unwrap();
        let definition = context.definition(&Name(1000)).unwrap();
        let parameters = solution.parameters().to_vec();
        let before = solution.substitution().bindings().to_vec();
        solution.simplify_replacements(&mut context);
        assert_eq!(solution.parameters(), parameters);
        for ((variable, old), (after_variable, new)) in
            before.iter().zip(solution.substitution().bindings())
        {
            assert_eq!(variable, after_variable);
            assert!(equal(&mut context, *old, *new));
        }
        assert!(satisfies(&mut context, &inputs, solution.substitution()));
        assert_eq!(context.definition(&Name(1000)), Some(definition.clone()));
        assert_eq!(solution.cleanup_parameters(&mut context), 1);
        assert_eq!(context.definition(&Name(1000)), Some(definition));
        assert_eq!(defs.get(), 1);
    }

    #[test]
    fn simplifying_an_empty_or_early_solution_never_pulls_cursor_alternatives() {
        let (mut context, vars, defs) = context();
        let mut empty = context.tally(&[], &[]).next(&mut context).unwrap();
        empty.simplify_replacements(&mut context);
        assert!(empty.substitution().bindings().is_empty());
        assert_eq!((nodes(&context), vars.get(), defs.get()), (0, 0, 0));

        let a = context.var(Var::Bound(0));
        let b = context.var(Var::Free(0));
        let pair = context.product(&a, &b);
        let mut cursor = context.tally(&[c(pair, context.bottom())], &[]);
        let mut first = cursor.next(&mut context).unwrap();
        first.simplify_replacements(&mut context);
        assert_eq!(first.parameters(), &[Var::Bound(1000)]);
        assert_eq!((vars.get(), defs.get()), (1, 0));
        let second = cursor.next(&mut context).unwrap();
        assert_eq!(second.parameters(), &[Var::Bound(1001)]);
        assert_eq!((vars.get(), defs.get()), (2, 0));
        assert!(cursor.next(&mut context).is_none());

        let unresolved = context.reference(Name(0), vec![]);
        let pair = context.product(&a, &unresolved);
        let mut cursor = context.tally(&[c(pair, context.bottom())], &[]);
        let mut first = cursor.next(&mut context).unwrap();
        first.simplify_replacements(&mut context);
        assert!(context.definition(&Name(0)).is_none());
        drop(cursor);
    }
}
