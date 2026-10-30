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
mod tests {
    use super::*;
    use crate::constraints::saturate::Saturator;
    use crate::constraints::{Bound, Constraint};
    use crate::poly::Substitution;
    use crate::testing::{
        Basic, Ctx, Name, Var, assert_semantically_equal, paired_variable_union, type_node_count,
    };
    use crate::types::{DefSource, VarSource};
    use std::cell::Cell;
    use std::rc::Rc;

    fn c(subtype: Dnfs, supertype: Dnfs) -> Constraint {
        Constraint { subtype, supertype }
    }

    fn saturated<T: TypeConfig>(
        context: &mut TypeContext<T>,
        registry: &VariableRegistry<T::Var>,
        bounds: &[Bound],
    ) -> MergedConstraintSet {
        Saturator::new(bounds, registry)
            .next(context)
            .expect("fixture must be solvable")
    }

    struct CountedVars(Rc<Cell<u32>>);

    impl VarSource for CountedVars {
        type Var = Var;

        fn fresh(&mut self) -> Var {
            let issued = self.0.get();
            self.0.set(issued + 1);
            Var::Bound(1000 + issued)
        }
    }

    struct NoDefs;

    impl DefSource for NoDefs {
        type DefId = Name;

        fn fresh(&mut self) -> Name {
            panic!("equation construction must not allocate definitions")
        }
    }

    struct Cfg;

    impl TypeConfig for Cfg {
        type Label = &'static str;
        type Var = Var;
        type Basic = Basic;
        type DefId = Name;
        type Vars = CountedVars;
        type Defs = NoDefs;
    }

    #[test]
    fn empty_alternative_has_no_equations_parameters_or_allocations() {
        let issued = Rc::new(Cell::new(0));
        let mut context = TypeContext::<Cfg>::new(CountedVars(issued.clone()), NoDefs);
        let registry = VariableRegistry::from_constraints(&context, &[], &[]);
        let bounds = saturated(&mut context, &registry, &[]);
        let equations = EquationSystem::from_saturated(&mut context, &registry, &bounds);
        assert!(equations.equations().is_empty());
        assert!(equations.parameters().is_empty());
        assert_eq!(issued.get(), 0);
        assert_eq!(
            context.basics.node_count()
                + context.products.node_count()
                + context.arrows.node_count()
                + context.records.node_count(),
            0
        );

        let fixed = context.var(Var::Free(0));
        let inputs = [c(fixed, context.top())];
        let registry = VariableRegistry::from_constraints(&context, &inputs, &[Var::Free(0)]);
        let bounds = Saturator::from_constraints(&inputs, &registry)
            .next(&mut context)
            .unwrap();
        let before = context.basics.node_count()
            + context.products.node_count()
            + context.arrows.node_count()
            + context.records.node_count();
        let equations = EquationSystem::from_saturated(&mut context, &registry, &bounds);
        assert!(equations.equations().is_empty());
        assert!(equations.parameters().is_empty());
        assert_eq!(issued.get(), 0);
        assert_eq!(
            context.basics.node_count()
                + context.products.node_count()
                + context.arrows.node_count()
                + context.records.node_count(),
            before
        );
    }

    #[test]
    fn one_sided_intervals_use_global_defaults_and_full_type_parameters() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let registry =
            VariableRegistry::from_constraints(&context, &[c(alpha, context.top())], &[]);
        let variable = registry.id(&Var::Free(0)).unwrap();
        let int = context.basic(Basic::Int);
        let pair = context.product(&int, &int);
        let lower = context.union(&int, &pair);
        let upper = context.not(&int);
        for bound in [
            Bound::Lower {
                variable,
                ty: lower,
            },
            Bound::Upper {
                variable,
                ty: upper,
            },
        ] {
            let bounds = saturated(&mut context, &registry, &[bound]);
            let equations = EquationSystem::from_saturated(&mut context, &registry, &bounds);
            assert_eq!(equations.equations().len(), 1);
            assert_eq!(equations.equations()[0].variable, Var::Free(0));
            let parameter = context.var(equations.parameters()[0].clone());
            let expected = match bound {
                Bound::Lower { .. } => context.union(&lower, &parameter),
                Bound::Upper { .. } => context.intersect(&parameter, &upper),
            };
            assert_semantically_equal(&mut context, &equations.equations()[0].ty, &expected);
            assert!(registry.id(&equations.parameters()[0]).is_none());
        }
    }

    #[test]
    fn equations_keep_dependencies_order_protection_and_missing_rows() {
        let issued = Rc::new(Cell::new(0));
        let mut context = TypeContext::<Cfg>::new(CountedVars(issued.clone()), NoDefs);
        // Free status does not determine protection or fresh-parameter status.
        let fixed = context.var(Var::Free(0));
        let alpha = context.var(Var::Bound(0));
        let beta = context.var(Var::Free(1));
        let unused = context.var(Var::Bound(1));
        let inputs = [
            c(fixed, context.top()),
            c(alpha, beta),
            c(unused, context.top()),
        ];
        let registry = VariableRegistry::from_constraints(&context, &inputs, &[Var::Free(0)]);
        let original_variables = registry.variables.clone();
        let a = registry.id(&Var::Bound(0)).unwrap();
        let b = registry.id(&Var::Free(1)).unwrap();
        let bounds = saturated(
            &mut context,
            &registry,
            &[
                Bound::Upper {
                    variable: b,
                    ty: fixed,
                },
                Bound::Upper {
                    variable: a,
                    ty: beta,
                },
            ],
        );
        let equations = EquationSystem::from_saturated(&mut context, &registry, &bounds);
        assert_eq!(issued.get(), 2);
        assert_eq!(
            equations.parameters(),
            &[Var::Bound(1000), Var::Bound(1001)]
        );
        assert_eq!(
            equations
                .equations()
                .iter()
                .map(|equation| equation.variable.clone())
                .collect::<Vec<_>>(),
            vec![Var::Bound(0), Var::Free(1)]
        );
        let p = context.var(Var::Bound(1000));
        let q = context.var(Var::Bound(1001));
        let expected_a = context.intersect(&p, &beta);
        let expected_b = context.intersect(&q, &fixed);
        assert_eq!(equations.equations()[0].ty, expected_a);
        assert_eq!(equations.equations()[1].ty, expected_b);
        assert_eq!(registry.variables, original_variables);
        assert_eq!(
            registry.role(registry.id(&Var::Free(0)).unwrap()),
            VariableRole::Protected
        );
        assert!(
            equations
                .parameters()
                .iter()
                .all(|parameter| registry.id(parameter).is_none())
        );
    }

    #[test]
    fn fixed_intervals_retain_fresh_parameter_metadata_after_boolean_reduction() {
        let mut context = Ctx::new_test();
        let alpha = context.var(Var::Free(0));
        let registry =
            VariableRegistry::from_constraints(&context, &[c(alpha, context.top())], &[]);
        let variable = registry.id(&Var::Free(0)).unwrap();
        for ty in [context.bottom(), context.top()] {
            let bounds = saturated(
                &mut context,
                &registry,
                &[Bound::Lower { variable, ty }, Bound::Upper { variable, ty }],
            );
            let equations = EquationSystem::from_saturated(&mut context, &registry, &bounds);
            assert_eq!(equations.equations()[0].ty, ty);
            assert_eq!(equations.parameters().len(), 1);
            assert!(
                !context
                    .all_vars(&equations.equations()[0].ty)
                    .contains(&equations.parameters()[0])
            );
        }
    }

    #[test]
    fn conversion_leaves_recursive_equations_unsolved_and_references_unopened() {
        let issued = Rc::new(Cell::new(0));
        let mut context = TypeContext::<Cfg>::new(CountedVars(issued.clone()), NoDefs);
        let alpha = context.var(Var::Free(0));
        let int = context.basic(Basic::Int);
        let recursive = context.product(&int, &alpha);
        let registry = VariableRegistry::from_constraints(&context, &[c(recursive, alpha)], &[]);
        let variable = registry.id(&Var::Free(0)).unwrap();
        let bounds = saturated(
            &mut context,
            &registry,
            &[Bound::Lower {
                variable,
                ty: recursive,
            }],
        );
        let equations = EquationSystem::from_saturated(&mut context, &registry, &bounds);
        assert!(
            context
                .all_vars(&equations.equations()[0].ty)
                .contains(&Var::Free(0))
        );

        let unresolved = context.reference(Name(0), vec![]);
        let bounds = saturated(
            &mut context,
            &registry,
            &[Bound::Upper {
                variable,
                ty: unresolved,
            }],
        );
        let equations = EquationSystem::from_saturated(&mut context, &registry, &bounds);
        let parameter = context.var(equations.parameters()[0].clone());
        assert_eq!(
            equations.equations()[0].ty,
            context.intersect(&parameter, &unresolved)
        );
        assert_eq!(issued.get(), 2);
        assert!(context.definition(&Name(0)).is_none());
    }

    #[test]
    fn converting_one_alternative_does_not_pull_or_freshen_the_others() {
        let issued = Rc::new(Cell::new(0));
        let mut context = TypeContext::<Cfg>::new(CountedVars(issued.clone()), NoDefs);
        let alpha = context.var(Var::Free(0));
        let beta = context.var(Var::Free(1));
        let pair = context.product(&alpha, &beta);
        let inputs = [c(pair, context.bottom())];
        let registry = VariableRegistry::from_constraints(&context, &inputs, &[]);
        let mut cursor = Saturator::from_constraints(&inputs, &registry);
        assert_eq!(issued.get(), 0);
        let first = cursor.next(&mut context).unwrap();
        let first_equations = EquationSystem::from_saturated(&mut context, &registry, &first);
        assert_eq!(issued.get() as usize, first.rows().len());
        let count = issued.get();
        let second = cursor.next(&mut context).unwrap();
        assert_eq!(issued.get(), count);
        let second_equations = EquationSystem::from_saturated(&mut context, &registry, &second);
        assert_ne!(
            first_equations.equations()[0].variable,
            second_equations.equations()[0].variable
        );
        assert!(
            first_equations
                .parameters()
                .iter()
                .all(|parameter| !second_equations.parameters().contains(parameter))
        );
        assert_eq!(
            issued.get() as usize,
            first.rows().len() + second.rows().len()
        );
        assert!(cursor.next(&mut context).is_none());
    }

    #[test]
    fn finite_basic_intervals_preserve_solutions_and_cover_every_in_interval_type() {
        for lower in 0u8..8 {
            for upper in 0u8..8 {
                if lower & !upper != 0 {
                    continue;
                }
                let mut context = Ctx::new_test();
                let int = context.basic(Basic::Int);
                let str_ = context.basic(Basic::Str);
                let bool_ = context.basic(Basic::Bool);
                let types: Vec<_> = (0u8..8)
                    .map(|mask| {
                        [int, str_, bool_]
                            .into_iter()
                            .enumerate()
                            .filter(|(i, _)| mask & (1 << i) != 0)
                            .fold(context.bottom(), |ty, (_, basic)| {
                                context.union(&ty, &basic)
                            })
                    })
                    .collect();
                let alpha = context.var(Var::Free(0));
                let registry =
                    VariableRegistry::from_constraints(&context, &[c(alpha, context.top())], &[]);
                let variable = registry.id(&Var::Free(0)).unwrap();
                let bounds = saturated(
                    &mut context,
                    &registry,
                    &[
                        Bound::Lower {
                            variable,
                            ty: types[lower as usize],
                        },
                        Bound::Upper {
                            variable,
                            ty: types[upper as usize],
                        },
                    ],
                );
                let equations = EquationSystem::from_saturated(&mut context, &registry, &bounds);
                let mut covered = [false; 8];
                for parameter in 0u8..8 {
                    let mut sigma = Substitution::new();
                    sigma.bind(equations.parameters()[0].clone(), types[parameter as usize]);
                    let actual = context.substitute(&sigma, &equations.equations()[0].ty);
                    let expected = (lower | parameter) & upper;
                    assert_semantically_equal(&mut context, &actual, &types[expected as usize]);
                    assert!(context.is_subtype(&types[lower as usize], &actual));
                    assert!(context.is_subtype(&actual, &types[upper as usize]));
                    covered[expected as usize] = true;
                }
                for candidate in 0u8..8 {
                    assert_eq!(
                        covered[candidate as usize],
                        lower & !candidate == 0 && candidate & !upper == 0
                    );
                }
            }
        }
    }

    fn assert_positive_paths<A: Clone>(
        context: &crate::bdd::BddContext<A>,
        root: crate::bdd::Bdd,
        count: usize,
    ) {
        let mut paths = context.paths(root);
        for _ in 0..count {
            let path = context.next_path(&mut paths).expect("missing lazy clause");
            assert!(path.negative.is_empty());
        }
        assert!(context.next_path(&mut paths).is_none());
    }

    #[test]
    fn large_lazy_bounds_keep_streamed_clauses_and_linear_allocation() {
        let mut context = Ctx::new_test();
        let size = 512;
        let (lower, protected) = paired_variable_union(&mut context, size);
        let alpha = context.var(Var::Free(0));
        let registry = VariableRegistry::from_constraints(&context, &[c(lower, alpha)], &protected);
        let variable = registry.id(&Var::Free(0)).unwrap();
        let bounds = saturated(
            &mut context,
            &registry,
            &[Bound::Lower {
                variable,
                ty: lower,
            }],
        );
        let before = type_node_count(&context);
        let equations = EquationSystem::from_saturated(&mut context, &registry, &bounds);
        assert!(type_node_count(&context) <= before + 6 * size + 16);
        let after = type_node_count(&context);
        let ty = equations.equations()[0].ty;
        assert_positive_paths(&context.basics, ty.basics, size + 1);
        assert_positive_paths(&context.products, ty.products, size + 1);
        assert_positive_paths(&context.arrows, ty.arrows, size + 1);
        assert_eq!(type_node_count(&context), after);
    }
}
