use super::*;
use crate::bdd::{Bdd, BddContext};
use crate::constraints::equations::EquationSystem;
use crate::constraints::saturate::Saturator;
use crate::constraints::{Constraint, VariableRegistry};
use crate::testing::{Basic, Name, Var};
use crate::types::{ArrowAtom, BasicAtom, DefSource, ProductAtom, RecordAtom, VarSource};
use std::cell::Cell;
use std::collections::HashSet;
use std::rc::Rc;

#[derive(Clone, Default)]
struct Sources {
    variables: Rc<Cell<u32>>,
    definitions: Rc<Cell<u32>>,
}

struct Vars(Rc<Cell<u32>>);

impl VarSource for Vars {
    type Var = Var;

    fn fresh(&mut self) -> Var {
        let i = self.0.get();
        self.0.set(i + 1);
        Var::Free(1000 + i)
    }
}

struct Defs(Rc<Cell<u32>>);

impl DefSource for Defs {
    type DefId = Name;

    fn fresh(&mut self) -> Name {
        let i = self.0.get();
        self.0.set(i + 1);
        Name(1000 + i)
    }
}

struct Cfg;

impl TypeConfig for Cfg {
    type Label = &'static str;
    type Var = Var;
    type Basic = Basic;
    type DefId = Name;
    type Vars = Vars;
    type Defs = Defs;
}

type Ctx = TypeContext<Cfg>;

fn context() -> (Ctx, Sources) {
    let sources = Sources::default();
    (
        Ctx::new(
            Vars(sources.variables.clone()),
            Defs(sources.definitions.clone()),
        ),
        sources,
    )
}

fn e(variable: Var, ty: Dnfs) -> Equation<Var> {
    Equation { variable, ty }
}

fn c(subtype: Dnfs, supertype: Dnfs) -> Constraint {
    Constraint { subtype, supertype }
}

fn value(context: &mut Ctx, solution: &Substitution<Cfg>, variable: Var) -> Dnfs {
    let ty = context.var(variable);
    context.substitute(solution, &ty)
}

fn assert_equal(context: &mut Ctx, left: Dnfs, right: Dnfs) {
    assert!(
        context.is_subtype(&left, &right),
        "left must be contained in right"
    );
    assert!(
        context.is_subtype(&right, &left),
        "right must be contained in left"
    );
}

fn atoms<A: Clone>(context: &BddContext<A>, root: Bdd) -> Vec<A> {
    let mut visited = HashSet::new();
    let mut pending = vec![root];
    let mut atoms = Vec::new();
    while let Some(node) = pending.pop() {
        if node.is_terminal() || !visited.insert(node) {
            continue;
        }
        atoms.push(context.node_atom(node).clone());
        pending.extend([context.high(node), context.lazy(node), context.low(node)]);
    }
    atoms
}

fn assert_closed(context: &Ctx, ty: Dnfs, domain: &[Var], existing: &[Name]) {
    let mut seen = Vec::new();
    let mut pending = vec![ty];
    while let Some(ty) = pending.pop() {
        assert!(
            context
                .all_vars(&ty)
                .iter()
                .all(|variable| !domain.contains(variable))
        );
        // Inspect stored branches, even if they emit no root-to-top path.
        let mut refs = Vec::new();
        for atom in atoms(&context.basics, ty.basics) {
            if let BasicAtom::Ref(name, args) = atom {
                refs.push(name);
                pending.extend(args);
            }
        }
        for atom in atoms(&context.products, ty.products) {
            match atom {
                ProductAtom::Product(a, b) => pending.extend([a, b]),
                ProductAtom::Ref(name, args) => {
                    refs.push(name);
                    pending.extend(args);
                }
                ProductAtom::Var(_) => {}
            }
        }
        for atom in atoms(&context.arrows, ty.arrows) {
            match atom {
                ArrowAtom::Arrow(a, b) => pending.extend([a, b]),
                ArrowAtom::Ref(name, args) => {
                    refs.push(name);
                    pending.extend(args);
                }
                ArrowAtom::Var(_) => {}
            }
        }
        for atom in atoms(&context.records, ty.records) {
            match atom {
                RecordAtom::Record(record) => {
                    pending.extend(record.fields.into_iter().map(|(_, field)| field.value_type))
                }
                RecordAtom::Ref(name, args) => {
                    refs.push(name);
                    pending.extend(args);
                }
                RecordAtom::Var(_) => {}
            }
        }
        for name in refs {
            if seen.contains(&name) || existing.contains(&name) {
                continue;
            }
            seen.push(name.clone());
            let (parameters, body) = context
                .definition(&name)
                .expect("generated reference must resolve");
            assert!(
                parameters
                    .iter()
                    .all(|parameter| !domain.contains(parameter))
            );
            assert!(
                context
                    .all_vars(&body)
                    .iter()
                    .all(|variable| parameters.contains(variable))
            );
            pending.push(body);
        }
    }
}

fn assert_solution(
    context: &mut Ctx,
    equations: &[Equation<Var>],
    solution: &Substitution<Cfg>,
    existing: &[Name],
) {
    let domain: Vec<_> = equations
        .iter()
        .map(|equation| equation.variable.clone())
        .collect();
    for equation in equations {
        let left = value(context, solution, equation.variable.clone());
        let right = context.substitute(solution, &equation.ty);
        assert_equal(context, left, right);
        assert_closed(context, left, &domain, existing);
        let twice = context.substitute(solution, &left);
        assert_equal(context, left, twice);
    }
}

fn ref_parts(context: &Ctx, ty: Dnfs) -> (Name, Vec<Dnfs>) {
    match context.basics.node_atom(ty.basics) {
        BasicAtom::Ref(name, args) => (name.clone(), args.clone()),
        _ => panic!("expected a generated reference"),
    }
}

#[test]
fn dependency_groups_handle_cycles_diamonds_and_deep_chains_iteratively() {
    assert!(dependency_groups(&[]).is_empty());
    let graph = vec![vec![1, 2], vec![3], vec![3], vec![], vec![5], vec![4, 1]];
    let groups = dependency_groups(&graph);
    assert!(groups.contains(&vec![4, 5]));
    for (node, children) in graph.iter().enumerate() {
        let parent = groups
            .iter()
            .position(|group| group.contains(&node))
            .unwrap();
        for child in children {
            let dependency = groups
                .iter()
                .position(|group| group.contains(child))
                .unwrap();
            assert!(dependency <= parent);
        }
    }
    let size = 20_000;
    let graph: Vec<_> = (0..size)
        .map(|i| if i + 1 < size { vec![i + 1] } else { vec![] })
        .collect();
    let groups = dependency_groups(&graph);
    assert_eq!(groups.len(), size);
    assert_eq!(groups.first(), Some(&vec![size - 1]));
    assert_eq!(groups.last(), Some(&vec![0]));
}

#[test]
fn empty_and_acyclic_systems_allocate_no_definitions_or_fresh_variables() {
    let (mut context, sources) = context();
    let solution = solve(&mut context, &[]);
    assert_eq!(context.basics.node_count(), 0);
    let untouched = context.var(Var::Bound(7));
    assert_eq!(context.substitute(&solution, &untouched), untouched);
    let int = context.basic(Basic::Int);
    let size = 256;
    let variables: Vec<_> = (0..size).map(|i| context.var(Var::Bound(i))).collect();
    let equations: Vec<_> = (0..size)
        .map(|i| {
            e(
                Var::Bound(i),
                if i + 1 < size {
                    variables[(i + 1) as usize]
                } else {
                    int
                },
            )
        })
        .collect();
    let solution = solve(&mut context, &equations);
    for equation in &equations {
        assert_eq!(
            value(&mut context, &solution, equation.variable.clone()),
            int
        );
    }
    assert_eq!(sources.variables.get(), 0);
    assert_eq!(sources.definitions.get(), 0);
}

#[test]
fn record_equation_dependencies_are_closed_structurally() {
    use crate::types::{FieldType, RecordOpenness};
    let (mut ctx, sources) = context();
    let alpha = ctx.var(Var::Free(0));
    let beta = ctx.var(Var::Free(1));
    let outside = ctx.var(Var::Bound(7));
    let body = ctx.record(
        [
            ("next", FieldType::optional(alpha)),
            ("value", FieldType::required(beta)),
        ],
        RecordOpenness::Closed,
    );
    let equations = [e(Var::Free(0), body), e(Var::Free(1), outside)];
    let solution = solve(&mut ctx, &equations);
    let result = value(&mut ctx, &solution, Var::Free(0));
    let (def, args) = ref_parts(&ctx, result);
    assert_eq!(args, vec![outside]);
    let (params, closed) = ctx.definition(&def).unwrap();
    assert_eq!(params, vec![Var::Bound(7)]);
    assert_eq!(ctx.all_vars(&closed), vec![Var::Bound(7)]);
    let expected = ctx.substitute(&solution, &body);
    assert_eq!(ctx.unfold_references(&result), expected);
    assert_eq!(sources.variables.get(), 0);
    assert_eq!(sources.definitions.get(), 1);
}

#[test]
fn acyclic_diamond_preserves_outside_variables_and_reuses_closed_lazy_types() {
    let (mut context, sources) = context();
    let b = context.var(Var::Free(1));
    let c = context.var(Var::Free(2));
    let fixed = context.var(Var::Bound(0));
    let int = context.basic(Basic::Int);
    let pair = context.product(&b, &c);
    let equations = [
        e(Var::Free(0), pair),
        e(Var::Free(1), fixed),
        e(Var::Free(2), int),
    ];
    let solution = solve(&mut context, &equations);
    let actual = value(&mut context, &solution, Var::Free(0));
    let expected = context.product(&fixed, &int);
    assert_equal(&mut context, actual, expected);
    assert_solution(&mut context, &equations, &solution, &[]);
    assert_eq!(context.substitute(&solution, &fixed), fixed);
    let atoms: Vec<_> = (0..512).map(|i| context.var(Var::Bound(100 + i))).collect();
    let large = atoms
        .iter()
        .rev()
        .fold(context.bottom(), |ty, atom| context.union(atom, &ty));
    let before = (
        context.basics.node_count(),
        context.products.node_count(),
        context.arrows.node_count(),
        context.records.node_count(),
    );
    let solution = solve(&mut context, &[e(Var::Free(0), large)]);
    assert_eq!(
        (
            context.basics.node_count(),
            context.products.node_count(),
            context.arrows.node_count(),
            context.records.node_count()
        ),
        before
    );
    assert_eq!(value(&mut context, &solution, Var::Free(0)), large);
    assert_eq!(sources.definitions.get(), 0);
    assert_eq!(sources.variables.get(), 0);
}

#[test]
fn self_recursion_creates_a_new_integer_list_definition() {
    let (mut context, sources) = context();
    let alpha = context.var(Var::Free(0));
    let int = context.basic(Basic::Int);
    let nil = context.basic(Basic::Bool);
    let pair = context.product(&int, &alpha);
    let body = context.union(&nil, &pair);
    let equations = [e(Var::Free(0), body)];
    let solution = solve(&mut context, &equations);
    assert_eq!(sources.definitions.get(), 1);
    assert_eq!(sources.variables.get(), 0);
    assert_solution(&mut context, &equations, &solution, &[]);
    let list = value(&mut context, &solution, Var::Free(0));
    assert!(context.is_subtype(&nil, &list));
    let one = context.product(&int, &nil);
    assert!(context.is_subtype(&one, &list));
    let str_ = context.basic(Basic::Str);
    assert!(!context.is_subtype(&str_, &list));
    let (id, args) = ref_parts(&context, list);
    assert!(args.is_empty());
    assert!(context.definition(&id).unwrap().0.is_empty());
}

#[test]
fn mutually_recursive_definitions_preserve_guarded_cycles_with_alias_chains() {
    let (mut context, sources) = context();
    let a = context.var(Var::Free(0));
    let b = context.var(Var::Free(1));
    let c = context.var(Var::Free(2));
    let int = context.basic(Basic::Int);
    let nil = context.basic(Basic::Bool);
    let pair = context.product(&int, &a);
    let body = context.union(&nil, &pair);
    let equations = [
        e(Var::Free(0), b),
        e(Var::Free(1), c),
        e(Var::Free(2), body),
    ];
    let solution = solve(&mut context, &equations);
    assert_eq!(sources.definitions.get(), 3);
    assert_solution(&mut context, &equations, &solution, &[]);
    let actual = context.substitute(&solution, &a);
    assert!(context.is_subtype(&nil, &actual));
}

#[test]
fn recursive_arrow_uses_both_domain_and_codomain_dependencies() {
    let (mut context, sources) = context();
    let a = context.var(Var::Free(0));
    let body = context.arrow(&a, &a);
    let equations = [e(Var::Free(0), body)];
    let solution = solve(&mut context, &equations);
    assert_eq!(sources.definitions.get(), 1);
    assert_solution(&mut context, &equations, &solution, &[]);
}

#[test]
fn recursive_groups_parameterize_protected_and_fresh_variables_without_capturing_them() {
    let (mut context, sources) = context();
    let a = context.var(Var::Free(0));
    let b = context.var(Var::Free(1));
    let protected = context.var(Var::Bound(7));
    let parameter = context.fresh_var();
    let p = context.var(parameter.clone());
    let int = context.basic(Basic::Int);
    let pair = context.product(&int, &b);
    let first = context.union(&protected, &pair);
    let second = context.arrow(&a, &p);
    let equations = [e(Var::Free(0), first), e(Var::Free(1), second)];
    let solution = solve(&mut context, &equations);
    assert_eq!(sources.variables.get(), 1);
    assert_eq!(sources.definitions.get(), 2);
    assert_solution(&mut context, &equations, &solution, &[]);
    let actual = value(&mut context, &solution, Var::Free(0));
    let (id, _) = ref_parts(&context, actual);
    let definition = context.definition(&id).unwrap();
    assert!(definition.0.contains(&Var::Bound(7)));
    assert!(definition.0.contains(&parameter));
    let bool_ = context.basic(Basic::Bool);
    let mut instantiate = Substitution::new();
    instantiate.bind(Var::Bound(7), bool_);
    instantiate.bind(parameter, int);
    let specialized = context.substitute(&instantiate, &actual);
    assert!(context.all_vars(&specialized).is_empty());
    let unfolded = context.unfold_references(&specialized);
    assert!(context.all_vars(&unfolded).is_empty());
    assert_eq!(context.definition(&id), Some(definition));
    let specialized_equations: Vec<_> = equations
        .iter()
        .map(|equation| {
            e(
                equation.variable.clone(),
                context.substitute(&instantiate, &equation.ty),
            )
        })
        .collect();
    let specialized_solution = solve(&mut context, &specialized_equations);
    let expected = value(&mut context, &specialized_solution, Var::Free(0));
    assert_equal(&mut context, specialized, expected);
}

#[test]
fn recursive_parameters_include_dependencies_imported_from_other_solved_groups() {
    let (mut context, sources) = context();
    let a = context.var(Var::Free(0));
    let b = context.var(Var::Free(1));
    let outside = context.var(Var::Bound(7));
    let int = context.basic(Basic::Int);
    let nil = context.basic(Basic::Bool);
    let a_pair = context.product(&int, &a);
    let b_pair = context.product(&outside, &b);
    let a_body = context.union(&b, &a_pair);
    let b_body = context.union(&nil, &b_pair);
    let equations = [e(Var::Free(0), a_body), e(Var::Free(1), b_body)];
    let solution = solve(&mut context, &equations);
    assert_eq!(sources.definitions.get(), 2);
    assert_solution(&mut context, &equations, &solution, &[]);
    let actual = value(&mut context, &solution, Var::Free(0));
    let (name, _) = ref_parts(&context, actual);
    assert_eq!(context.definition(&name).unwrap().0, vec![Var::Bound(7)]);
}

#[test]
fn existing_definition_arguments_are_substituted_but_shared_bodies_are_not_changed() {
    let (mut context, sources) = context();
    // Deliberately reuse a domain variable as a bound definition parameter.
    let a = context.var(Var::Free(0));
    let b = context.var(Var::Free(1));
    let int = context.basic(Basic::Int);
    let bool_ = context.basic(Basic::Bool);
    let body = context.product(&a, &int);
    context.define(Name(0), vec![Var::Free(0)], body);
    let reference = context.reference(Name(0), vec![b]);
    let equations = [e(Var::Free(0), reference), e(Var::Free(1), bool_)];
    let solution = solve(&mut context, &equations);
    assert_eq!(sources.definitions.get(), 0);
    assert_eq!(
        context.definition(&Name(0)),
        Some((vec![Var::Free(0)], body))
    );
    assert_solution(&mut context, &equations, &solution, &[Name(0)]);
    let actual = value(&mut context, &solution, Var::Free(0));
    let expected = context.product(&bool_, &int);
    assert_equal(&mut context, actual, expected);
}

#[test]
fn cycles_through_existing_reference_arguments_are_found_without_unfolding() {
    let (mut context, sources) = context();
    let a = context.var(Var::Free(0));
    let formal = context.var(Var::Bound(0));
    let int = context.basic(Basic::Int);
    let body = context.product(&formal, &int);
    context.define(Name(0), vec![Var::Bound(0)], body);
    let reference = context.reference(Name(0), vec![a]);
    let equations = [e(Var::Free(0), reference)];
    let solution = solve(&mut context, &equations);
    assert_eq!(sources.definitions.get(), 1);
    assert_solution(&mut context, &equations, &solution, &[Name(0)]);
    let actual = value(&mut context, &solution, Var::Free(0));
    let bottom = context.bottom();
    assert_equal(&mut context, actual, bottom);
}

#[test]
fn solving_does_not_unfold_unresolved_references_or_reuse_generated_identifiers() {
    let (mut context, sources) = context();
    let reference = context.reference(Name(0), vec![]);
    let solution = solve(&mut context, &[e(Var::Free(0), reference)]);
    assert_eq!(value(&mut context, &solution, Var::Free(0)), reference);
    assert_eq!(sources.definitions.get(), 0);
    assert!(context.definition(&Name(0)).is_none());
    let a = context.var(Var::Free(0));
    let int = context.basic(Basic::Int);
    let body = context.product(&int, &a);
    let equations = [e(Var::Free(0), body)];
    let first = solve(&mut context, &equations);
    let first_ty = value(&mut context, &first, Var::Free(0));
    let (first_id, _) = ref_parts(&context, first_ty);
    let before = context.definition(&first_id);
    let second = solve(&mut context, &equations);
    let second_ty = value(&mut context, &second, Var::Free(0));
    assert_ne!(first_id, ref_parts(&context, second_ty).0);
    assert_eq!(context.definition(&first_id), before);
    assert_eq!(sources.definitions.get(), 2);
    assert_equal(&mut context, first_ty, second_ty);
}

#[test]
fn saturated_list_constraints_construct_equations_and_generate_a_recursive_solution() {
    let (mut context, sources) = context();
    let a = context.var(Var::Free(0));
    let int = context.basic(Basic::Int);
    let nil = context.basic(Basic::Bool);
    let pair = context.product(&int, &a);
    let body = context.union(&nil, &pair);
    let inputs = [c(body, a), c(a, body)];
    let registry = VariableRegistry::from_constraints(&context, &inputs, &[]);
    let bounds = Saturator::from_constraints(&inputs, &registry)
        .next(&mut context)
        .unwrap();
    let equations = EquationSystem::from_saturated(&mut context, &registry, &bounds);
    assert_eq!(sources.definitions.get(), 0);
    let variable_count = sources.variables.get();
    let solution = equations.solve(&mut context);
    assert_eq!(sources.variables.get(), variable_count);
    assert_eq!(sources.definitions.get(), 1);
    assert_solution(&mut context, equations.equations(), &solution, &[]);
    for input in inputs {
        let left = context.substitute(&solution, &input.subtype);
        let right = context.substitute(&solution, &input.supertype);
        assert!(context.is_subtype(&left, &right));
    }
    // Independent, closed recursive type used only as the semantic oracle.
    let expected = context.reference(Name(0), vec![]);
    let expected_pair = context.product(&int, &expected);
    let expected_body = context.union(&nil, &expected_pair);
    context.define(Name(0), vec![], expected_body);
    let actual = value(&mut context, &solution, Var::Free(0));
    assert_equal(&mut context, actual, expected);
}

#[test]
fn dependent_saturated_equations_cover_all_finite_basic_solutions() {
    let (mut context, sources) = context();
    let a = context.var(Var::Bound(0));
    let b = context.var(Var::Free(0));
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
    let upper = types[5];
    let inputs = [c(a, b), c(b, upper)];
    let registry = VariableRegistry::from_constraints(&context, &inputs, &[]);
    let bounds = Saturator::from_constraints(&inputs, &registry)
        .next(&mut context)
        .unwrap();
    let equations = EquationSystem::from_saturated(&mut context, &registry, &bounds);
    assert_eq!(equations.parameters().len(), 2);
    let solution = equations.solve(&mut context);
    assert_eq!(sources.definitions.get(), 0);
    assert_eq!(sources.variables.get(), 2);
    assert_solution(&mut context, equations.equations(), &solution, &[]);
    let solved_a = value(&mut context, &solution, Var::Bound(0));
    let solved_b = value(&mut context, &solution, Var::Free(0));
    let mut covered = [[false; 8]; 8];
    for p in 0usize..8 {
        for q in 0usize..8 {
            let mut instantiate = Substitution::new();
            instantiate.bind(equations.parameters()[0].clone(), types[p]);
            instantiate.bind(equations.parameters()[1].clone(), types[q]);
            let actual_a = context.substitute(&instantiate, &solved_a);
            let actual_b = context.substitute(&instantiate, &solved_b);
            assert_equal(&mut context, actual_a, types[p & q & 5]);
            assert_equal(&mut context, actual_b, types[q & 5]);
            covered[p & q & 5][q & 5] = true;
        }
    }
    for (a, row) in covered.iter().enumerate() {
        for (b, covered) in row.iter().enumerate() {
            assert_eq!(*covered, a & !b == 0 && b & !5 == 0);
        }
    }
}

#[test]
#[should_panic(expected = "duplicate equation variable")]
fn duplicate_equation_variables_are_rejected() {
    let (mut context, _) = context();
    let top = context.top();
    solve(&mut context, &[e(Var::Free(0), top), e(Var::Free(0), top)]);
}
