//! End-to-end solving through public constraints, cursors, substitutions, and
//! comparison APIs. Soundness cross-checks and constructed witnesses are not an
//! independent completeness oracle. Polling budgets cannot preempt a type
//! operation or ready-solution extraction.

use crate::support::checks::{assert_equivalent, config};
use crate::support::config::{
    Basic, Config, Context, Definition, Label, SourceCounts, Variable, context,
};
use crate::support::solving::{Budget, drain};
use crate::support::strategies::{
    arb_basic, arb_constraints, arb_operand, arb_solver_operand, constructor_cases,
};
use crate::support::syntax::Type;
use phay_typing::poly::Substitution;
use phay_typing::tally::{Constraint, TallySolution};
use phay_typing::types::{Dnfs, FieldType, RecordOpenness, TypeVar};
use proptest::prelude::*;
use std::task::Poll;

type Sigma = Substitution<Config<Basic>>;
type Solution = TallySolution<Config<Basic>>;

fn c(subtype: Dnfs, supertype: Dnfs) -> Constraint {
    Constraint { subtype, supertype }
}

fn first(ctx: &mut Context, inputs: &[Constraint], protected: &[Variable]) -> Solution {
    let mut cursor = ctx.tally(inputs, protected);
    Budget::new()
        .pull(ctx, &mut cursor)
        .expect("constructed witness requires a solution")
}

fn assert_satisfies(ctx: &mut Context, inputs: &[Constraint], sigma: &Sigma) {
    for input in inputs {
        let left = ctx.substitute(sigma, &input.subtype);
        let right = ctx.substitute(sigma, &input.supertype);
        assert!(
            ctx.is_subtype(&left, &right),
            "invalid solution:\n{} <= {}",
            ctx.display(&left),
            ctx.display(&right)
        );
    }
}

fn assert_metadata(
    ctx: &mut Context,
    counts: &SourceCounts,
    solution: &Solution,
    variables: &[Variable],
    protected: &[Variable],
) {
    let issued = counts.issued_variables();
    let parameters = solution.parameters();
    for (i, parameter) in parameters.iter().enumerate() {
        assert!(issued.contains(parameter));
        assert!(!variables.contains(parameter) && !protected.contains(parameter));
        assert!(!parameters[..i].contains(parameter));
        // This consumer deliberately issues non-free family parameters.
        assert!(!parameter.is_free());
    }
    let bindings = solution.substitution().bindings();
    for (i, (variable, replacement)) in bindings.iter().enumerate() {
        assert!(variables.contains(variable));
        assert!(!protected.contains(variable));
        assert!(!bindings[..i].iter().any(|(known, _)| known == variable));
        // A solved simultaneous substitution has no remaining equation-domain
        // dependency. This is a semantic observation, not a private tree scan.
        let twice = ctx.substitute(solution.substitution(), replacement);
        assert_equivalent(ctx, replacement, &twice);
    }
    for variable in protected {
        let ty = ctx.var(variable.clone());
        let actual = ctx.substitute(solution.substitution(), &ty);
        assert_equivalent(ctx, &actual, &ty);
    }
    for variable in variables {
        if !bindings.iter().any(|(key, _)| key == variable) {
            let ty = ctx.var(variable.clone());
            let actual = ctx.substitute(solution.substitution(), &ty);
            assert_equivalent(ctx, &actual, &ty);
        }
    }
}

/// Use endpoints and two heterogeneous assignments. Sampling parameter choices
/// checks soundness, not coverage of an infinite family or all input solutions.
fn assert_instances(
    ctx: &mut Context,
    inputs: &[Constraint],
    solution: &Solution,
    choices: [Dnfs; 2],
) {
    for mode in 0..4 {
        let mut instantiate = Sigma::new();
        for (i, parameter) in solution.parameters().iter().enumerate() {
            let value = match mode {
                0 => ctx.bottom(),
                1 => ctx.top(),
                _ => choices[(i + mode) % 2],
            };
            instantiate.bind(parameter.clone(), value);
        }
        let composed = ctx.compose(solution.substitution(), &instantiate);
        assert_satisfies(ctx, inputs, &composed);
        for input in inputs {
            for original in [input.subtype, input.supertype] {
                let solved = ctx.substitute(solution.substitution(), &original);
                let sequential = ctx.substitute(&instantiate, &solved);
                let actual = ctx.substitute(&composed, &original);
                assert_equivalent(ctx, &actual, &sequential);
            }
        }
    }
}

fn assert_bindings_preserved(ctx: &mut Context, before: &[(Variable, Dnfs)], solution: &Solution) {
    let after = solution.substitution().bindings();
    assert_eq!(before.len(), after.len());
    for ((key, old), (new_key, new)) in before.iter().zip(after) {
        assert_eq!(key, new_key);
        assert_equivalent(ctx, old, new);
    }
}

fn assert_cleanup(ctx: &mut Context, solution: &mut Solution) {
    let before = solution.substitution().bindings().to_vec();
    let parameters = solution.parameters().to_vec();
    let retained: Vec<_> = parameters
        .iter()
        .filter(|parameter| {
            before
                .iter()
                .any(|(_, ty)| ctx.is_meaningful(ty, parameter))
        })
        .cloned()
        .collect();
    let removed = solution.cleanup_parameters(ctx);
    assert_eq!(removed, parameters.len() - retained.len());
    assert_eq!(solution.parameters(), retained);
    assert_bindings_preserved(ctx, &before, solution);
    assert_eq!(solution.cleanup_parameters(ctx), 0);
}

fn assert_postprocessing(
    ctx: &mut Context,
    counts: &SourceCounts,
    solution: &mut Solution,
    cleanup_first: bool,
) {
    let definitions: Vec<_> = counts
        .issued_definitions()
        .into_iter()
        .map(|id| {
            let body = ctx
                .definition(&id)
                .expect("generated definition must be registered");
            (id, body)
        })
        .collect();
    let definition_count = counts.definitions();
    let before = solution.substitution().bindings().to_vec();
    if cleanup_first {
        assert_cleanup(ctx, solution);
    }
    let parameters = solution.parameters().to_vec();
    solution.simplify_replacements(ctx);
    assert_eq!(solution.parameters(), parameters);
    assert_bindings_preserved(ctx, &before, solution);
    if !cleanup_first {
        assert_cleanup(ctx, solution);
    }
    assert_bindings_preserved(ctx, &before, solution);
    assert_eq!(counts.definitions(), definition_count);
    for (id, body) in definitions {
        assert_eq!(ctx.definition(&id), Some(body));
    }
}

fn input_variables(inputs: &[(Type, Type)]) -> Vec<Variable> {
    let mut variables = Vec::new();
    for (a, b) in inputs {
        for variable in a.variables().into_iter().chain(b.variables()) {
            if !variables.contains(&variable) {
                variables.push(variable);
            }
        }
    }
    variables
}

/// Check coverage of two constructed product witnesses, not all solutions.
/// Another public tally query asks whether a family can produce each witness;
/// this is an API cross-check, not an independent family-membership oracle.
/// Only listed family parameters and unbound input variables may be chosen.
fn assert_product_witnesses_covered(
    ctx: &mut Context,
    counts: &SourceCounts,
    solutions: &[Solution],
    inputs: [Dnfs; 2],
) {
    for target in [[ctx.bottom(), ctx.top()], [ctx.top(), ctx.bottom()]] {
        let covered = solutions.iter().any(|solution| {
            let mut protected: Vec<_> = solution
                .substitution()
                .bindings()
                .iter()
                .map(|(v, _)| v.clone())
                .collect();
            for variable in counts.issued_variables() {
                if !solution.parameters().contains(&variable) && !protected.contains(&variable) {
                    protected.push(variable);
                }
            }
            let left = ctx.substitute(solution.substitution(), &inputs[0]);
            let right = ctx.substitute(solution.substitution(), &inputs[1]);
            let matching = [
                c(left, target[0]),
                c(target[0], left),
                c(right, target[1]),
                c(target[1], right),
            ];
            let mut cursor = ctx.tally(&matching, &protected);
            if let Some(instance) = Budget::new().pull(ctx, &mut cursor) {
                assert_satisfies(ctx, &matching, instance.substitution());
                true
            } else {
                false
            }
        });
        assert!(
            covered,
            "returned families lost a constructed product witness"
        );
    }
}

/// A returned recursive solution must satisfy both constraints without optional
/// simplification or cleanup.
#[test]
fn recursive_arrow_solution_satisfies_both_constraints() {
    let variable = Variable::Free(3);
    let x = Type::Variable(variable.clone());
    let syntax = Type::Difference(
        Box::new(Type::Arrow(
            Box::new(Type::Basic(Basic::from_bits(11))),
            Box::new(x.clone()),
        )),
        Box::new(Type::Complement(Box::new(x))),
    );
    let replacement = Type::Complement(Box::new(Type::Variable(Variable::Bound(129))));
    let expected = syntax.substitute(&[(variable.clone(), replacement.clone())]);
    let protected = expected.variables();
    let (mut ctx, counts) = context::<Basic>();
    let original = syntax.lower(&mut ctx);
    let target = expected.lower(&mut ctx);
    let inputs = [c(original, target), c(target, original)];
    let mut witness = Sigma::new();
    witness.bind(variable, replacement.lower(&mut ctx));
    assert_satisfies(&mut ctx, &inputs, &witness);
    let solution = first(&mut ctx, &inputs, &protected);
    let variables = input_variables(&[(syntax, expected)]);
    assert_metadata(&mut ctx, &counts, &solution, &variables, &protected);
    assert_satisfies(&mut ctx, &inputs, solution.substitution());
}

#[test]
fn shared_arrow_difference_solution_preserves_protected_parameter() {
    let (mut ctx, counts) = context::<Basic>();
    let alpha = Variable::Free(3);
    let beta = Variable::Free(0);
    let parameter = Variable::Bound(128);
    let a = ctx.var(alpha.clone());
    let b = ctx.var(beta.clone());
    let p = ctx.var(parameter.clone());
    let arrow = ctx.arrow(&a, &b);
    let original = ctx.diff(&a, &arrow);
    // Keep the empty basic atom used by the generated case; do not simplify it.
    let empty = ctx.basic(Basic::from_bits(0));
    let replacement = ctx.arrow(&p, &empty);
    let mut witness = Sigma::new();
    witness.bind(alpha.clone(), replacement);
    witness.bind(beta.clone(), ctx.bottom());
    let target = ctx.substitute(&witness, &original);
    let inputs = [c(original, target), c(target, original)];
    assert_satisfies(&mut ctx, &inputs, &witness);
    let protected = [parameter.clone()];
    let solution = first(&mut ctx, &inputs, &protected);
    assert_metadata(
        &mut ctx,
        &counts,
        &solution,
        &[alpha, beta, parameter],
        &protected,
    );
    assert_satisfies(&mut ctx, &inputs, solution.substitution());
    assert_instances(&mut ctx, &inputs, &solution, [replacement, empty]);
}

#[test]
fn product_difference_family_instances_remain_checkable() {
    // Seed 14872950115057103465: sampling the returned recursive family with
    // replacement_a used to expand reference arguments during subtype checking.
    let (mut ctx, _) = context::<Basic>();
    let alpha = Variable::Free(0);
    let beta = Variable::Free(1);
    let a = ctx.var(alpha.clone());
    let b = ctx.var(beta.clone());
    let p = ctx.var(Variable::Bound(129));
    let q = ctx.var(Variable::Bound(132));
    let replacement_a = ctx.product(&p, &q);
    let basic = ctx.basic(Basic::from_bits(10));
    let replacement_b = ctx.product(&basic, &ctx.top());
    let union = ctx.union(&a, &b);
    let excluded = ctx.product(&ctx.top(), &b);
    let original = ctx.diff(&union, &excluded);
    let mut witness = Sigma::new();
    witness.bind(alpha, replacement_a);
    witness.bind(beta, replacement_b);
    let target = ctx.substitute(&witness, &original);
    let inputs = [c(original, target), c(target, original)];
    assert_satisfies(&mut ctx, &inputs, &witness);
    let solution = first(
        &mut ctx,
        &inputs,
        &[Variable::Bound(129), Variable::Bound(132)],
    );
    assert_satisfies(&mut ctx, &inputs, solution.substitution());
    assert_instances(&mut ctx, &inputs, &solution, [replacement_a, replacement_b]);
}

#[test]
fn protected_variable_conjunction_has_bounded_family_enumeration() {
    let (mut ctx, counts) = context::<Basic>();
    let alpha = Variable::Free(2);
    let beta = Variable::Free(0);
    let parameter = Variable::Free(1);
    let a = ctx.var(alpha.clone());
    let b = ctx.var(beta.clone());
    let p = ctx.var(parameter.clone());
    let pair = ctx.product(&a, &b);
    let protected_pair = ctx.product(&ctx.top(), &p);
    let left = ctx.intersect(&pair, &protected_pair);
    let int = ctx.basic(Basic::from_bits(1));
    let both = ctx.intersect(&a, &p);
    let target = ctx.union(&both, &int);
    let extra = ctx.product(&b, &a);
    let inputs = [c(left, target), c(extra, target)];
    let protected = [parameter.clone()];
    let mut cursor = ctx.tally(&inputs, &protected);
    let solutions = drain(&mut ctx, &mut cursor);
    assert!(!solutions.is_empty());
    let variables = [alpha, beta, parameter];
    let pair = ctx.product(&int, &int);
    for solution in solutions {
        assert_metadata(&mut ctx, &counts, &solution, &variables, &protected);
        assert_satisfies(&mut ctx, &inputs, solution.substitution());
        assert_instances(&mut ctx, &inputs, &solution, [int, pair]);
    }
}

proptest! {
    #![proptest_config(config("tests/proptest-regressions/solving.txt"))]

    #[test]
    fn arbitrary_small_constraint_sets_return_sound_families(
        syntax in arb_constraints(), protect in any::<u8>(),
        a in arb_solver_operand(), b in arb_solver_operand(), cleanup_first in any::<bool>(),
    ) {
        let (mut ctx, counts) = context::<Basic>();
        let variables = input_variables(&syntax);
        let protected: Vec<_> = variables.iter().filter(|variable| {
            let index = match variable { Variable::Free(id) => *id, Variable::Bound(id) => id + 4, _ => unreachable!() };
            protect & (1 << index) != 0
        }).cloned().collect();
        let inputs: Vec<_> = syntax.iter().map(|(a,b)| c(a.lower(&mut ctx), b.lower(&mut ctx))).collect();
        let choices = [a.lower(&mut ctx), b.lower(&mut ctx)];
        let mut cursor = ctx.tally(&inputs, &protected);
        for mut solution in drain(&mut ctx, &mut cursor) {
            assert_metadata(&mut ctx, &counts, &solution, &variables, &protected);
            assert_satisfies(&mut ctx, &inputs, solution.substitution());
            assert_instances(&mut ctx, &inputs, &solution, choices);
            assert_postprocessing(&mut ctx, &counts, &mut solution, cleanup_first);
            assert_satisfies(&mut ctx, &inputs, solution.substitution());
            assert_instances(&mut ctx, &inputs, &solution, choices);
        }
    }

    #[test]
    fn syntax_witnesses_require_solutions_for_every_constructor(
        a in arb_solver_operand(), b in arb_solver_operand(),
        replacements in prop::array::uniform2(arb_solver_operand()),
    ) {
        // Rename replacement variables into a disjoint, protected namespace;
        // the input substitution is simultaneous and cannot accidentally cycle.
        let rename: Vec<_> = (0..4).flat_map(|id| [
            (Variable::Free(id), Type::Variable(Variable::Bound(128 + id))),
            (Variable::Bound(id), Type::Variable(Variable::Bound(132 + id))),
        ]).collect();
        let replacements = replacements.map(|ty| ty.substitute(&rename));
        for syntax in constructor_cases(&a, &b) {
            let (mut ctx, counts) = context::<Basic>();
            let variables = syntax.variables();
            let bindings: Vec<_> = variables.iter().enumerate().map(|(i,v)| (v.clone(), replacements[i % 2].clone())).collect();
            let expected = syntax.substitute(&bindings);
            let protected = expected.variables();
            let original = syntax.lower(&mut ctx);
            let target = expected.lower(&mut ctx);
            let inputs = [c(original, target), c(target, original)];
            let mut witness = Sigma::new();
            for (key, value) in bindings { witness.bind(key, value.lower(&mut ctx)); }
            assert_satisfies(&mut ctx, &inputs, &witness);
            let solution = first(&mut ctx, &inputs, &protected);
            let all_variables = input_variables(&[(syntax, expected)]);
            assert_metadata(&mut ctx, &counts, &solution, &all_variables, &protected);
            assert_satisfies(&mut ctx, &inputs, solution.substitution());
            let choices = [replacements[0].lower(&mut ctx), replacements[1].lower(&mut ctx)];
            assert_instances(&mut ctx, &inputs, &solution, choices);
        }
    }

    #[test]
    fn protecting_every_input_variable_agrees_with_subtype_checking(a in arb_operand(), b in arb_operand()) {
        let (mut ctx, _) = context::<Basic>();
        let variables = input_variables(&[(a.clone(), b.clone())]);
        let a = a.lower(&mut ctx);
        let b = b.lower(&mut ctx);
        let expected = ctx.is_subtype(&a, &b);
        let inputs = [c(a,b)];
        let mut cursor = ctx.tally(&inputs, &variables);
        let solutions = drain(&mut ctx, &mut cursor);
        prop_assert_eq!(!solutions.is_empty(), expected);
        for solution in solutions {
            prop_assert!(solution.substitution().bindings().is_empty());
            prop_assert!(solution.parameters().is_empty());
            assert_satisfies(&mut ctx, &inputs, solution.substitution());
        }
    }

    #[test]
    fn shared_intervals_have_witnesses_and_survive_postprocessing(
        lower in arb_operand(), extra in arb_operand(), free_first in any::<bool>(), cleanup_first in any::<bool>(),
    ) {
        let (mut ctx, counts) = context::<Basic>();
        let protected = input_variables(&[(lower.clone(), extra.clone())]);
        let lower = lower.lower(&mut ctx);
        let extra = extra.lower(&mut ctx);
        let upper = ctx.union(&lower, &extra);
        let variables = if free_first { [Variable::Free(240), Variable::Bound(240)] } else { [Variable::Bound(240), Variable::Free(240)] };
        let x = ctx.var(variables[0].clone());
        let y = ctx.var(variables[1].clone());
        let unconstrained = ctx.var(Variable::Free(250));
        let inputs = [c(lower,x), c(x,y), c(y,upper), c(unconstrained,unconstrained)];
        let mut witness = Sigma::new();
        for variable in &variables { witness.bind(variable.clone(), lower); }
        assert_satisfies(&mut ctx, &inputs, &witness);
        let mut cursor = ctx.tally(&inputs, &protected);
        let solutions = drain(&mut ctx, &mut cursor);
        prop_assert!(!solutions.is_empty());
        let mut all_variables = protected.clone();
        all_variables.extend(variables);
        all_variables.push(Variable::Free(250));
        for mut solution in solutions {
            assert_metadata(&mut ctx, &counts, &solution, &all_variables, &protected);
            assert_satisfies(&mut ctx, &inputs, solution.substitution());
            assert_instances(&mut ctx, &inputs, &solution, [lower, extra]);
            assert_postprocessing(&mut ctx, &counts, &mut solution, cleanup_first);
            assert_instances(&mut ctx, &inputs, &solution, [lower, extra]);
        }
    }

    #[test]
    fn individually_satisfiable_constraints_can_be_jointly_inconsistent(bit in 0u8..4, upper in arb_basic(), reverse in any::<bool>()) {
        let (mut ctx, _) = context::<Basic>();
        let lower = ctx.basic(Basic::from_bits(1 << bit));
        let upper = ctx.basic(Basic::from_bits(upper.bits() & !(1 << bit)));
        let x = ctx.var(Variable::Free(0));
        let y = ctx.var(Variable::Bound(0));
        let mut inputs = vec![c(lower,x), c(x,y), c(y,upper)];
        for input in &inputs {
            let solution = first(&mut ctx, &[*input], &[]);
            assert_satisfies(&mut ctx, &[*input], solution.substitution());
        }
        if reverse { inputs.reverse(); }
        inputs.push(inputs[0]);
        let mut cursor = ctx.tally(&inputs, &[]);
        prop_assert!(drain(&mut ctx, &mut cursor).is_empty());
    }
}

#[test]
fn empty_and_unconditional_queries_exhaust_and_own_their_inputs() {
    let (mut ctx, counts) = context::<Basic>();
    let basic = ctx.basic(Basic::from_bits(1));
    let mut cursor = {
        let inputs = vec![c(basic, ctx.top())];
        let protected = vec![Variable::Bound(250)];
        ctx.tally(&inputs, &protected)
    };
    assert_eq!((counts.variables(), counts.definitions()), (0, 0));
    let solution = cursor.next(&mut ctx).expect("unconditional inequality");
    assert!(solution.substitution().bindings().is_empty());
    assert!(solution.parameters().is_empty());
    for solution in drain(&mut ctx, &mut cursor) {
        assert!(solution.substitution().bindings().is_empty());
        assert!(solution.parameters().is_empty());
    }

    let mut empty = ctx.tally(&[], &[]);
    let mut solution = empty.next(&mut ctx).expect("empty query has one solution");
    assert_postprocessing(&mut ctx, &counts, &mut solution, false);
    let (sigma, parameters) = solution.into_parts();
    assert!(sigma.bindings().is_empty());
    assert!(parameters.is_empty());
    assert!(drain(&mut ctx, &mut empty).is_empty());
    assert_eq!((counts.variables(), counts.definitions()), (0, 0));
}

#[test]
fn protection_is_query_local_for_free_bound_and_generated_variables() {
    let (mut ctx, counts) = context::<Basic>();
    let basic = ctx.basic(Basic::from_bits(1));
    let generated = ctx.fresh_var();
    for variable in [Variable::Free(0), Variable::Bound(0), generated] {
        let ty = ctx.var(variable.clone());
        let inputs = [c(basic, ty)];
        let mut protected = ctx.tally(&inputs, &[variable.clone(), Variable::Free(250)]);
        let mut unprotected = ctx.tally(&inputs, &[Variable::Free(250)]);
        assert!(drain(&mut ctx, &mut protected).is_empty());
        let solution = Budget::new().pull(&mut ctx, &mut unprotected).unwrap();
        assert_metadata(
            &mut ctx,
            &counts,
            &solution,
            &[variable],
            &[Variable::Free(250)],
        );
        assert_satisfies(&mut ctx, &inputs, solution.substitution());
    }
}

#[test]
fn one_step_polling_suspends_without_freshening_and_resumes_to_exhaustion() {
    let (mut ctx, counts) = context::<Basic>();
    let x = ctx.var(Variable::Free(0));
    let y = ctx.var(Variable::Bound(0));
    let pair = ctx.product(&x, &y);
    let inputs = [c(pair, ctx.bottom())];
    let mut cursor = ctx.tally(&inputs, &[]);
    for _ in 0..3 {
        assert!(cursor.poll_next(&mut ctx, &mut 0).is_pending());
        assert_eq!((counts.variables(), counts.definitions()), (0, 0));
    }
    let mut solutions = Vec::new();
    let mut exhausted = false;
    for _ in 0..65_536 {
        let before = (counts.variables(), counts.definitions());
        let mut fuel = 1;
        match cursor.poll_next(&mut ctx, &mut fuel) {
            Poll::Pending => {
                assert_eq!(fuel, 0);
                assert_eq!((counts.variables(), counts.definitions()), before);
            }
            Poll::Ready(Some(solution)) => {
                assert!(solutions.len() < 256, "family budget exhausted");
                solutions.push(solution);
            }
            Poll::Ready(None) => {
                exhausted = true;
                break;
            }
        }
        assert!(fuel <= 1);
    }
    assert!(exhausted, "one-step polling budget exhausted");
    assert!(!solutions.is_empty());
    for solution in &solutions {
        assert_satisfies(&mut ctx, &inputs, solution.substitution());
    }
    assert_product_witnesses_covered(&mut ctx, &counts, &solutions, [x, y]);
    for _ in 0..3 {
        assert!(cursor.next(&mut ctx).is_none());
        assert!(matches!(
            cursor.poll_next(&mut ctx, &mut 0),
            Poll::Ready(None)
        ));
    }
    // Check the same two witnesses with direct next(), without comparing family
    // counts, ordering, generated identities, or parameter request order.
    let mut direct = ctx.tally(&inputs, &[]);
    let first = direct.next(&mut ctx).unwrap();
    assert_satisfies(&mut ctx, &inputs, first.substitution());
    let mut solutions = vec![first];
    solutions.extend(drain(&mut ctx, &mut direct));
    for solution in &solutions {
        assert_satisfies(&mut ctx, &inputs, solution.substitution());
    }
    assert_product_witnesses_covered(&mut ctx, &counts, &solutions, [x, y]);
}

#[test]
fn interleaved_cursors_have_fresh_parameters_and_do_not_mutate_earlier_results() {
    let (mut ctx, counts) = context::<Basic>();
    let x = ctx.var(Variable::Free(0));
    let y = ctx.var(Variable::Bound(0));
    let pair = ctx.product(&x, &y);
    let inputs = [c(pair, ctx.bottom())];
    let mut left = ctx.tally(&inputs, &[]);
    let mut right = ctx.tally(&inputs, &[]);
    let mut first = Budget::new().pull(&mut ctx, &mut left).unwrap();
    let original = first.substitution().bindings().to_vec();
    let first_parameters = first.parameters().to_vec();
    let parallel = right.next(&mut ctx).unwrap();
    assert!(
        parallel
            .parameters()
            .iter()
            .all(|p| !first_parameters.contains(p))
    );
    assert_eq!(first.substitution().bindings(), original);
    assert_eq!(first.parameters(), first_parameters);
    assert_postprocessing(&mut ctx, &counts, &mut first, false);
    // Adding an unrelated definition while cursors are active is supported.
    ctx.define(Definition::Named(250), vec![], ctx.top());
    let mut left_results = drain(&mut ctx, &mut left);
    let mut right_results = drain(&mut ctx, &mut right);
    let mut used = first_parameters;
    used.extend(parallel.parameters().iter().cloned());
    for solution in left_results.iter().chain(&right_results) {
        assert!(solution.parameters().iter().all(|p| !used.contains(p)));
        used.extend(solution.parameters().iter().cloned());
    }
    left_results.push(first);
    right_results.push(parallel);
    for solution in left_results.iter().chain(&right_results) {
        assert_satisfies(&mut ctx, &inputs, solution.substitution());
        let choices = [ctx.bottom(), ctx.top()];
        assert_instances(&mut ctx, &inputs, solution, choices);
    }
    assert_product_witnesses_covered(&mut ctx, &counts, &left_results, [x, y]);
    assert_product_witnesses_covered(&mut ctx, &counts, &right_results, [x, y]);
}

#[test]
fn unpulled_queries_are_lazy_and_early_drop_preserves_results() {
    let (mut ctx, counts) = context::<Basic>();
    let x = ctx.var(Variable::Bound(0));
    let missing = Definition::Named(0);
    let unresolved = ctx.reference(missing.clone(), vec![]);
    let pair = ctx.product(&x, &unresolved);
    let inputs = [c(pair, ctx.bottom())];
    let unpulled = ctx.tally(&inputs, &[]);
    drop(unpulled);
    assert_eq!((counts.variables(), counts.definitions()), (0, 0));
    assert!(ctx.definition(&missing).is_none());
    // Use a fully defined query for early stop: which constructor alternative
    // is visited first is not a public contract. Undefined references above
    // are safe only because that cursor was never pulled.
    let y = ctx.var(Variable::Free(0));
    let pair = ctx.product(&x, &y);
    let inputs = [c(pair, ctx.bottom())];
    let mut cursor = ctx.tally(&inputs, &[]);
    let mut solution = Budget::new()
        .pull(&mut ctx, &mut cursor)
        .expect("a product can have an empty component");
    assert_postprocessing(&mut ctx, &counts, &mut solution, false);
    let before = (counts.variables(), counts.definitions());
    drop(cursor);
    assert_eq!((counts.variables(), counts.definitions()), before);
    assert!(ctx.definition(&missing).is_none());
    assert_satisfies(&mut ctx, &inputs, solution.substitution());
}

#[test]
fn fixed_and_open_intervals_cleanup_only_irrelevant_listed_parameters() {
    let (mut ctx, counts) = context::<Basic>();
    let x = ctx.var(Variable::Bound(0));
    let fixed = ctx.var(Variable::Free(0));
    let arbitrary = ctx.var(Variable::Bound(250));
    let basic = ctx.basic(Basic::from_bits(1));
    for upper in [basic, ctx.top()] {
        let inputs = [c(basic, x), c(x, upper)];
        let mut solution = first(&mut ctx, &inputs, &[Variable::Free(0)]);
        assert_postprocessing(&mut ctx, &counts, &mut solution, false);
        if upper == basic {
            assert!(solution.parameters().is_empty());
        }
        for ty in [fixed, arbitrary] {
            let unchanged = ctx.substitute(solution.substitution(), &ty);
            assert_equivalent(&mut ctx, &unchanged, &ty);
        }
        let bindings = solution.substitution().bindings().to_vec();
        let retained = solution.parameters().to_vec();
        let (sigma, parameters) = solution.into_parts();
        assert_eq!(sigma.bindings(), bindings);
        assert_eq!(parameters, retained);
        assert_satisfies(&mut ctx, &inputs, &sigma);
    }
}

#[test]
fn saturation_rejects_shared_constructor_conflicts_and_backtracks() {
    let (mut ctx, _) = context::<Basic>();
    let x = ctx.var(Variable::Bound(0));
    let y = ctx.var(Variable::Free(0));
    let basic = ctx.basic(Basic::from_bits(1));
    let other = ctx.basic(Basic::from_bits(2));
    let pair = ctx.product(&x, &y);
    let inputs = [c(pair, ctx.bottom()), c(basic, x)];
    let mut cursor = ctx.tally(&inputs, &[]);
    let solutions = drain(&mut ctx, &mut cursor);
    assert!(!solutions.is_empty());
    for solution in solutions {
        assert_satisfies(&mut ctx, &inputs, solution.substitution());
        let actual = ctx.substitute(solution.substitution(), &y);
        let bottom = ctx.bottom();
        assert_equivalent(&mut ctx, &actual, &bottom);
    }
    let function = ctx.arrow(&x, &basic);
    let expected = ctx.arrow(&other, &ctx.top());
    let inputs = [c(function, expected), c(x, basic)];
    let mut cursor = ctx.tally(&inputs, &[]);
    assert!(drain(&mut ctx, &mut cursor).is_empty());
    let inputs = [inputs[0], c(other, x)];
    let solution = first(&mut ctx, &inputs, &[]);
    assert_satisfies(&mut ctx, &inputs, solution.substitution());
    let wrong_output = ctx.arrow(&basic, &x);
    let expected_output = ctx.arrow(&basic, &other);
    let diverges = ctx.arrow(&x, &ctx.bottom());
    let all_functions = ctx.arrow(&ctx.bottom(), &ctx.bottom());
    let accepts_basic = ctx.arrow(&basic, &ctx.top());
    let not_x = ctx.not(&x);
    let not_basic = ctx.not(&basic);
    for inputs in [
        vec![c(wrong_output, expected_output), c(basic, x)],
        vec![c(diverges, ctx.bottom())],
        vec![c(all_functions, accepts_basic)],
        vec![c(not_x, not_basic), c(x, other)],
    ] {
        let mut cursor = ctx.tally(&inputs, &[]);
        assert!(drain(&mut ctx, &mut cursor).is_empty());
    }
    // Both required fields constrain the same variable: they cannot choose
    // independent substitutions to satisfy disjoint field bounds.
    let shared = ctx.record(
        [
            (Label(0), FieldType::required(x)),
            (Label(1), FieldType::required(x)),
        ],
        RecordOpenness::Closed,
    );
    let required = ctx.record(
        [
            (Label(0), FieldType::required(basic)),
            (Label(1), FieldType::required(other)),
        ],
        RecordOpenness::Open,
    );
    let inputs = [c(shared, required), c(basic, x)];
    let mut cursor = ctx.tally(&inputs, &[]);
    assert!(drain(&mut ctx, &mut cursor).is_empty());
    // Closed defaults do not permit a new required label, and an optional
    // missing-only field cannot meet a required presence constraint.
    let empty = ctx.record([], RecordOpenness::Closed);
    let missing = ctx.record(
        [(Label(0), FieldType::optional(ctx.bottom()))],
        RecordOpenness::Open,
    );
    let present = ctx.record([(Label(0), FieldType::required(x))], RecordOpenness::Open);
    for impossible in [empty, missing] {
        let mut cursor = ctx.tally(&[c(impossible, present)], &[]);
        assert!(drain(&mut ctx, &mut cursor).is_empty());
    }
}

#[test]
fn generated_recursive_definitions_survive_postprocessing_and_result_drop() {
    // Finite input equations can require recursive outputs even before there
    // is a generator for recursive input graphs. Exercise both pair and record
    // guards with a protected, negative element occurrence.
    for (records, exact) in [(false, false), (false, true), (true, false), (true, true)] {
        let (mut ctx, counts) = context::<Basic>();
        let variable = Variable::Bound(0);
        let element_variable = Variable::Free(0);
        let x = ctx.var(variable.clone());
        let element = ctx.var(element_variable.clone());
        let negative = ctx.not(&element);
        let nil = ctx.basic(Basic::from_bits(1));
        let cons = if records {
            ctx.record(
                [
                    (Label(0), FieldType::required(negative)),
                    (Label(1), FieldType::required(x)),
                ],
                RecordOpenness::Closed,
            )
        } else {
            ctx.product(&negative, &x)
        };
        let upper = ctx.union(&nil, &cons);
        let mut inputs = vec![c(x, upper)];
        if exact {
            inputs.push(c(upper, x));
        }
        let mut cursor = ctx.tally(&inputs, std::slice::from_ref(&element_variable));
        let mut solution = Budget::new().pull(&mut ctx, &mut cursor).unwrap();
        if exact {
            assert!(
                !counts.issued_definitions().is_empty(),
                "recursive equality requires a recursive result"
            );
        }
        let definitions: Vec<_> = counts
            .issued_definitions()
            .into_iter()
            .map(|id| {
                let body = ctx.definition(&id).unwrap();
                (id, body)
            })
            .collect();
        assert_metadata(
            &mut ctx,
            &counts,
            &solution,
            &[variable, element_variable.clone()],
            std::slice::from_ref(&element_variable),
        );
        assert_satisfies(&mut ctx, &inputs, solution.substitution());
        assert_postprocessing(&mut ctx, &counts, &mut solution, records);
        assert_instances(&mut ctx, &inputs, &solution, [nil, negative]);
        let solved = ctx.substitute(solution.substitution(), &x);
        let solved_upper = ctx.substitute(solution.substitution(), &upper);
        let (sigma, parameters) = solution.into_parts();
        drop(cursor);
        assert_satisfies(&mut ctx, &inputs, &sigma);
        let mut specialize = Sigma::new();
        specialize.bind(element_variable, nil);
        for parameter in parameters {
            specialize.bind(parameter, ctx.top());
        }
        let specialized = ctx.substitute(&specialize, &solved);
        let specialized_upper = ctx.substitute(&specialize, &solved_upper);
        drop(sigma);
        // Parameter specialization must reach generated reference arguments,
        // not mutate definition bodies or capture the original input variable.
        assert!(ctx.is_subtype(&specialized, &specialized_upper));
        for (id, body) in definitions {
            assert_eq!(ctx.definition(&id), Some(body));
        }
    }
}
