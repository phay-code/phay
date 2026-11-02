//! Laws for regular, contractive graphs and subtype regressions, not an
//! independent recursive model. Definitions stay fixed during every query/cursor.

use crate::support::checks::{assert_equivalent, config};
use crate::support::config::{Basic, Config, Definition, Variable, context};
use crate::support::recursive::{Graph, Guard, Node, arb_graph};
use crate::support::solving::Budget;
use crate::support::strategies::arb_solver_operand;
use crate::support::syntax::Type;
use phay_typing::poly::Substitution;
use phay_typing::tally::Constraint;
use phay_typing::types::RecordOpenness;
use proptest::prelude::*;

/// Checks recursive arrow-membership agreement in a fresh context, without
/// relying on tallying or prior subtype queries.
#[test]
fn recursive_arrow_membership_agreement_preserves_subtyping() {
    let (mut ctx, _) = context::<Basic>();
    let parameter = Variable::Bound(129);
    let p = ctx.var(parameter.clone());
    let u = ctx.not(&p);
    let id = Definition::Named(0);
    let r = ctx.reference(id.clone(), vec![p]);
    let a = ctx.basic(Basic::from_bits(0b1011));
    let f = ctx.arrow(&a, &u);
    let g = ctx.arrow(&a, &r);
    let both = ctx.intersect(&f, &g);
    let not_f = ctx.not(&f);
    let not_g = ctx.not(&g);
    let neither = ctx.intersect(&not_f, &not_g);
    let agreement = ctx.union(&both, &neither);
    // R(p) = ~p & ((F & G) | (~F & ~G)), where F = A -> ~p and G = A -> R(p).
    let body = ctx.intersect(&u, &agreement);
    ctx.define(id, vec![parameter], body);
    let left = ctx.intersect(&u, &f);
    let right = ctx.intersect(&r, &g);
    assert!(ctx.is_subtype(&left, &right));
}

proptest! {
    #![proptest_config(config("tests/proptest-regressions/recursive.txt"))]

    #[test]
    fn generated_graphs_equal_their_unfoldings_and_renamed_definitions(graph in arb_graph(), args in prop::array::uniform2(arb_solver_operand())) {
        let (mut ctx,counts) = context::<Basic>();
        let ids = graph.register(&mut ctx,0);
        let renamed = graph.register(&mut ctx,16);
        let definitions: Vec<_> = ids.iter().chain(&renamed).map(|id| (id.clone(),ctx.definition(id).unwrap())).collect();
        for index in 0..graph.len() {
            let original = graph.reference(&mut ctx,&ids,index,&args);
            let unfolded = graph.unfold(&mut ctx,&ids,index,&args);
            assert_equivalent(&mut ctx,&original,&unfolded);
            let renamed = graph.reference(&mut ctx,&renamed,index,&args);
            assert_equivalent(&mut ctx,&original,&renamed);
            prop_assert!(ctx.is_subtype(&ctx.bottom(),&original));
            prop_assert!(ctx.is_subtype(&original,&ctx.top()));
            // The root's basic region is exactly its base case. Constructor
            // guards cannot add basic values, even with recursive arguments.
            let node = &graph.nodes[if index < graph.nodes.len() { index } else { 0 }];
            let all_basics = ctx.basic(Basic::from_bits(15));
            let basics = ctx.intersect(&original,&all_basics);
            let expected = ctx.basic(node.base);
            assert_equivalent(&mut ctx,&basics,&expected);
            let missing_kind = if node.guard == Guard::Pair {
                ctx.record([],RecordOpenness::Open)
            } else { ctx.product(&ctx.top(),&ctx.top()) };
            prop_assert!(!ctx.is_subtype(&missing_kind,&original));
            prop_assert!(!ctx.is_equivalent(&original,&ctx.top()));
        }
        for (id,definition) in definitions { prop_assert_eq!(ctx.definition(&id),Some(definition)); }
        prop_assert_eq!(counts.definitions(),0);
    }

    #[test]
    fn recursive_reference_substitution_generics_and_relevance_use_arguments(graph in arb_graph(), a in arb_solver_operand(), b in arb_solver_operand()) {
        let (mut ctx,counts) = context::<Basic>();
        let ids = graph.register(&mut ctx,0);
        let definitions: Vec<_> = ids.iter().map(|id| ctx.definition(id).unwrap()).collect();
        let free = Variable::Free(0);
        let bound = Variable::Bound(0);
        let args = [Type::Variable(free.clone()),Type::Variable(bound.clone())];
        let original = graph.reference(&mut ctx,&ids,graph.root(),&args);
        prop_assert_eq!(ctx.free_vars(&original),vec![free.clone()]);
        let mut sigma: Substitution<Config<Basic>> = Substitution::new();
        sigma.bind(free.clone(),a.lower(&mut ctx));
        sigma.bind(bound.clone(),b.lower(&mut ctx));
        let before = (counts.variables(),counts.definitions());
        let actual = ctx.substitute(&sigma,&original);
        let expected = graph.reference(&mut ctx,&ids,graph.root(),&[a.clone(),b.clone()]);
        prop_assert_eq!((counts.variables(),counts.definitions()),before);
        assert_equivalent(&mut ctx,&actual,&expected);
        let swap = [(free.clone(),Type::Variable(bound.clone())),(bound.clone(),Type::Variable(free.clone()))];
        let mut second: Substitution<Config<Basic>> = Substitution::new();
        for (key,value) in &swap { second.bind(key.clone(),value.lower(&mut ctx)); }
        let composed = ctx.compose(&sigma,&second);
        let combined = ctx.substitute(&composed,&original);
        let expected = graph.reference(&mut ctx,&ids,graph.root(),&[a.substitute(&swap),b.substitute(&swap)]);
        assert_equivalent(&mut ctx,&combined,&expected);
        let generic = ctx.generalize(&original,&[]);
        prop_assert_eq!(generic.quantified(),std::slice::from_ref(&free));
        let argument = a.lower(&mut ctx);
        let instance = ctx.instantiate_at(&generic,&[argument]);
        let expected = graph.reference(&mut ctx,&ids,graph.root(),&[a,args[1].clone()]);
        assert_equivalent(&mut ctx,&instance,&expected);
        let before = counts.issued_variables().len();
        let fresh = ctx.instantiate(&generic);
        let names = counts.issued_variables()[before..].to_vec();
        prop_assert!(!names.is_empty());
        let explained = names.iter().any(|name| {
            let expected = graph.reference(&mut ctx,&ids,graph.root(),&[Type::Variable(name.clone()),args[1].clone()]);
            ctx.is_equivalent(&fresh,&expected)
        });
        prop_assert!(explained);
        let simplified = ctx.simplify(&original);
        assert_equivalent(&mut ctx,&simplified,&original);
        for (i,variable) in [free.clone(),bound].iter().enumerate() {
            let mut replaced = args.clone(); replaced[i] = Type::Bottom;
            let replaced = graph.reference(&mut ctx,&ids,graph.root(),&replaced);
            let expected = !ctx.is_equivalent(&original,&replaced);
            prop_assert_eq!(ctx.is_meaningful(&original,variable),expected);
        }
        let expected: Vec<_> = ctx.free_vars(&original).into_iter().filter(|v| ctx.is_meaningful(&original,v)).collect();
        prop_assert_eq!(ctx.meaningful_vars(&original),expected);
        for (id,definition) in ids.iter().zip(definitions) { prop_assert_eq!(ctx.definition(id),Some(definition)); }
        prop_assert_eq!(counts.definitions(),0);
    }

    #[test]
    fn recursive_inputs_produce_usable_solution_handles(graph in arb_graph()) {
        let (mut ctx,_) = context::<Basic>();
        let ids = graph.register(&mut ctx,0);
        let definitions: Vec<_> = ids.iter().map(|id| ctx.definition(id).unwrap()).collect();
        let args = [Type::Basic(Basic::from_bits(1)),Type::Basic(Basic::from_bits(2))];
        let target = graph.reference(&mut ctx,&ids,graph.root(),&args);
        let variable = Variable::Bound(240);
        let unknown = ctx.var(variable.clone());
        let inputs = [Constraint { subtype: unknown,supertype: target },Constraint { subtype: target,supertype: unknown }];
        let mut cursor = ctx.tally(&inputs,&[]);
        let mut solution = Budget::new().pull(&mut ctx,&mut cursor).expect("unknown := recursive input is a witness");
        let actual = ctx.substitute(solution.substitution(),&unknown);
        assert_equivalent(&mut ctx,&actual,&target);
        let before = solution.substitution().bindings().to_vec();
        let parameters = solution.parameters().to_vec();
        solution.simplify_replacements(&mut ctx);
        prop_assert_eq!(solution.parameters(),parameters);
        solution.cleanup_parameters(&mut ctx);
        prop_assert_eq!(solution.substitution().bindings().len(),before.len());
        for ((key,value),(new_key,new_value)) in before.iter().zip(solution.substitution().bindings()) {
            prop_assert_eq!(key,new_key); assert_equivalent(&mut ctx,value,new_value);
        }
        let (sigma,parameters) = solution.into_parts();
        drop(cursor);
        for choice in [ctx.bottom(),ctx.top()] {
            let mut instantiate: Substitution<Config<Basic>> = Substitution::new();
            for parameter in &parameters { instantiate.bind(parameter.clone(),choice); }
            let solved = ctx.substitute(&sigma,&unknown);
            let actual = ctx.substitute(&instantiate,&solved);
            assert_equivalent(&mut ctx,&actual,&target);
        }
        drop(sigma);
        assert_equivalent(&mut ctx,&actual,&target);
        for (id,definition) in ids.iter().zip(definitions) { prop_assert_eq!(ctx.definition(id),Some(definition)); }
    }
}

#[test]
fn every_guard_supports_a_mutually_recursive_group_with_aliases_and_permutations() {
    for guard in Guard::ALL {
        let node = Node {
            guard,
            target: 1,
            swap: true,
            base: Basic::from_bits(1),
            payload: Type::Variable(Variable::Free(200)),
            open: false,
        };
        let mut other = node.clone();
        other.target = 0;
        let graph = Graph {
            nodes: vec![node, other],
            aliases: 2,
        };
        let (mut ctx, _) = context::<Basic>();
        let ids = graph.register(&mut ctx, 0);
        let args = [
            Type::Basic(Basic::from_bits(1)),
            Type::Basic(Basic::from_bits(2)),
        ];
        let root = graph.reference(&mut ctx, &ids, graph.root(), &args);
        let unfolding = graph.unfold(&mut ctx, &ids, 0, &args);
        assert_equivalent(&mut ctx, &root, &unfolding);
    }
}

#[test]
fn parameters_forwarded_only_through_recursion_can_be_semantically_irrelevant() {
    let graph = Graph {
        nodes: vec![Node {
            guard: Guard::Pair,
            target: 0,
            swap: true,
            base: Basic::from_bits(1),
            payload: Type::Basic(Basic::from_bits(2)),
            open: false,
        }],
        aliases: 1,
    };
    let (mut ctx, _) = context::<Basic>();
    let ids = graph.register(&mut ctx, 0);
    let free = Variable::Free(0);
    let bound = Variable::Bound(0);
    let args = [Type::Variable(free.clone()), Type::Variable(bound.clone())];
    let reference = graph.reference(&mut ctx, &ids, graph.root(), &args);
    assert_eq!(ctx.free_vars(&reference), vec![free.clone()]);
    assert!(!ctx.is_meaningful(&reference, &free));
    assert!(!ctx.is_meaningful(&reference, &bound));
    assert!(ctx.meaningful_vars(&reference).is_empty());
    let generic = ctx.generalize(&reference, &[]);
    assert_eq!(generic.quantified(), &[free]);
    let first = ctx.instantiate_at(&generic, &[ctx.bottom()]);
    let second = ctx.instantiate_at(&generic, &[ctx.top()]);
    assert_equivalent(&mut ctx, &first, &second);
}
