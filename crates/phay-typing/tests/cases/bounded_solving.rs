//! Exhaustive finite input assignments and family images for an explicit grammar
//! of constraints. Input variables range over the four subsets of basic regions
//! 0 and 1. Expected solutions come from independent ground membership models.
//!
//! Restricting each parameter to those basic regions preserves its membership
//! there. A basic value never inspects constructor children, so any family
//! instance whose two outputs are in this domain has an equivalent instance
//! using only these parameter subsets. Missing input bindings are additional
//! independent choices. Thus enumeration covers the bounded images, not merely
//! endpoint samples. Output decoding uses public comparison queries; it is not
//! an independent parser for the library's opaque replacement handles.

use crate::support::config::{Basic, Config, Context, Label, Variable, context};
use crate::support::models::{arrows, data};
use crate::support::solving::drain;
use crate::support::syntax::{Field, Type};
use phay_typing::poly::Substitution;
use phay_typing::tally::{Constraint, TallySolution};
use phay_typing::types::Dnfs;

type Solution = TallySolution<Config<Basic>>;
type Sigma = Substitution<Config<Basic>>;

#[derive(Clone, Copy, Debug)]
enum Oracle {
    Data,
    Arrow,
}

struct Input {
    left: Type,
    right: Type,
    oracle: Oracle,
}

fn basic(mask: u8) -> Type {
    Type::Basic(Basic::from_bits(mask))
}
fn binary(make: fn(Box<Type>, Box<Type>) -> Type, a: Type, b: Type) -> Type {
    make(Box::new(a), Box::new(b))
}
fn c(subtype: Dnfs, supertype: Dnfs) -> Constraint {
    Constraint { subtype, supertype }
}

/// Fifteen templates; enumerate all ordered sequences of length zero, one, or
/// two (241 queries), with the two finite-domain bounds appended to every query.
fn catalog() -> Vec<Input> {
    let x = Type::Variable(Variable::Free(0));
    let y = Type::Variable(Variable::Bound(0));
    let record = |a, b| Type::Record {
        fields: vec![
            Field {
                label: Label(0),
                value: a,
                allows_absence: false,
            },
            Field {
                label: Label(1),
                value: b,
                allows_absence: true,
            },
        ],
        open: false,
    };
    let data = [
        (x.clone(), y.clone()),
        (y.clone(), x.clone()),
        (basic(1), x.clone()),
        (x.clone(), basic(1)),
        (basic(2), y.clone()),
        (y.clone(), basic(2)),
        (
            binary(Type::Intersection, x.clone(), y.clone()),
            Type::Bottom,
        ),
        (basic(3), binary(Type::Union, x.clone(), y.clone())),
        (binary(Type::Difference, x.clone(), y.clone()), basic(1)),
        (binary(Type::Product, x.clone(), y.clone()), Type::Bottom),
        (record(x.clone(), y.clone()), record(basic(1), basic(2))),
        (record(basic(1), Type::Bottom), record(x.clone(), y.clone())),
    ];
    let arrows = [
        (
            binary(Type::Arrow, basic(1), x.clone()),
            binary(Type::Arrow, basic(1), y.clone()),
        ),
        (
            binary(Type::Arrow, x.clone(), basic(1)),
            binary(Type::Arrow, y, basic(1)),
        ),
        (
            binary(Type::Arrow, basic(1), x),
            binary(Type::Arrow, basic(1), basic(2)),
        ),
    ];
    data.into_iter()
        .map(|(left, right)| Input {
            left,
            right,
            oracle: Oracle::Data,
        })
        .chain(arrows.into_iter().map(|(left, right)| Input {
            left,
            right,
            oracle: Oracle::Arrow,
        }))
        .collect()
}

fn expected(inputs: &[&Input]) -> [bool; 16] {
    std::array::from_fn(|index| {
        let bindings = [
            (Variable::Free(0), basic((index / 4) as u8)),
            (Variable::Bound(0), basic((index % 4) as u8)),
        ];
        inputs.iter().all(|input| {
            let a = input.left.substitute(&bindings);
            let b = input.right.substitute(&bindings);
            match input.oracle {
                Oracle::Data => data::compare(&a, &b).0,
                Oracle::Arrow => arrows::compare(&a, &b).0,
            }
        })
    })
}

fn decode(ctx: &mut Context, value: &Dnfs, domain: &[Dnfs; 4]) -> usize {
    assert!(
        ctx.is_subtype(value, &domain[3]),
        "solution escaped its finite basic bound: {}",
        ctx.display(value)
    );
    let mut mask = 0;
    for bit in 0..2 {
        if ctx.is_subtype(&domain[1 << bit], value) {
            mask |= 1 << bit;
        }
    }
    assert!(
        ctx.is_equivalent(value, &domain[mask]),
        "replacement was not a ground subset after assigning all parameters: {}",
        ctx.display(value)
    );
    mask
}

fn image(
    ctx: &mut Context,
    solution: &Solution,
    variables: &[Dnfs; 2],
    domain: &[Dnfs; 4],
    budget: &mut usize,
) -> [bool; 16] {
    let mut knobs = solution.parameters().to_vec();
    for variable in [Variable::Free(0), Variable::Bound(0)] {
        if !solution
            .substitution()
            .bindings()
            .iter()
            .any(|(key, _)| *key == variable)
        {
            knobs.push(variable);
        }
    }
    let combinations = 4usize
        .checked_pow(
            knobs
                .len()
                .try_into()
                .expect("parameter enumeration overflow"),
        )
        .expect("parameter enumeration overflow");
    assert!(
        combinations <= *budget,
        "family-instance enumeration budget exhausted"
    );
    *budget -= combinations;
    let solved = variables.map(|v| ctx.substitute(solution.substitution(), &v));
    let mut result = [false; 16];
    for mut choices in 0..combinations {
        let mut instantiate = Sigma::new();
        for knob in &knobs {
            instantiate.bind(knob.clone(), domain[choices % 4]);
            choices /= 4;
        }
        let values = solved.map(|ty| ctx.substitute(&instantiate, &ty));
        let x = decode(ctx, &values[0], domain);
        let y = decode(ctx, &values[1], domain);
        result[x * 4 + y] = true;
    }
    result
}

#[test]
fn all_bounded_constraint_sequences_have_exact_family_coverage_before_and_after_processing() {
    let catalog = catalog();
    assert_eq!(catalog.len(), 15);
    let selections: Vec<_> = std::iter::once(vec![])
        .chain((0..catalog.len()).map(|i| vec![i]))
        .chain((0..catalog.len()).flat_map(|i| (0..catalog.len()).map(move |j| vec![i, j])))
        .collect();
    assert_eq!(selections.len(), 241);
    for selected in selections {
        let syntax: Vec<_> = selected.iter().map(|i| &catalog[*i]).collect();
        let expected = expected(&syntax);
        let (mut ctx, _) = context::<Basic>();
        let variables = [ctx.var(Variable::Free(0)), ctx.var(Variable::Bound(0))];
        let domain = std::array::from_fn(|mask| ctx.basic(Basic::from_bits(mask as u8)));
        let mut inputs: Vec<_> = syntax
            .iter()
            .map(|input| c(input.left.lower(&mut ctx), input.right.lower(&mut ctx)))
            .collect();
        inputs.extend(variables.map(|variable| c(variable, domain[3])));
        for mode in 0..4 {
            let mut covered = [false; 16];
            let mut budget = 65_536;
            let mut cursor = ctx.tally(&inputs, &[]);
            for mut solution in drain(&mut ctx, &mut cursor) {
                if mode & 1 != 0 {
                    solution.simplify_replacements(&mut ctx);
                }
                if mode & 2 != 0 {
                    solution.cleanup_parameters(&mut ctx);
                }
                let image = image(&mut ctx, &solution, &variables, &domain, &mut budget);
                for i in 0..16 {
                    covered[i] |= image[i];
                }
            }
            assert_eq!(
                covered, expected,
                "templates {selected:?}, processing mode {mode}"
            );
        }
    }
}
