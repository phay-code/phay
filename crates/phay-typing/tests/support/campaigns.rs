//! Version-1 total byte decoders and reusable public-only campaign checks.
//! Missing bytes read as zero; bytes beyond 256 are ignored. Every byte string
//! produces valid bounded inputs, rather than filtering malformed syntax.
//! Input size limits do not preempt library operations. Search/model budget
//! exhaustion remains a failure, never a negative semantic answer.

use super::checks::assert_equivalent;
use super::config::{Basic, Config, Context, Label, Variable, context};
use super::models::{arrows, data};
use super::recursive::{Graph, Guard, Node};
use super::solving::drain;
use super::syntax::{Field, Type};
use phay_typing::bdd::{Bdd, BddContext};
use phay_typing::poly::Substitution;
use phay_typing::tally::{Constraint, TallySolution};
use phay_typing::types::{Dnfs, RecordOpenness};

struct Bytes<'a> {
    data: &'a [u8],
    position: usize,
}
impl<'a> Bytes<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self {
            data: &data[..data.len().min(256)],
            position: 0,
        }
    }
    fn byte(&mut self) -> u8 {
        let value = self.data.get(self.position).copied().unwrap_or(0);
        self.position += 1;
        value
    }
}

fn basic(mask: u8) -> Type {
    Type::Basic(Basic::from_bits(mask & 15))
}

/// Ground data: depth two, two labels, at most seven syntax occurrences.
fn ground(bytes: &mut Bytes<'_>, depth: usize) -> Type {
    let tag = bytes.byte() % if depth == 0 { 3 } else { 9 };
    match tag {
        0 => Type::Top,
        1 => Type::Bottom,
        2 => basic(bytes.byte()),
        3 => Type::Product(
            Box::new(ground(bytes, depth - 1)),
            Box::new(ground(bytes, depth - 1)),
        ),
        4 => {
            let flags = bytes.byte();
            let fields = (0..2)
                .filter(|i| flags & (1 << i) != 0)
                .map(|i| Field {
                    label: Label(i),
                    value: ground(bytes, depth - 1),
                    allows_absence: flags & (4 << i) != 0,
                })
                .collect();
            Type::Record {
                fields,
                open: flags & 16 != 0,
            }
        }
        5 => Type::Union(
            Box::new(ground(bytes, depth - 1)),
            Box::new(ground(bytes, depth - 1)),
        ),
        6 => Type::Intersection(
            Box::new(ground(bytes, depth - 1)),
            Box::new(ground(bytes, depth - 1)),
        ),
        7 => Type::Complement(Box::new(ground(bytes, depth - 1))),
        8 => Type::Difference(
            Box::new(ground(bytes, depth - 1)),
            Box::new(ground(bytes, depth - 1)),
        ),
        _ => unreachable!(),
    }
}

/// First-order arrows with two outer Boolean levels, matching the arrow oracle.
fn flat_arrow(bytes: &mut Bytes<'_>, depth: usize) -> Type {
    let tag = bytes.byte() % if depth == 0 { 4 } else { 8 };
    match tag {
        0 => Type::Top,
        1 => Type::Bottom,
        2 => basic(bytes.byte()),
        3 => {
            let domain = bytes.byte() & 3;
            let output = bytes.byte() & 7;
            let codomain = if output & 4 == 0 {
                basic(output)
            } else {
                Type::Complement(Box::new(basic(3 ^ (output & 3))))
            };
            Type::Arrow(Box::new(basic(domain)), Box::new(codomain))
        }
        4 => Type::Union(
            Box::new(flat_arrow(bytes, depth - 1)),
            Box::new(flat_arrow(bytes, depth - 1)),
        ),
        5 => Type::Intersection(
            Box::new(flat_arrow(bytes, depth - 1)),
            Box::new(flat_arrow(bytes, depth - 1)),
        ),
        6 => Type::Difference(
            Box::new(flat_arrow(bytes, depth - 1)),
            Box::new(flat_arrow(bytes, depth - 1)),
        ),
        7 => Type::Complement(Box::new(flat_arrow(bytes, depth - 1))),
        _ => unreachable!(),
    }
}

fn evaluate(ctx: &BddContext<Label>, node: Bdd, assignment: u8) -> bool {
    if node == ctx.top() {
        return true;
    }
    if node == ctx.bottom() {
        return false;
    }
    let bit = ctx.node_atom(node).0;
    assert!(bit < 3);
    let branch = if assignment & (1 << bit) != 0 {
        ctx.high(node)
    } else {
        ctx.low(node)
    };
    evaluate(ctx, branch, assignment) || evaluate(ctx, ctx.lazy(node), assignment)
}

fn bdd(bytes: &mut Bytes<'_>) {
    let mut ctx = BddContext::new();
    let mut values = vec![(ctx.bottom(), 0u8), (ctx.top(), 255)];
    for (i, mask) in [0b10101010, 0b11001100, 0b11110000].into_iter().enumerate() {
        values.push((ctx.atom(Label(i as u8)), mask));
    }
    for _ in 0..1 + bytes.byte() % 24 {
        let (a, a_bits) = values[bytes.byte() as usize % values.len()];
        let (b, b_bits) = values[bytes.byte() as usize % values.len()];
        let (result, expected) = match bytes.byte() % 5 {
            0 => (ctx.union(a, b), a_bits | b_bits),
            1 => (ctx.intersect(a, b), a_bits & b_bits),
            2 => (ctx.diff(a, b), a_bits & !b_bits),
            3 => (ctx.not(a), !a_bits),
            _ => (ctx.normalize(a), a_bits),
        };
        for assignment in 0..8 {
            assert_eq!(
                evaluate(&ctx, result, assignment),
                expected & (1 << assignment) != 0
            );
        }
        values.push((result, expected));
    }
}

pub fn finite(input: &[u8]) {
    let mut bytes = Bytes::new(input);
    let mode = bytes.byte() % 3;
    if mode == 2 {
        bdd(&mut bytes);
        return;
    }
    let (a, b, expected) = if mode == 0 {
        let a = ground(&mut bytes, 2);
        let b = ground(&mut bytes, 2);
        let expected = data::compare(&a, &b);
        (a, b, expected)
    } else {
        let a = flat_arrow(&mut bytes, 2);
        let b = flat_arrow(&mut bytes, 2);
        let expected = arrows::compare(&a, &b);
        (a, b, expected)
    };
    let (mut ctx, _) = context::<Basic>();
    let a = a.lower(&mut ctx);
    let b = b.lower(&mut ctx);
    assert_eq!(ctx.is_subtype(&a, &b), expected.0);
    assert_eq!(ctx.is_equivalent(&a, &b), expected.1);
    let simplified = ctx.simplify(&a);
    assert_eq!(ctx.is_subtype(&simplified, &b), expected.0);
    assert_equivalent(&mut ctx, &a, &simplified);
}

fn leaf(bytes: &mut Bytes<'_>) -> Type {
    match bytes.byte() % 5 {
        0 => Type::Top,
        1 => Type::Bottom,
        2 => basic(bytes.byte() & 3),
        3 => Type::Variable(Variable::Free(0)),
        _ => Type::Variable(Variable::Bound(0)),
    }
}

/// Flat data/Boolean constraints; input variables are bounded to Basic(0011).
/// Typed arrows have a separate oracle campaign, not this constraint grammar.
fn operand(bytes: &mut Bytes<'_>) -> Type {
    match bytes.byte() % 8 {
        0 => leaf(bytes),
        1 => Type::Product(Box::new(leaf(bytes)), Box::new(leaf(bytes))),
        2 => {
            let flags = bytes.byte();
            Type::Record {
                fields: (0..2)
                    .map(|i| Field {
                        label: Label(i),
                        value: leaf(bytes),
                        allows_absence: flags & (1 << i) != 0,
                    })
                    .collect(),
                open: flags & 4 != 0,
            }
        }
        3 => Type::Union(Box::new(leaf(bytes)), Box::new(leaf(bytes))),
        4 => Type::Intersection(Box::new(leaf(bytes)), Box::new(leaf(bytes))),
        5 => Type::Complement(Box::new(leaf(bytes))),
        6 => Type::Difference(Box::new(leaf(bytes)), Box::new(leaf(bytes))),
        _ => leaf(bytes),
    }
}

fn mask(ctx: &mut Context, ty: &Dnfs, domain: &[Dnfs; 4]) -> usize {
    assert!(ctx.is_subtype(ty, &domain[3]));
    let result = usize::from(ctx.is_subtype(&domain[1], ty))
        | (usize::from(ctx.is_subtype(&domain[2], ty)) << 1);
    assert!(
        ctx.is_equivalent(ty, &domain[result]),
        "unassigned variable or non-ground replacement"
    );
    result
}

fn image(
    ctx: &mut Context,
    solution: &TallySolution<Config<Basic>>,
    domain: &[Dnfs; 4],
    budget: &mut usize,
) -> [bool; 16] {
    let mut knobs = solution.parameters().to_vec();
    let variables = [Variable::Free(0), Variable::Bound(0)];
    for variable in &variables {
        if !solution
            .substitution()
            .bindings()
            .iter()
            .any(|(key, _)| key == variable)
        {
            knobs.push(variable.clone());
        }
    }
    let combinations = 4usize
        .checked_pow(knobs.len().try_into().unwrap())
        .expect("instance budget overflow");
    assert!(combinations <= *budget, "family-instance budget exhausted");
    *budget -= combinations;
    let roots = variables.map(|v| {
        let ty = ctx.var(v);
        ctx.substitute(solution.substitution(), &ty)
    });
    let mut image = [false; 16];
    for mut choices in 0..combinations {
        let mut sigma = Substitution::new();
        for knob in &knobs {
            sigma.bind(knob.clone(), domain[choices % 4]);
            choices /= 4;
        }
        let values = roots.map(|ty| ctx.substitute(&sigma, &ty));
        let x = mask(ctx, &values[0], domain);
        let y = mask(ctx, &values[1], domain);
        image[x * 4 + y] = true;
    }
    image
}

pub fn solver(input: &[u8]) {
    let mut bytes = Bytes::new(input);
    let mode = bytes.byte();
    let syntax: Vec<_> = (0..bytes.byte() % 3)
        .map(|_| (operand(&mut bytes), operand(&mut bytes)))
        .collect();
    let expected: [bool; 16] = std::array::from_fn(|i| {
        let bindings = [
            (Variable::Free(0), basic((i / 4) as u8)),
            (Variable::Bound(0), basic((i % 4) as u8)),
        ];
        syntax
            .iter()
            .all(|(a, b)| data::compare(&a.substitute(&bindings), &b.substitute(&bindings)).0)
    });
    let (mut ctx, _) = context::<Basic>();
    let domain = std::array::from_fn(|i| ctx.basic(Basic::from_bits(i as u8)));
    let mut inputs: Vec<_> = syntax
        .iter()
        .map(|(a, b)| Constraint {
            subtype: a.lower(&mut ctx),
            supertype: b.lower(&mut ctx),
        })
        .collect();
    for variable in [Variable::Free(0), Variable::Bound(0)] {
        inputs.push(Constraint {
            subtype: ctx.var(variable),
            supertype: domain[3],
        });
    }
    let mut cursor = ctx.tally(&inputs, &[]);
    let mut covered = [false; 16];
    let mut before_budget = 65_536;
    let mut after_budget = 65_536;
    for mut solution in drain(&mut ctx, &mut cursor) {
        let before = image(&mut ctx, &solution, &domain, &mut before_budget);
        if mode & 1 != 0 {
            solution.simplify_replacements(&mut ctx);
        }
        if mode & 2 != 0 {
            solution.cleanup_parameters(&mut ctx);
        }
        let after = image(&mut ctx, &solution, &domain, &mut after_budget);
        assert_eq!(
            before, after,
            "postprocessing changed a bounded family image"
        );
        for i in 0..16 {
            covered[i] |= after[i];
        }
    }
    assert_eq!(
        covered, expected,
        "bounded solution coverage for {syntax:?}"
    );
}

fn graph(bytes: &mut Bytes<'_>) -> Graph {
    let count = 1 + bytes.byte() as usize % 3;
    let aliases = bytes.byte() as usize % 3;
    let nodes = (0..count)
        .map(|_| {
            let guard = Guard::ALL[bytes.byte() as usize % Guard::ALL.len()];
            let target = bytes.byte() as usize % count;
            let flags = bytes.byte();
            let base = Basic::from_bits(bytes.byte() & 15);
            let payload = match bytes.byte() % 3 {
                0 => basic(bytes.byte()),
                1 => Type::Variable(Variable::Free(200)),
                _ => Type::Complement(Box::new(Type::Variable(Variable::Bound(200)))),
            };
            Node {
                guard,
                target,
                swap: flags & 1 != 0,
                open: flags & 2 != 0,
                base,
                payload,
            }
        })
        .collect();
    Graph { nodes, aliases }
}

pub fn recursive(input: &[u8]) {
    let mut bytes = Bytes::new(input);
    let graph = graph(&mut bytes);
    graph.validate();
    let (mut ctx, counts) = context::<Basic>();
    let ids = graph.register(&mut ctx, 0);
    let renamed = graph.register(&mut ctx, 16);
    let args = [basic(bytes.byte()), basic(bytes.byte())];
    let root = graph.reference(&mut ctx, &ids, graph.root(), &args);
    let unfolded = graph.unfold(&mut ctx, &ids, 0, &args);
    assert_equivalent(&mut ctx, &root, &unfolded);
    let other = graph.reference(&mut ctx, &renamed, graph.root(), &args);
    assert_equivalent(&mut ctx, &root, &other);
    let universe = ctx.basic(Basic::from_bits(15));
    let basic_part = ctx.intersect(&root, &universe);
    let expected = ctx.basic(graph.nodes[0].base);
    assert_equivalent(&mut ctx, &basic_part, &expected);
    let missing_kind = if graph.nodes[0].guard == Guard::Pair {
        ctx.record([], RecordOpenness::Open)
    } else {
        ctx.product(&ctx.top(), &ctx.top())
    };
    assert!(!ctx.is_subtype(&missing_kind, &root));
    assert_eq!(counts.definitions(), 0);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decoders_are_total_and_stay_within_model_and_graph_bounds() {
        for byte in 0..=255 {
            let input = [byte; 256];
            let mut bytes = Bytes::new(&input);
            let ty = ground(&mut bytes, 2);
            assert!(ty.depth() <= 2 && ty.node_count() <= 7);
            data::compare(&ty, &Type::Top);
            let ty = flat_arrow(&mut Bytes::new(&input), 2);
            assert!(ty.depth() <= 4 && ty.node_count() <= 19);
            arrows::compare(&ty, &Type::Top);
            graph(&mut Bytes::new(&input)).validate();
        }
    }

    #[test]
    fn byte_stream_zero_pads_and_ignores_excess_input() {
        let input = [7; 257];
        let mut bytes = Bytes::new(&input);
        for _ in 0..256 {
            assert_eq!(bytes.byte(), 7);
        }
        assert_eq!(bytes.byte(), 0);
        assert_eq!(bytes.byte(), 0);
        assert_eq!(Bytes::new(&[]).byte(), 0);
    }
}
