//! Bounded finite-type generation. Record fields occupy fixed distinct label
//! slots, so ordinary proptest shrinking cannot introduce duplicate labels.
//! Ground-data and first-order arrow strategies also preserve the independent
//! models' fragments. Reference/recursive input generators remain planned work.

use super::config::{Basic, Label, Variable};
use super::syntax::{Field, Type};
use proptest::prelude::*;

/// Hard maximum edge depth. `prop_recursive`'s desired size is only a sampling
/// target; the depth and maximum record arity give the actual structural bound.
pub const MAX_DEPTH: u32 = 3;
pub const MAX_FIELDS: usize = 4;

/// Compound root shapes available explicitly as well as in the mixed strategy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constructor {
    Product,
    Arrow,
    Record,
    Union,
    Intersection,
    Complement,
    Difference,
}

impl Constructor {
    pub const ALL: [Self; 7] = [
        Self::Product,
        Self::Arrow,
        Self::Record,
        Self::Union,
        Self::Intersection,
        Self::Complement,
        Self::Difference,
    ];
}

pub fn arb_basic() -> impl Strategy<Value = Basic> {
    (0..=Basic::UNIVERSE).prop_map(Basic::from_bits)
}

/// Consumer-chosen variables only; generated names remain reserved for sources.
pub fn arb_variable() -> impl Strategy<Value = Variable> {
    prop_oneof![
        (0u8..4).prop_map(Variable::Free),
        (0u8..4).prop_map(Variable::Bound)
    ]
}

/// All finite syntax variants, including mixed nesting and full-type complements.
pub fn arb_type() -> BoxedStrategy<Type> {
    finite_type(MAX_DEPTH)
}

/// Smaller mixed operands for laws that combine several trees. Depth two gives
/// at most 21 syntax occurrences per operand; wrapping in a constructor adds a
/// level without excluding any constructor from nested positions.
pub fn arb_operand() -> BoxedStrategy<Type> {
    finite_type(MAX_DEPTH - 1)
}

pub fn arb_bindings() -> impl Strategy<Value = Vec<(Variable, Type)>> {
    prop::collection::vec((arb_variable(), arb_operand()), 0..=4)
}

/// Solver inputs use depth-one operands (at most five occurrences each).
/// Repeated variables can still induce recursive output equations. Keep general
/// random search smaller than the deliberately constructed satisfiable cases.
pub fn arb_solver_operand() -> BoxedStrategy<Type> {
    finite_type(1)
}

/// Zero to three jointly interpreted inequalities, not prefiltered for success.
pub fn arb_constraints() -> impl Strategy<Value = Vec<(Type, Type)>> {
    prop::collection::vec((arb_solver_operand(), arb_solver_operand()), 0..=3)
}

/// Ground data syntax for the independent model: no variables or typed arrows,
/// depth two, and two fixed record labels. Functions remain observable through
/// top/complement even though this fragment cannot constrain their behavior.
pub fn arb_ground_data() -> BoxedStrategy<Type> {
    let leaf = prop_oneof![
        Just(Type::Top),
        Just(Type::Bottom),
        arb_basic().prop_map(Type::Basic)
    ];
    leaf.prop_recursive(2, 16, 2, |inner| {
        let field = prop::option::of((inner.clone(), any::<bool>()));
        prop_oneof![
            (inner.clone(), inner.clone())
                .prop_map(|(a, b)| Type::Product(Box::new(a), Box::new(b))),
            (prop::array::uniform2(field), any::<bool>()).prop_map(|(slots, open)| Type::Record {
                fields: slots
                    .into_iter()
                    .enumerate()
                    .filter_map(|(i, field)| field.map(|(value, allows_absence)| Field {
                        label: Label(i as u8),
                        value,
                        allows_absence
                    }))
                    .collect(),
                open,
            }),
            compound(inner.clone(), Constructor::Union),
            compound(inner.clone(), Constructor::Intersection),
            compound(inner.clone(), Constructor::Difference),
            compound(inner, Constructor::Complement),
        ]
    })
    .boxed()
}

/// First-order arrows with basic two-region domains, Boolean basic codomains,
/// and outer Boolean nesting. No constructor component can shrink into a type
/// outside the arrow model's declared fragment.
pub fn arb_flat_arrow_formula() -> BoxedStrategy<Type> {
    let codomain = prop_oneof![
        Just(Type::Top),
        Just(Type::Bottom),
        (0u8..4).prop_map(|bits| Type::Basic(Basic::from_bits(bits))),
        (0u8..4).prop_map(|bits| Type::Complement(Box::new(Type::Basic(Basic::from_bits(bits))))),
    ];
    let arrow = (0u8..4, codomain).prop_map(|(domain, codomain)| {
        Type::Arrow(
            Box::new(Type::Basic(Basic::from_bits(domain))),
            Box::new(codomain),
        )
    });
    prop_oneof![4 => arrow, 1 => Just(Type::Top), 1 => Just(Type::Bottom), 1 => arb_basic().prop_map(Type::Basic)]
        .prop_recursive(2,16,2,|inner| prop_oneof![
            compound(inner.clone(),Constructor::Union),
            compound(inner.clone(),Constructor::Intersection),
            compound(inner.clone(),Constructor::Difference),
            compound(inner,Constructor::Complement),
        ]).boxed()
}

/// Every root is visited in each property case, rather than hoping a randomly
/// selected root covers it. The supplied operands occupy constructor components
/// and field values. Include both record defaults and both variable classes.
pub fn constructor_cases(a: &Type, b: &Type) -> Vec<Type> {
    let pair =
        |make: fn(Box<Type>, Box<Type>) -> Type| make(Box::new(a.clone()), Box::new(b.clone()));
    let fields = vec![
        Field {
            label: Label(0),
            value: a.clone(),
            allows_absence: false,
        },
        Field {
            label: Label(1),
            value: b.clone(),
            allows_absence: true,
        },
    ];
    vec![
        Type::Top,
        Type::Bottom,
        Type::Basic(Basic::from_bits(0b0101)),
        Type::Variable(Variable::Free(0)),
        Type::Variable(Variable::Bound(0)),
        pair(Type::Product),
        pair(Type::Arrow),
        Type::Record {
            fields: fields.clone(),
            open: false,
        },
        Type::Record { fields, open: true },
        pair(Type::Union),
        pair(Type::Intersection),
        Type::Complement(Box::new(a.clone())),
        pair(Type::Difference),
    ]
}

/// Forces a compound root without filtering random cases. The overall depth
/// bound is unchanged; nested children still use the complete finite strategy.
pub fn arb_rooted_type(root: Constructor) -> BoxedStrategy<Type> {
    compound(finite_type(MAX_DEPTH - 1), root)
}

fn finite_type(depth: u32) -> BoxedStrategy<Type> {
    let leaf = prop_oneof![
        Just(Type::Top),
        Just(Type::Bottom),
        arb_basic().prop_map(Type::Basic),
        arb_variable().prop_map(Type::Variable),
    ];
    leaf.prop_recursive(depth, 48, MAX_FIELDS as u32, |inner| {
        prop_oneof![
            compound(inner.clone(), Constructor::Product),
            compound(inner.clone(), Constructor::Arrow),
            compound(inner.clone(), Constructor::Record),
            compound(inner.clone(), Constructor::Union),
            compound(inner.clone(), Constructor::Intersection),
            compound(inner.clone(), Constructor::Complement),
            compound(inner, Constructor::Difference),
        ]
    })
    .boxed()
}

fn compound(inner: BoxedStrategy<Type>, root: Constructor) -> BoxedStrategy<Type> {
    match root {
        Constructor::Complement => inner.prop_map(|ty| Type::Complement(Box::new(ty))).boxed(),
        Constructor::Record => {
            let slot = prop::option::of((inner, any::<bool>()));
            (prop::array::uniform::<_, MAX_FIELDS>(slot), any::<bool>())
                .prop_map(|(slots, open)| {
                    let fields = slots
                        .into_iter()
                        .enumerate()
                        .filter_map(|(id, slot)| {
                            slot.map(|(value, allows_absence)| Field {
                                label: Label(id as u8),
                                value,
                                allows_absence,
                            })
                        })
                        .collect();
                    Type::Record { fields, open }
                })
                .boxed()
        }
        root => (inner.clone(), inner)
            .prop_map(move |(a, b)| {
                let a = Box::new(a);
                let b = Box::new(b);
                match root {
                    Constructor::Product => Type::Product(a, b),
                    Constructor::Arrow => Type::Arrow(a, b),
                    Constructor::Union => Type::Union(a, b),
                    Constructor::Intersection => Type::Intersection(a, b),
                    Constructor::Difference => Type::Difference(a, b),
                    _ => unreachable!("unary and record roots handled separately"),
                }
            })
            .boxed(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::support::checks::config;
    use crate::support::config::context;
    use proptest::strategy::ValueTree;
    use proptest::test_runner::TestRunner;

    fn assert_valid(ty: &Type) {
        assert!(ty.depth() <= MAX_DEPTH, "{ty:?}");
        let maximum_nodes: usize = (0..=MAX_DEPTH).map(|depth| MAX_FIELDS.pow(depth)).sum();
        assert!(ty.node_count() <= maximum_nodes, "{ty:?}");
        match ty {
            Type::Record { fields, .. } => {
                assert!(fields.len() <= MAX_FIELDS);
                for (i, field) in fields.iter().enumerate() {
                    assert!(!fields[..i].iter().any(|known| known.label == field.label));
                }
            }
            Type::Variable(variable) => assert!(matches!(
                variable,
                Variable::Free(0..=3) | Variable::Bound(0..=3)
            )),
            Type::Basic(basic) => assert_eq!(basic.bits() & !Basic::UNIVERSE, 0),
            _ => {}
        }
        for child in ty.children() {
            assert_valid(child);
        }
    }

    fn has_root(ty: &Type, root: Constructor) -> bool {
        matches!(
            (ty, root),
            (Type::Product(..), Constructor::Product)
                | (Type::Arrow(..), Constructor::Arrow)
                | (Type::Record { .. }, Constructor::Record)
                | (Type::Union(..), Constructor::Union)
                | (Type::Intersection(..), Constructor::Intersection)
                | (Type::Complement(..), Constructor::Complement)
                | (Type::Difference(..), Constructor::Difference)
        )
    }

    proptest! {
        #![proptest_config(config("tests/proptest-regressions/strategies.txt"))]

        #[test]
        fn generated_finite_syntax_is_valid_and_constructible(ty in arb_type()) {
            assert_valid(&ty);
            let (mut ctx, counts) = context::<Basic>();
            let lowered = ty.lower(&mut ctx);
            // Smoke-test handle ownership without asking the implementation to
            // validate its own semantic answers. These are not subtype tests.
            prop_assert!(!ctx.display(&lowered).to_string().is_empty());
            prop_assert_eq!((counts.variables(), counts.definitions()), (0, 0));
        }
    }

    #[test]
    fn mixed_strategy_stays_valid_during_shrinking_and_backtracking() {
        let mut runner = TestRunner::deterministic();
        for _ in 0..32 {
            let mut tree = arb_type().new_tree(&mut runner).unwrap();
            for step in 0..128 {
                assert_valid(&tree.current());
                if !tree.simplify() {
                    break;
                }
                assert_valid(&tree.current());
                if step % 3 == 0 {
                    tree.complicate();
                    assert_valid(&tree.current());
                }
            }
        }
    }

    #[test]
    fn constraint_bounds_survive_shrinking_and_backtracking() {
        let check = |inputs: Vec<(Type, Type)>| {
            assert!(inputs.len() <= 3);
            for (a, b) in inputs {
                for ty in [a, b] {
                    assert_valid(&ty);
                    assert!(ty.depth() <= 1);
                    assert!(ty.node_count() <= 5);
                }
            }
        };
        let mut runner = TestRunner::deterministic();
        for _ in 0..32 {
            let mut tree = arb_constraints().new_tree(&mut runner).unwrap();
            for step in 0..128 {
                check(tree.current());
                if !tree.simplify() {
                    break;
                }
                check(tree.current());
                if step % 3 == 0 {
                    tree.complicate();
                    check(tree.current());
                }
            }
        }
    }

    #[test]
    fn independent_model_strategies_preserve_their_fragments_during_shrinking() {
        use crate::support::models::{arrows, data};
        let mut runner = TestRunner::deterministic();
        for (strategy, arrow) in [(arb_ground_data(), false), (arb_flat_arrow_formula(), true)] {
            for _ in 0..32 {
                let mut tree = strategy.new_tree(&mut runner).unwrap();
                let check = |ty: Type| {
                    if arrow {
                        assert!(ty.depth() <= 4 && ty.node_count() <= 19);
                        arrows::compare(&ty, &Type::Top);
                    } else {
                        assert!(ty.depth() <= 2 && ty.node_count() <= 7);
                        data::compare(&ty, &Type::Top);
                    }
                };
                for step in 0..128 {
                    check(tree.current());
                    if !tree.simplify() {
                        break;
                    }
                    check(tree.current());
                    if step % 3 == 0 {
                        tree.complicate();
                        check(tree.current());
                    }
                }
            }
        }
    }

    #[test]
    fn constructor_cases_preserve_operand_bounds_and_include_every_root() {
        let a = Type::Variable(Variable::Free(0));
        let b = Type::Variable(Variable::Bound(0));
        let cases = constructor_cases(&a, &b);
        for ty in &cases {
            assert_valid(ty);
        }
        for root in Constructor::ALL {
            assert!(
                cases.iter().any(|ty| has_root(ty, root)),
                "missing {root:?}"
            );
        }
        assert!(
            cases
                .iter()
                .any(|ty| matches!(ty, Type::Record { open: false, .. }))
        );
        assert!(
            cases
                .iter()
                .any(|ty| matches!(ty, Type::Record { open: true, .. }))
        );
    }

    #[test]
    fn every_compound_root_can_be_forced_and_survives_shrinking() {
        let mut runner = TestRunner::deterministic();
        for root in Constructor::ALL {
            for _ in 0..16 {
                let mut tree = arb_rooted_type(root).new_tree(&mut runner).unwrap();
                for step in 0..128 {
                    let current = tree.current();
                    assert_valid(&current);
                    assert!(has_root(&current, root), "{root:?}: {current:?}");
                    if !tree.simplify() {
                        break;
                    }
                    assert_valid(&tree.current());
                    assert!(has_root(&tree.current(), root));
                    if step % 3 == 0 {
                        tree.complicate();
                        assert_valid(&tree.current());
                        assert!(has_root(&tree.current(), root));
                    }
                }
                let (mut ctx, _) = context::<Basic>();
                let _ = tree.current().lower(&mut ctx);
            }
        }
    }
}
