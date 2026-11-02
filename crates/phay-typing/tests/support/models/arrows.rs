//! Exact first-order arrow observations, not a model of nested function types.
//!
//! Domains are basic subsets of regions 0 and 1. Codomains are Boolean formulas
//! over those regions, top, and bottom; everything outside them is one output
//! region. For each of the two input regions, enumerate refusal or acceptance
//! with each subset of the three output regions. Acceptance with no returned
//! values represents divergence. Arrow membership requires coverage of every
//! domain region and no returned output outside the codomain. These 9^2 summaries
//! realize all membership patterns of these arrows, including multiple excluded
//! arrows; they are not a finite sample of total deterministic functions.
//!
//! Outer formulas may combine arrows with basics, top/bottom, and Boolean
//! operations. Four basic representatives and one opaque non-function composite
//! also cover their full-type complements. Variables and nested constructors are
//! rejected, not approximated.

use crate::support::syntax::Type;

fn outputs(ty: &Type) -> u8 {
    match ty {
        Type::Top => 7,
        Type::Bottom => 0,
        Type::Basic(basic) if basic.bits() & !3 == 0 => basic.bits(),
        Type::Union(a, b) => outputs(a) | outputs(b),
        Type::Intersection(a, b) => outputs(a) & outputs(b),
        Type::Difference(a, b) => outputs(a) & !outputs(b),
        Type::Complement(a) => 7 ^ outputs(a),
        _ => panic!("outside the first-order arrow codomain fragment: {ty:?}"),
    }
}

#[derive(Clone, Copy)]
enum Value {
    Basic(u8),
    Composite,
    Function([u8; 2]), // 0 = refused; 1..=8 = accepted output mask + 1.
}

fn validate(ty: &Type) {
    match ty {
        Type::Top | Type::Bottom | Type::Basic(_) => {}
        Type::Arrow(domain, codomain) => {
            let Type::Basic(domain) = &**domain else {
                panic!("arrow-model domains must be basic subsets of 0 and 1");
            };
            assert_eq!(
                domain.bits() & !3,
                0,
                "outside the arrow-model domain fragment"
            );
            outputs(codomain);
        }
        Type::Union(a, b) | Type::Intersection(a, b) | Type::Difference(a, b) => {
            validate(a);
            validate(b);
        }
        Type::Complement(a) => validate(a),
        _ => panic!("outside the first-order arrow-model fragment: {ty:?}"),
    }
}

fn member(ty: &Type, value: Value) -> bool {
    match ty {
        Type::Top => true,
        Type::Bottom => false,
        Type::Basic(basic) => matches!(value, Value::Basic(bit) if basic.bits() & (1 << bit) != 0),
        Type::Arrow(domain, codomain) => {
            let Type::Basic(domain) = &**domain else {
                panic!("arrow-model domains must be basic subsets of 0 and 1");
            };
            assert_eq!(
                domain.bits() & !3,
                0,
                "outside the arrow-model domain fragment"
            );
            let codomain = outputs(codomain);
            let Value::Function(rows) = value else {
                return false;
            };
            rows.into_iter().enumerate().all(|(bit, row)| {
                domain.bits() & (1 << bit) == 0 || (row != 0 && (row - 1) & !codomain == 0)
            })
        }
        Type::Union(a, b) => member(a, value) || member(b, value),
        Type::Intersection(a, b) => member(a, value) && member(b, value),
        Type::Difference(a, b) => member(a, value) && !member(b, value),
        Type::Complement(a) => !member(a, value),
        _ => panic!("outside the first-order arrow-model fragment: {ty:?}"),
    }
}

pub fn compare(a: &Type, b: &Type) -> (bool, bool) {
    validate(a);
    validate(b);
    let values = (0..4)
        .map(Value::Basic)
        .chain([Value::Composite])
        .chain((0..9).flat_map(|a| (0..9).map(move |b| Value::Function([a, b]))));
    let mut subtype = true;
    let mut equivalent = true;
    for value in values {
        let left = member(a, value);
        let right = member(b, value);
        subtype &= !left || right;
        equivalent &= left == right;
    }
    (subtype, equivalent)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::support::config::Basic;

    #[test]
    fn divergence_and_refusal_are_not_the_same_outcome() {
        let domain = Type::Basic(Basic::from_bits(1));
        let diverges = Type::Arrow(Box::new(domain.clone()), Box::new(Type::Bottom));
        assert!(member(&diverges, Value::Function([1, 0])));
        assert!(!member(&diverges, Value::Function([0, 0])));
        assert_eq!(compare(&diverges, &Type::Bottom), (false, false));
        let accepts = Type::Arrow(Box::new(domain), Box::new(Type::Top));
        let functions = Type::Arrow(
            Box::new(Type::Basic(Basic::from_bits(0))),
            Box::new(Type::Bottom),
        );
        assert_eq!(compare(&functions, &accepts), (false, false));
    }

    #[test]
    fn returned_regions_are_sets_not_one_total_function_result() {
        let domain = Type::Basic(Basic::from_bits(1));
        let arrow = |mask| {
            Type::Arrow(
                Box::new(domain.clone()),
                Box::new(Type::Basic(Basic::from_bits(mask))),
            )
        };
        let split = Type::Union(Box::new(arrow(1)), Box::new(arrow(2)));
        assert!(member(&arrow(3), Value::Function([4, 0])));
        assert!(!member(&split, Value::Function([4, 0])));
        assert_eq!(compare(&arrow(3), &split), (false, false));
    }

    #[test]
    #[should_panic(expected = "outside the first-order arrow-model fragment")]
    fn unsupported_syntax_is_rejected_even_in_an_unused_boolean_arm() {
        compare(
            &Type::Union(
                Box::new(Type::Top),
                Box::new(Type::Product(Box::new(Type::Top), Box::new(Type::Top))),
            ),
            &Type::Top,
        );
    }
}
