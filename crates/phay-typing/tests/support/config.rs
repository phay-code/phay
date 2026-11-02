//! Consumer configurations independent of the library's internal test fixtures.
//!
//! Identities deliberately implement neither Hash nor Ord. Generated names use
//! separate variants so they cannot collide with names chosen by a test.

use phay_typing::types::{
    DefSource, TypeBasic, TypeConfig, TypeContext, TypeDefId, TypeVar, VarSource,
};
use std::cell::RefCell;
use std::fmt;
use std::marker::PhantomData;
use std::rc::Rc;

/// A subset of four basic values. Empty, overlapping, and contained basic types
/// are all supported by the exact bit-set conjunction predicate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Basic(u8);

impl Basic {
    pub const UNIVERSE: u8 = 0b1111;

    pub fn from_bits(bits: u8) -> Self {
        assert_eq!(bits & !Self::UNIVERSE, 0, "invalid basic-value bits");
        Self(bits)
    }

    pub fn bits(self) -> u8 {
        self.0
    }
}

impl fmt::Display for Basic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Basic({:04b})", self.0)
    }
}

impl TypeBasic for Basic {
    fn conjunction_is_empty(positive: &[&Self], negative: &[&Self]) -> bool {
        let included = positive.iter().fold(Self::UNIVERSE, |bits, ty| bits & ty.0);
        negative.iter().fold(included, |bits, ty| bits & !ty.0) == 0
    }
}

/// A separate family suitable for the public containment helper. Integer is a
/// strict subset of Number; Text is disjoint. Each membership region represents
/// infinitely many values, and no basic type has a finite cover by smaller
/// basic types in this family. Do not use the finite bit-set family with that
/// helper: it permits empty types, partial overlaps, and finite covers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HierarchyBasic {
    Number,
    Integer,
    Text,
}

impl fmt::Display for HierarchyBasic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Number => "Number",
            Self::Integer => "Integer",
            Self::Text => "Text",
        })
    }
}

impl TypeBasic for HierarchyBasic {
    fn conjunction_is_empty(positive: &[&Self], negative: &[&Self]) -> bool {
        Self::containment_conjunction_is_empty(
            positive,
            negative,
            &[Self::Number, Self::Text],
            |a, b| a == b || matches!((a, b), (Self::Integer, Self::Number)),
        )
    }
}

/// Free/bound classification is independent of substitution and solver protection.
/// Generated variables are deliberately non-free.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Variable {
    Free(u8),
    Bound(u8),
    Generated(u64),
}

impl TypeVar for Variable {
    fn is_free(&self) -> bool {
        matches!(self, Self::Free(_))
    }
}

impl fmt::Display for Variable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Free(id) => write!(f, "F{id}"),
            Self::Bound(id) => write!(f, "B{id}"),
            Self::Generated(id) => write!(f, "G{id}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Definition {
    Named(u8),
    Generated(u64),
}

impl TypeDefId for Definition {}

impl fmt::Display for Definition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Named(id) => write!(f, "Named{id}"),
            Self::Generated(id) => write!(f, "Generated{id}"),
        }
    }
}

/// Labels 0 and 1 have the same display text but distinct identities. The Debug
/// representation retains the numeric identity for readable failing cases.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label(pub u8);

impl fmt::Display for Label {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            0 | 1 => f.write_str("field"),
            id => write!(f, "field{id}"),
        }
    }
}

/// Observations of consumer callbacks, not access to library internals. Keep
/// this handle when creating a context to inspect name-source requests later.
#[derive(Clone, Debug, Default)]
pub struct SourceCounts {
    variables: Rc<RefCell<Vec<Variable>>>,
    definitions: Rc<RefCell<Vec<Definition>>>,
}

impl SourceCounts {
    pub fn variables(&self) -> u64 {
        self.variables
            .borrow()
            .len()
            .try_into()
            .expect("test variable IDs exhausted")
    }

    /// Actual names returned by the consumer source, including non-free names.
    /// Use call-local slices to distinguish instances without inspecting types
    /// or assuming which generated names the library requests internally.
    pub fn issued_variables(&self) -> Vec<Variable> {
        self.variables.borrow().clone()
    }

    pub fn definitions(&self) -> u64 {
        self.definitions
            .borrow()
            .len()
            .try_into()
            .expect("test definition IDs exhausted")
    }

    /// Actual identifiers returned by the consumer source. Tests can inspect
    /// generated definitions through `definition` without guessing their names.
    pub fn issued_definitions(&self) -> Vec<Definition> {
        self.definitions.borrow().clone()
    }
}

pub struct Variables(Rc<RefCell<Vec<Variable>>>);

impl VarSource for Variables {
    type Var = Variable;

    fn fresh(&mut self) -> Variable {
        let mut issued = self.0.borrow_mut();
        let id = issued
            .len()
            .try_into()
            .expect("test variable IDs exhausted");
        let variable = Variable::Generated(id);
        issued.push(variable.clone());
        variable
    }
}

pub struct Definitions(Rc<RefCell<Vec<Definition>>>);

impl DefSource for Definitions {
    type DefId = Definition;

    fn fresh(&mut self) -> Definition {
        let mut issued = self.0.borrow_mut();
        let id = issued
            .len()
            .try_into()
            .expect("test definition IDs exhausted");
        let definition = Definition::Generated(id);
        issued.push(definition.clone());
        definition
    }
}

pub struct Config<B>(PhantomData<B>);

impl<B: TypeBasic> TypeConfig for Config<B> {
    type Label = Label;
    type Var = Variable;
    type Basic = B;
    type DefId = Definition;
    type Vars = Variables;
    type Defs = Definitions;
}

pub type Context<B = Basic> = TypeContext<Config<B>>;

/// Creates an independent context and observations of its two name sources.
pub fn context<B: TypeBasic>() -> (Context<B>, SourceCounts) {
    let counts = SourceCounts::default();
    let context = TypeContext::new(
        Variables(counts.variables.clone()),
        Definitions(counts.definitions.clone()),
    );
    (context, counts)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bit_set_predicate_matches_direct_membership() {
        for a in 0..=Basic::UNIVERSE {
            for b in 0..=Basic::UNIVERSE {
                for excluded in 0..=Basic::UNIVERSE {
                    let a = Basic::from_bits(a);
                    let b = Basic::from_bits(b);
                    let excluded = Basic::from_bits(excluded);
                    let contains = |ty: Basic, value: u8| ty.bits() & (1u8 << value) != 0;
                    let empty = (0..4).all(|value| {
                        !(contains(a, value) && contains(b, value) && !contains(excluded, value))
                    });
                    assert_eq!(Basic::conjunction_is_empty(&[&a, &b], &[&excluded]), empty);
                }
            }
        }
        assert!(!Basic::conjunction_is_empty(&[], &[]));
        assert!(Basic::conjunction_is_empty(
            &[],
            &[&Basic::from_bits(Basic::UNIVERSE)]
        ));
    }

    #[test]
    fn hierarchy_predicate_matches_its_three_membership_regions() {
        use HierarchyBasic::{Integer, Number, Text};
        let family = [Number, Integer, Text];
        let contains = |ty: &HierarchyBasic, region| match ty {
            Number => region == 0 || region == 1,
            Integer => region == 0,
            Text => region == 2,
        };
        for positive in 0..8 {
            for negative in 0..8 {
                let selected = |mask| {
                    family
                        .iter()
                        .enumerate()
                        .filter_map(move |(i, ty)| (mask & (1 << i) != 0).then_some(ty))
                        .collect::<Vec<_>>()
                };
                let positive = selected(positive);
                let negative = selected(negative);
                let empty = (0..3).all(|region| {
                    !positive.iter().all(|ty| contains(ty, region))
                        || negative.iter().any(|ty| contains(ty, region))
                });
                assert_eq!(
                    HierarchyBasic::conjunction_is_empty(&positive, &negative),
                    empty
                );
            }
        }
        let (mut ctx, counts) = context::<HierarchyBasic>();
        let _ = ctx.basic(Number);
        assert_eq!((counts.variables(), counts.definitions()), (0, 0));
    }

    #[test]
    fn generated_names_are_observable_and_separate_from_consumer_names() {
        let (mut ctx, counts) = context::<Basic>();
        let free = Variable::Free(0);
        let bound = Variable::Bound(0);
        let body = ctx.var(free.clone());
        let _ = ctx.var(bound.clone());
        ctx.define(Definition::Named(0), vec![free.clone()], body);
        assert_eq!((counts.variables(), counts.definitions()), (0, 0));
        let first = ctx.fresh_var();
        let second = ctx.fresh_var();
        assert_ne!(first, second);
        assert_ne!(first, free);
        assert_ne!(first, bound);
        assert_eq!(counts.issued_variables(), vec![first.clone(), second]);
        assert!(!first.is_free());
        assert!(free.is_free());
        assert!(!bound.is_free());
        let first = ctx.fresh_def_id();
        let second = ctx.fresh_def_id();
        assert_ne!(first, second);
        assert_ne!(first, Definition::Named(0));
        assert_eq!(counts.issued_definitions(), vec![first, second]);
        assert_eq!((counts.variables(), counts.definitions()), (2, 2));
    }

    #[test]
    fn label_display_does_not_define_identity() {
        assert_ne!(Label(0), Label(1));
        assert_eq!(Label(0).to_string(), Label(1).to_string());
    }
}
