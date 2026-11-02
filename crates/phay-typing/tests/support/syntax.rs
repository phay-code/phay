//! Owned finite syntax, separate from context-local library handles. Lowering
//! uses only public constructors and performs no semantic queries. This is
//! input syntax, not an independent subtyping or function-value oracle.

use super::config::{Basic, Context, Label, Variable};
use phay_typing::types::{Dnfs, FieldType, RecordOpenness, TypeBasic};

/// Finite, reference-free types. The basic family is a parameter so the same
/// syntax can exercise both consumer configurations without sharing handles.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type<B: TypeBasic = Basic> {
    Top,
    Bottom,
    Basic(B),
    Variable(Variable),
    Product(Box<Self>, Box<Self>),
    Arrow(Box<Self>, Box<Self>),
    Record { fields: Vec<Field<B>>, open: bool },
    Union(Box<Self>, Box<Self>),
    Intersection(Box<Self>, Box<Self>),
    Complement(Box<Self>),
    Difference(Box<Self>, Box<Self>),
}

/// One explicit record field. Valid generated records have unique labels;
/// shrinking must not merge identities or separate flags from their values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field<B: TypeBasic = Basic> {
    pub label: Label,
    pub value: Type<B>,
    pub allows_absence: bool,
}

impl<B: TypeBasic> Type<B> {
    /// Builds this tree in `ctx`, without depending on its private representation.
    /// Duplicate labels are invalid, just as for the public record constructor.
    pub fn lower(&self, ctx: &mut Context<B>) -> Dnfs {
        match self {
            Self::Top => ctx.top(),
            Self::Bottom => ctx.bottom(),
            Self::Basic(basic) => ctx.basic(basic.clone()),
            Self::Variable(variable) => ctx.var(variable.clone()),
            Self::Product(a, b) => {
                let a = a.lower(ctx);
                let b = b.lower(ctx);
                ctx.product(&a, &b)
            }
            Self::Arrow(a, b) => {
                let a = a.lower(ctx);
                let b = b.lower(ctx);
                ctx.arrow(&a, &b)
            }
            Self::Record { fields, open } => {
                let fields: Vec<_> = fields
                    .iter()
                    .map(|field| {
                        let value = field.value.lower(ctx);
                        let value = if field.allows_absence {
                            FieldType::optional(value)
                        } else {
                            FieldType::required(value)
                        };
                        (field.label.clone(), value)
                    })
                    .collect();
                let openness = if *open {
                    RecordOpenness::Open
                } else {
                    RecordOpenness::Closed
                };
                ctx.record(fields, openness)
            }
            Self::Union(a, b) => {
                let a = a.lower(ctx);
                let b = b.lower(ctx);
                ctx.union(&a, &b)
            }
            Self::Intersection(a, b) => {
                let a = a.lower(ctx);
                let b = b.lower(ctx);
                ctx.intersect(&a, &b)
            }
            Self::Complement(a) => {
                let a = a.lower(ctx);
                ctx.not(&a)
            }
            Self::Difference(a, b) => {
                let a = a.lower(ctx);
                let b = b.lower(ctx);
                ctx.diff(&a, &b)
            }
        }
    }

    /// Direct syntax children, in construction order; no library traversal.
    pub fn children(&self) -> Vec<&Self> {
        match self {
            Self::Product(a, b)
            | Self::Arrow(a, b)
            | Self::Union(a, b)
            | Self::Intersection(a, b)
            | Self::Difference(a, b) => vec![a, b],
            Self::Complement(a) => vec![a],
            Self::Record { fields, .. } => fields.iter().map(|field| &field.value).collect(),
            _ => Vec::new(),
        }
    }

    /// Maximum edge distance from this root to a leaf. Atoms and empty records
    /// have depth zero; reference unfolding is deliberately absent.
    pub fn depth(&self) -> u32 {
        self.children()
            .iter()
            .map(|child| child.depth() + 1)
            .max()
            .unwrap_or(0)
    }

    /// Counts syntax occurrences, not interned library nodes or allocation.
    pub fn node_count(&self) -> usize {
        1 + self
            .children()
            .iter()
            .map(|child| child.node_count())
            .sum::<usize>()
    }

    /// All syntactic variables, including non-free names, deduplicated in
    /// encounter order. This does not decide whether an occurrence matters.
    pub fn variables(&self) -> Vec<Variable> {
        let mut result = Vec::new();
        self.collect_variables(&mut result);
        result
    }

    /// Independent simultaneous tree replacement. Later bindings win; inserted
    /// trees are copied without following other bindings. Unlike library type
    /// operations, this performs no Boolean reduction or semantic comparison.
    pub fn substitute(&self, bindings: &[(Variable, Self)]) -> Self {
        match self {
            Self::Variable(variable) => bindings
                .iter()
                .rev()
                .find(|(key, _)| key == variable)
                .map_or_else(|| self.clone(), |(_, value)| value.clone()),
            Self::Product(a, b) => Self::Product(
                Box::new(a.substitute(bindings)),
                Box::new(b.substitute(bindings)),
            ),
            Self::Arrow(a, b) => Self::Arrow(
                Box::new(a.substitute(bindings)),
                Box::new(b.substitute(bindings)),
            ),
            Self::Record { fields, open } => Self::Record {
                fields: fields
                    .iter()
                    .map(|field| Field {
                        label: field.label.clone(),
                        value: field.value.substitute(bindings),
                        allows_absence: field.allows_absence,
                    })
                    .collect(),
                open: *open,
            },
            Self::Union(a, b) => Self::Union(
                Box::new(a.substitute(bindings)),
                Box::new(b.substitute(bindings)),
            ),
            Self::Intersection(a, b) => Self::Intersection(
                Box::new(a.substitute(bindings)),
                Box::new(b.substitute(bindings)),
            ),
            Self::Complement(a) => Self::Complement(Box::new(a.substitute(bindings))),
            Self::Difference(a, b) => Self::Difference(
                Box::new(a.substitute(bindings)),
                Box::new(b.substitute(bindings)),
            ),
            _ => self.clone(),
        }
    }

    fn collect_variables(&self, result: &mut Vec<Variable>) {
        if let Self::Variable(variable) = self
            && !result.contains(variable)
        {
            result.push(variable.clone());
        }
        for child in self.children() {
            child.collect_variables(result);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::support::config::{HierarchyBasic, context};

    #[test]
    fn lowering_dispatches_every_variant_through_public_constructors() {
        let (mut ctx, counts) = context::<Basic>();
        let basic = Basic::from_bits(0b0011);
        let a = Type::Basic(basic);
        let b = Type::Variable(Variable::Bound(0));
        let left = ctx.basic(basic);
        let right = ctx.var(Variable::Bound(0));
        let pair =
            |make: fn(Box<Type>, Box<Type>) -> Type| make(Box::new(a.clone()), Box::new(b.clone()));
        // Equality checks here test the lowering adapter's dispatch, not
        // semantic canonicalization: both sides make the same constructor call.
        for (syntax, expected) in [
            (Type::Top, ctx.top()),
            (Type::Bottom, ctx.bottom()),
            (a.clone(), left),
            (b.clone(), right),
            (pair(Type::Product), ctx.product(&left, &right)),
            (pair(Type::Arrow), ctx.arrow(&left, &right)),
            (pair(Type::Union), ctx.union(&left, &right)),
            (pair(Type::Intersection), ctx.intersect(&left, &right)),
            (Type::Complement(Box::new(a.clone())), ctx.not(&left)),
            (pair(Type::Difference), ctx.diff(&left, &right)),
        ] {
            assert_eq!(syntax.lower(&mut ctx), expected, "{syntax:?}");
        }
        for open in [false, true] {
            let syntax = Type::Record {
                fields: vec![
                    Field {
                        label: Label(0),
                        value: Type::Basic(basic),
                        allows_absence: false,
                    },
                    Field {
                        label: Label(1),
                        value: Type::Bottom,
                        allows_absence: true,
                    },
                    Field {
                        label: Label(2),
                        value: Type::Top,
                        allows_absence: true,
                    },
                ],
                open,
            };
            let expected = ctx.record(
                [
                    (Label(0), FieldType::required(left)),
                    (Label(1), ctx.absent_field()),
                    (Label(2), FieldType::optional(ctx.top())),
                ],
                if open {
                    RecordOpenness::Open
                } else {
                    RecordOpenness::Closed
                },
            );
            assert_eq!(syntax.lower(&mut ctx), expected);
        }
        assert_eq!((counts.variables(), counts.definitions()), (0, 0));
    }

    #[test]
    fn syntax_traversal_retains_all_variable_identities() {
        let free = Variable::Free(0);
        let bound = Variable::Bound(0);
        let syntax: Type = Type::Product(
            Box::new(Type::Variable(free.clone())),
            Box::new(Type::Record {
                fields: vec![Field {
                    label: Label(0),
                    value: Type::Union(
                        Box::new(Type::Variable(bound.clone())),
                        Box::new(Type::Variable(free.clone())),
                    ),
                    allows_absence: true,
                }],
                open: false,
            }),
        );
        assert_eq!(syntax.depth(), 3);
        assert_eq!(syntax.node_count(), 6);
        assert_eq!(syntax.variables(), vec![free, bound]);
    }

    #[test]
    fn lowering_accepts_the_separate_hierarchical_configuration() {
        let (mut ctx, _) = context::<HierarchyBasic>();
        let syntax = Type::Product(
            Box::new(Type::Basic(HierarchyBasic::Integer)),
            Box::new(Type::Basic(HierarchyBasic::Text)),
        );
        let _ = syntax.lower(&mut ctx);
    }

    #[test]
    fn syntax_replacement_is_simultaneous_and_last_binding_wins() {
        let a = Variable::Free(0);
        let b = Variable::Bound(0);
        let left: Type = Type::Variable(a.clone());
        let right = Type::Variable(b.clone());
        let pair = Type::Product(Box::new(left.clone()), Box::new(right.clone()));
        let swapped = pair.substitute(&[(a.clone(), right.clone()), (b, left.clone())]);
        assert_eq!(
            swapped,
            Type::Product(Box::new(right.clone()), Box::new(left.clone()))
        );
        assert_eq!(
            left.substitute(&[(a.clone(), Type::Top), (a, right.clone())]),
            right
        );
    }
}
