//! Exact finite observations for variable-free, reference-free data types.
//!
//! A query mentions finitely many component types and record labels. Recursively
//! keep one child value per membership signature, then enumerate pairs and
//! records from those representatives. One extra unmentioned field distinguishes
//! open from closed defaults. Basic values have four membership regions, and
//! functions need one opaque representative because typed arrows are excluded.
//! Boolean operations do not add observations. Induction on constructor depth
//! therefore covers every observable signature, not just shallow sampled values.
//! Budgets fail explicitly; they never convert incomplete enumeration to false.

use crate::support::config::Label;
use crate::support::syntax::Type;

#[derive(Clone, Debug)]
enum Value {
    Basic(u8),
    Pair(Box<Self>, Box<Self>),
    Record(Vec<(Label, Self)>),
    Function,
}

fn member(ty: &Type, value: &Value) -> bool {
    match ty {
        Type::Top => true,
        Type::Bottom => false,
        Type::Basic(basic) => matches!(value, Value::Basic(bit) if basic.bits() & (1 << bit) != 0),
        Type::Product(a, b) => matches!(value, Value::Pair(x,y) if member(a,x) && member(b,y)),
        Type::Record { fields, open } => {
            let Value::Record(values) = value else {
                return false;
            };
            fields.iter().all(|field| {
                values
                    .iter()
                    .find(|(label, _)| *label == field.label)
                    .map_or(field.allows_absence, |(_, v)| member(&field.value, v))
            }) && (*open
                || values
                    .iter()
                    .all(|(label, _)| fields.iter().any(|field| field.label == *label)))
        }
        Type::Union(a, b) => member(a, value) || member(b, value),
        Type::Intersection(a, b) => member(a, value) && member(b, value),
        Type::Complement(a) => !member(a, value),
        Type::Difference(a, b) => member(a, value) && !member(b, value),
        Type::Variable(_) | Type::Arrow(..) => {
            panic!("outside the ground data-model fragment: {ty:?}")
        }
    }
}

/// Stop at constructors: their children are observations for the next recursion
/// level, not additional atoms at the current level.
fn observations<'a>(ty: &'a Type, children: &mut Vec<&'a Type>, labels: &mut Vec<Label>) {
    match ty {
        Type::Product(a, b) => {
            children.push(a);
            children.push(b);
        }
        Type::Record { fields, .. } => {
            for field in fields {
                children.push(&field.value);
                if !labels.contains(&field.label) {
                    labels.push(field.label.clone());
                }
            }
        }
        Type::Union(a, b) | Type::Intersection(a, b) | Type::Difference(a, b) => {
            observations(a, children, labels);
            observations(b, children, labels);
        }
        Type::Complement(a) => observations(a, children, labels),
        Type::Variable(_) | Type::Arrow(..) => {
            panic!("outside the ground data-model fragment: {ty:?}")
        }
        _ => {}
    }
}

struct Partition<'a> {
    types: &'a [&'a Type],
    signatures: Vec<Vec<bool>>,
    values: Vec<Value>,
}

impl Partition<'_> {
    fn insert(&mut self, value: Value, budget: &mut usize) {
        assert!(*budget > 0, "data-model enumeration budget exhausted");
        *budget -= 1;
        let signature = self.types.iter().map(|ty| member(ty, &value)).collect();
        if !self.signatures.contains(&signature) {
            self.signatures.push(signature);
            self.values.push(value);
        }
    }
}

fn records(
    labels: &[Label],
    children: &[Value],
    fields: &mut Vec<(Label, Value)>,
    fresh: Option<&Label>,
    partition: &mut Partition<'_>,
    budget: &mut usize,
) {
    let Some((label, rest)) = labels.split_first() else {
        partition.insert(Value::Record(fields.clone()), budget);
        if let Some(fresh) = fresh {
            fields.push((fresh.clone(), Value::Basic(0)));
            partition.insert(Value::Record(fields.clone()), budget);
            fields.pop();
        }
        return;
    };
    records(rest, children, fields, fresh, partition, budget);
    for value in children {
        fields.push((label.clone(), value.clone()));
        records(rest, children, fields, fresh, partition, budget);
        fields.pop();
    }
}

fn representatives(types: &[&Type], budget: &mut usize) -> Vec<Value> {
    if types.is_empty() {
        return vec![Value::Basic(0)];
    }
    let mut children = Vec::new();
    let mut labels = Vec::new();
    for ty in types {
        observations(ty, &mut children, &mut labels);
    }
    let children = representatives(&children, budget);
    let mut partition = Partition {
        types,
        signatures: Vec::new(),
        values: Vec::new(),
    };
    for bit in 0..4 {
        partition.insert(Value::Basic(bit), budget);
    }
    partition.insert(Value::Function, budget);
    for a in &children {
        for b in &children {
            partition.insert(
                Value::Pair(Box::new(a.clone()), Box::new(b.clone())),
                budget,
            );
        }
    }
    let fresh = (0..=u8::MAX)
        .map(Label)
        .find(|label| !labels.contains(label));
    records(
        &labels,
        &children,
        &mut Vec::new(),
        fresh.as_ref(),
        &mut partition,
        budget,
    );
    partition.values
}

/// Returns containment and equivalence, with no library semantic calls. Every
/// representative denotes a real value and every observable signature occurs.
pub fn compare(a: &Type, b: &Type) -> (bool, bool) {
    let values = representatives(&[a, b], &mut 100_000);
    let subtype = values.iter().all(|v| !member(a, v) || member(b, v));
    let equivalent = values.iter().all(|v| member(a, v) == member(b, v));
    (subtype, equivalent)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::support::config::Basic;
    use crate::support::syntax::Field;

    #[test]
    fn complements_cover_other_kinds_and_deeper_children() {
        let basic = Type::Basic(Basic::from_bits(15));
        assert_eq!(compare(&Type::Top, &basic), (false, false));
        let all_pairs = Type::Product(Box::new(Type::Top), Box::new(Type::Top));
        let basic_pairs = Type::Product(Box::new(basic.clone()), Box::new(basic));
        assert_eq!(compare(&all_pairs, &basic_pairs), (false, false));
        assert_eq!(compare(&basic_pairs, &all_pairs), (true, false));
    }

    #[test]
    fn absence_and_an_unmentioned_label_are_distinct_observations() {
        let closed = Type::Record {
            fields: vec![],
            open: false,
        };
        let open = Type::Record {
            fields: vec![],
            open: true,
        };
        assert_eq!(compare(&open, &closed), (false, false));
        let absent = Type::Record {
            fields: vec![Field {
                label: Label(0),
                value: Type::Bottom,
                allows_absence: true,
            }],
            open: false,
        };
        assert_eq!(compare(&closed, &absent), (true, true));
        let impossible = Type::Record {
            fields: vec![Field {
                label: Label(0),
                value: Type::Bottom,
                allows_absence: false,
            }],
            open: true,
        };
        assert_eq!(compare(&impossible, &Type::Bottom), (true, true));
    }

    #[test]
    #[should_panic(expected = "outside the ground data-model fragment")]
    fn unsupported_components_are_not_silently_approximated() {
        compare(
            &Type::Product(
                Box::new(Type::Top),
                Box::new(Type::Arrow(Box::new(Type::Top), Box::new(Type::Bottom))),
            ),
            &Type::Top,
        );
    }
}
