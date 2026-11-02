//! Construction, dependency/arity errors, name reservation, and public data
//! traits. Unsupported cross-context use and noncontractive graphs are not
//! rejection tests. Panic checks force resolution only where it is necessary.

use crate::support::checks::assert_equivalent;
use crate::support::config::{Basic, Definition, Label, Variable, context};
use crate::support::solving::Budget;
use phay_typing::bdd::BddContext;
use phay_typing::poly::Substitution;
use phay_typing::tally::Constraint;
use phay_typing::types::{
    DefSource, FieldType, RecordOpenness, RecordOperationError, TypeConfig, TypeContext, VarSource,
};
use std::cell::Cell;
use std::collections::VecDeque;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::rc::Rc;

fn panics(action: impl FnOnce()) {
    assert!(catch_unwind(AssertUnwindSafe(action)).is_err());
}

struct Variables(u64);
impl VarSource for Variables {
    type Var = Variable;
    fn fresh(&mut self) -> Variable {
        self.0 += 1;
        Variable::Generated(1000 + self.0)
    }
}
struct Definitions {
    ids: VecDeque<Definition>,
    calls: Rc<Cell<usize>>,
}
impl DefSource for Definitions {
    type DefId = Definition;
    fn fresh(&mut self) -> Definition {
        self.calls.set(self.calls.get() + 1);
        self.ids.pop_front().expect("unexpected source request")
    }
}
struct Scripted;
impl TypeConfig for Scripted {
    type Var = Variable;
    type Basic = Basic;
    type Label = Label;
    type DefId = Definition;
    type Vars = Variables;
    type Defs = Definitions;
}
fn scripted(ids: Vec<Definition>) -> (TypeContext<Scripted>, Rc<Cell<usize>>) {
    let calls = Rc::new(Cell::new(0));
    let ctx = TypeContext::new(
        Variables(0),
        Definitions {
            ids: ids.into(),
            calls: calls.clone(),
        },
    );
    (ctx, calls)
}

#[test]
fn generated_definition_ids_reserve_names_and_reject_every_kind_of_collision() {
    for mode in 0..3 {
        let id = Definition::Named(0);
        let next = Definition::Named(1);
        let script = if mode == 0 {
            vec![id.clone(), id.clone(), id.clone(), next.clone()]
        } else {
            vec![id.clone(), id.clone(), next.clone()]
        };
        let (mut ctx, calls) = scripted(script);
        assert_eq!(calls.get(), 0);
        let basic = ctx.basic(Basic::from_bits(1));
        match mode {
            0 => {
                assert_eq!(ctx.fresh_def_id(), id);
                assert!(ctx.definition(&id).is_none());
            }
            1 => ctx.define(id.clone(), vec![], basic),
            2 => {
                ctx.reference(id.clone(), vec![]);
                assert!(ctx.definition(&id).is_none());
            }
            _ => unreachable!(),
        }
        let before = ctx.definition(&id);
        panics(|| {
            ctx.fresh_def_id();
        });
        assert_eq!(ctx.definition(&id), before);
        assert_eq!(calls.get(), if mode == 0 { 2 } else { 1 });
        // Rejection must not erase the old reservation/registration/reference.
        panics(|| {
            ctx.fresh_def_id();
        });
        assert_eq!(ctx.definition(&id), before);
        assert_eq!(ctx.fresh_def_id(), next);
        assert!(ctx.definition(&next).is_none());
        // Reservation is not registration: it is still valid to define the ID.
        ctx.define(id.clone(), vec![], basic);
        let reference = ctx.reference(id, vec![]);
        assert!(ctx.is_equivalent(&reference, &basic));
    }
}

#[test]
fn all_ids_in_a_generated_mutual_group_can_be_reserved_before_bodies_exist() {
    let (mut ctx, counts) = context::<Basic>();
    let first = ctx.fresh_def_id();
    let second = ctx.fresh_def_id();
    assert!(ctx.definition(&first).is_none() && ctx.definition(&second).is_none());
    let a = ctx.reference(first.clone(), vec![]);
    let b = ctx.reference(second.clone(), vec![]);
    let basic = ctx.basic(Basic::from_bits(1));
    let pair = ctx.product(&basic, &b);
    let first_body = ctx.union(&basic, &pair);
    let record = ctx.record([(Label(0), FieldType::required(a))], RecordOpenness::Closed);
    let second_body = ctx.union(&basic, &record);
    ctx.define(first.clone(), vec![], first_body);
    ctx.define(second.clone(), vec![], second_body);
    assert_equivalent(&mut ctx, &a, &first_body);
    assert_equivalent(&mut ctx, &b, &second_body);
    assert_eq!(ctx.definition(&first), Some((vec![], first_body)));
    assert_eq!(ctx.definition(&second), Some((vec![], second_body)));
    assert_eq!(counts.issued_definitions(), vec![first, second]);
}

#[test]
fn failed_capture_validation_preserves_existing_definitions() {
    for variable in [
        Variable::Free(0),
        Variable::Bound(0),
        Variable::Generated(0),
    ] {
        let id = Definition::Named(0);
        let (mut ctx, calls) = scripted(vec![]);
        let old = ctx.basic(Basic::from_bits(1));
        ctx.define(id.clone(), vec![], old);
        let hidden = ctx.var(variable.clone());
        let dead = ctx.product(&hidden, &ctx.bottom());
        let arrow = ctx.arrow(&hidden, &ctx.top());
        let record = ctx.record(
            [(Label(0), FieldType::optional(hidden))],
            RecordOpenness::Closed,
        );
        let dependency = Definition::Named(2);
        ctx.define(dependency.clone(), vec![Variable::Bound(200)], old);
        let argument = ctx.reference(dependency, vec![hidden]);
        for body in [hidden, dead, arrow, record, argument] {
            panics(|| ctx.define(id.clone(), vec![], body));
            assert_eq!(ctx.definition(&id), Some((vec![], old)));
        }
        assert_eq!(calls.get(), 0);
        // The same body is valid with its full dependency declared, including
        // a non-free variable in a semantically empty component.
        ctx.define(id.clone(), vec![variable.clone()], dead);
        assert_eq!(ctx.definition(&id), Some((vec![variable], dead)));
    }
}

#[test]
fn positional_parameters_and_unused_dependencies_are_distinct_from_body_variables() {
    let (mut ctx, _) = context::<Basic>();
    let first = Variable::Bound(200);
    let second = Variable::Free(200);
    let a = ctx.var(first.clone());
    let b = ctx.var(second.clone());
    let body = ctx.product(&a, &b);
    let id = Definition::Named(0);
    ctx.define(id.clone(), vec![first.clone(), second.clone()], body);
    let left = ctx.basic(Basic::from_bits(1));
    let right = ctx.basic(Basic::from_bits(2));
    let reference = ctx.reference(id.clone(), vec![left, right]);
    let expected = ctx.product(&left, &right);
    assert_equivalent(&mut ctx, &reference, &expected);
    let mut list = ctx.definition(&id).unwrap().0;
    list.reverse();
    assert_eq!(
        ctx.definition(&id),
        Some((vec![first.clone(), second], body))
    );

    let ignored = Definition::Named(1);
    ctx.define(ignored.clone(), vec![first], left);
    let variable = Variable::Free(0);
    let argument = ctx.var(variable.clone());
    let reference = ctx.reference(ignored, vec![argument]);
    assert_eq!(ctx.free_vars(&reference), vec![variable.clone()]);
    assert!(!ctx.is_meaningful(&reference, &variable));
    assert!(ctx.meaningful_vars(&reference).is_empty());
    let generic = ctx.generalize(&reference, &[]);
    assert_eq!(generic.quantified(), &[variable]);
    let specialized = ctx.instantiate_at(&generic, &[right]);
    assert_equivalent(&mut ctx, &specialized, &left);
}

#[test]
fn undefined_and_wrong_arity_references_fail_only_when_resolution_is_required() {
    let (mut ctx, _) = context::<Basic>();
    let id = Definition::Named(0);
    let unresolved = ctx.reference(id.clone(), vec![]);
    assert!(ctx.definition(&id).is_none());
    assert!(ctx.is_equivalent(&unresolved, &unresolved));
    let unchanged = ctx.substitute(&Substitution::new(), &unresolved);
    assert_eq!(ctx.free_vars(&unchanged), vec![]);
    panics(|| {
        ctx.is_subtype(&unresolved, &ctx.bottom());
    });
    panics(|| {
        ctx.is_equivalent(&unresolved, &ctx.bottom());
    });
    panics(|| {
        ctx.record_project(&unresolved, &Label(0)).unwrap();
    });
    let mut cursor = ctx.tally(
        &[Constraint {
            subtype: unresolved,
            supertype: ctx.bottom(),
        }],
        &[],
    );
    panics(|| {
        Budget::new().pull(&mut ctx, &mut cursor);
    });
    drop(cursor);
    let body = ctx.basic(Basic::from_bits(1));
    ctx.define(id.clone(), vec![Variable::Bound(200)], body);
    panics(|| {
        ctx.reference(id.clone(), vec![]);
    });
    // This old forward reference has zero arguments. Identity comparison does
    // not validate it, but unfolding must reject its now-known arity mismatch.
    assert!(ctx.is_equivalent(&unresolved, &unresolved));
    assert!(
        ctx.display(&unresolved)
            .to_string()
            .contains(&id.to_string())
    );
    assert!(ctx.tree(&unresolved).to_string().contains(&id.to_string()));
    panics(|| {
        ctx.is_subtype(&unresolved, &ctx.bottom());
    });
    let valid = ctx.reference(id.clone(), vec![ctx.top()]);
    assert_equivalent(&mut ctx, &valid, &body);
    ctx.define(id, vec![], body);
    panics(|| {
        ctx.is_subtype(&valid, &ctx.bottom());
    });
}

#[test]
fn duplicate_record_labels_panic_without_breaking_existing_types() {
    let (mut ctx, counts) = context::<Basic>();
    let value = ctx.basic(Basic::from_bits(1));
    let original = ctx.record(
        [(Label(0), FieldType::required(value))],
        RecordOpenness::Closed,
    );
    panics(|| {
        ctx.record(
            [
                (Label(1), FieldType::required(value)),
                (Label(1), FieldType::optional(value)),
            ],
            RecordOpenness::Open,
        );
    });
    let expected = ctx.record(
        [(Label(0), FieldType::required(value))],
        RecordOpenness::Closed,
    );
    assert_equivalent(&mut ctx, &original, &expected);
    assert_eq!(counts.definitions(), 0);
}

fn hash(value: &impl Hash) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

#[test]
fn public_handles_and_data_traits_need_no_hashable_consumer_identities() {
    let (mut ctx, _) = context::<Basic>();
    let handle = ctx.var(Variable::Free(0));
    let copy = handle;
    let field = FieldType::required(handle);
    assert_eq!(hash(&handle), hash(&copy));
    assert_eq!(field, field.clone());
    assert_eq!(hash(&field), hash(&field.clone()));
    assert_eq!(
        hash(&RecordOpenness::Open),
        hash(&RecordOpenness::Open.clone())
    );
    let constraint = Constraint {
        subtype: handle,
        supertype: ctx.top(),
    };
    assert_eq!(constraint, constraint.clone());
    assert_eq!(
        RecordOperationError::NotRecord,
        RecordOperationError::NotRecord.clone()
    );
    for text in [
        format!("{handle:?}"),
        format!("{field:?}"),
        format!("{constraint:?}"),
        format!("{:?}", RecordOpenness::Open),
        format!("{:?}", RecordOperationError::NotRecord),
    ] {
        assert!(!text.is_empty());
    }
    let mut bdd = BddContext::new();
    let atom = bdd.atom(Label(0));
    assert_eq!(atom, atom.clone());
    assert_eq!(hash(&atom), hash(&atom.clone()));
    assert!(!format!("{atom:?}").is_empty());
}
