//! Documented notation and read-only rendering, without canonical spelling or
//! private allocation assertions. BDD node allocation is publicly observable;
//! type rendering instead observes source calls, definitions, and saved handles.

use crate::support::checks::assert_equivalent;
use crate::support::config::{Basic, Config, Definition, Label, Variable, context};
use phay_typing::bdd::{BddContext, Rendered, RenderedTree};
use phay_typing::types::{FieldType, RecordOpenness, RenderedDnfTrees, RenderedDnfs};
use std::collections::HashSet;
use std::panic::{AssertUnwindSafe, catch_unwind};

#[test]
fn type_views_show_notation_and_names_without_unfolding_or_freshening() {
    let (mut ctx, counts) = context::<Basic>();
    let a = ctx.basic(Basic::from_bits(1));
    let b = ctx.basic(Basic::from_bits(2));
    assert_eq!(ctx.display(&a).to_string(), "Basic(0001)");
    assert_eq!(ctx.display(&ctx.bottom()).to_string(), "⊥");
    assert_eq!(ctx.display(&ctx.top()).to_string(), "⊤");
    let variable = ctx.var(Variable::Free(0));
    assert_eq!(ctx.display(&variable).to_string(), "F0");
    let other = ctx.var(Variable::Bound(0));
    let either = ctx.union(&variable, &other);
    let both = ctx.intersect(&variable, &other);
    let outside = ctx.not(&variable);
    assert!(ctx.display(&either).to_string().contains('|'));
    assert!(ctx.display(&both).to_string().contains('&'));
    assert!(ctx.display(&outside).to_string().contains('~'));
    let pair = ctx.product(&a, &b);
    let arrow = ctx.arrow(&a, &b);
    let record = ctx.record(
        [
            (Label(7), FieldType::required(pair)),
            (Label(8), FieldType::optional(arrow)),
            (Label(9), ctx.absent_field()),
        ],
        RecordOpenness::Open,
    );
    let before = (counts.variables(), counts.definitions());
    let view: RenderedDnfs<'_, Config<Basic>> = ctx.display(&record);
    let text = view.to_string();
    for token in ["field7:", "field8?:", "field9?:", " x ", " -> ", "...", "⊥"] {
        assert!(text.contains(token), "missing {token}: {text}");
    }
    let tree: RenderedDnfTrees<'_, Config<Basic>> = ctx.tree(&record);
    let tree = tree.to_string();
    assert!(tree.contains("records") && tree.contains("1"));
    assert_eq!((counts.variables(), counts.definitions()), before);

    let id = Definition::Named(0);
    let reference = ctx.reference(id.clone(), vec![]);
    let text = ctx.display(&reference).to_string();
    let tree = ctx.tree(&reference).to_string();
    assert!(text.contains(&id.to_string()));
    ctx.define(id.clone(), vec![], record);
    assert_eq!(ctx.display(&reference).to_string(), text);
    assert_eq!(ctx.tree(&reference).to_string(), tree);
    assert!(!text.contains("field7"));
    assert_eq!(ctx.definition(&id), Some((vec![], record)));
    assert_eq!((counts.variables(), counts.definitions()), before);
}

#[test]
fn diagnostic_name_collisions_do_not_make_types_equal_and_deep_labels_are_limited() {
    let (mut ctx, counts) = context::<Basic>();
    let basic = ctx.basic(Basic::from_bits(1));
    let first = ctx.record(
        [(Label(0), FieldType::required(basic))],
        RecordOpenness::Closed,
    );
    let second = ctx.record(
        [(Label(1), FieldType::required(basic))],
        RecordOpenness::Closed,
    );
    assert_eq!(
        ctx.display(&first).to_string(),
        ctx.display(&second).to_string()
    );
    assert!(!ctx.is_equivalent(&first, &second));
    let mut deep = basic;
    let id = Definition::Named(0);
    ctx.define(id.clone(), vec![Variable::Bound(200)], basic);
    for _ in 0..64 {
        deep = ctx.product(&basic, &deep);
        deep = ctx.arrow(&basic, &deep);
        deep = ctx.record(
            [(Label(7), FieldType::required(deep))],
            RecordOpenness::Closed,
        );
        deep = ctx.reference(id.clone(), vec![deep]);
    }
    let before = (counts.variables(), counts.definitions());
    let text = ctx.display(&deep).to_string();
    let tree = ctx.tree(&deep).to_string();
    assert!(text.contains("...") && tree.contains("..."));
    assert!(
        text.len() < 16_384 && tree.len() < 16_384,
        "rendering exceeded the test output budget"
    );
    assert_eq!((counts.variables(), counts.definitions()), before);
    assert_eq!(
        ctx.definition(&id),
        Some((vec![Variable::Bound(200)], basic))
    );
    let field = ctx.record_project(&first, &Label(0)).unwrap();
    assert_equivalent(&mut ctx, &field.value_type, &basic);
    assert!(!field.allows_absence);
}

#[test]
fn bdd_views_and_public_inspection_are_read_only_and_handle_terminals_explicitly() {
    let mut ctx = BddContext::new();
    assert_eq!(ctx.node_count(), 0);
    let top = ctx.top();
    let bottom = ctx.bottom();
    assert_eq!(ctx.display(top).to_string(), "⊤");
    assert_eq!(ctx.display(bottom).to_string(), "⊥");
    assert_eq!(ctx.tree(bottom).to_string(), "⊥");
    assert_eq!(ctx.node_count(), 0);
    let a = ctx.atom("a");
    let b = ctx.atom("b");
    assert_eq!(ctx.atom("a"), a);
    let either = ctx.union(a, b);
    let before = ctx.node_count();
    let formula: Rendered<'_, &str> = ctx.display(either);
    let text = formula.to_string();
    assert!(text.contains('a') && text.contains('b') && text.contains('|'));
    let tree: RenderedTree<'_, &str> = ctx.tree(either);
    let text = tree.to_string();
    assert!(text.contains('a') && text.contains('b') && text.contains('1'));
    if ctx.lazy(either) != bottom {
        assert!(text.contains('?'));
    }
    assert_eq!(ctx.node_count(), before);
    let not_a = ctx.not(a);
    assert!(ctx.tree(not_a).to_string().contains('0'));
    let before = ctx.node_count();
    let mut seen = HashSet::new();
    let mut pending = vec![a, b, either];
    while let Some(node) = pending.pop() {
        if node == top || node == bottom || !seen.insert(node) {
            continue;
        }
        assert!(["a", "b"].contains(ctx.node_atom(node)));
        pending.extend([ctx.high(node), ctx.lazy(node), ctx.low(node)]);
    }
    assert!(seen.len() <= ctx.node_count());
    assert_eq!(ctx.node_count(), before);
    for terminal in [top, bottom] {
        for access in 0..4 {
            assert!(
                catch_unwind(AssertUnwindSafe(|| match access {
                    0 => {
                        ctx.node_atom(terminal);
                    }
                    1 => {
                        ctx.high(terminal);
                    }
                    2 => {
                        ctx.low(terminal);
                    }
                    3 => {
                        ctx.lazy(terminal);
                    }
                    _ => unreachable!(),
                }))
                .is_err()
            );
        }
    }
    let negated = ctx.not(either);
    let _ = ctx.intersect(negated, a);
    assert!(ctx.node_count() >= before);
    assert_eq!(ctx.display(a).to_string(), "a");
    let retained = {
        let unused = ctx.atom("unused");
        assert_ne!(unused, top);
        assert_ne!(unused, bottom);
        ctx.node_count()
    };
    assert!(retained > before);
    assert_eq!(ctx.node_count(), retained);
}
