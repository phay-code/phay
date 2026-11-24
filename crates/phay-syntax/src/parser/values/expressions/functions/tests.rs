use crate::cst::{Cst, CstKind};
use crate::diagnostic::DiagnosticKind;
use crate::parser::tests::assert_parse_with;
use crate::source::CstId;
use crate::token::{Delimiter, Token};
use crate::{
    MAX_EXPRESSION_NESTING, parse_definition, parse_expression, parse_let_binding,
    parse_source_file,
};

fn child(cst: &Cst, parent: CstId, kind: CstKind) -> CstId {
    *cst.node(parent)
        .unwrap()
        .children()
        .iter()
        .find(|id| cst.node(**id).is_some_and(|node| node.kind() == kind))
        .unwrap()
}

#[test]
fn keeps_real_parameters_arrow_and_body_in_both_function_forms() {
    for source in ["value /* arrow */ -> value", "(foo, bar: Blah,) -> 123"] {
        let cst = assert_parse_with(source, parse_expression);
        assert!(cst.diagnostics().is_empty());
        let expression = child(&cst, cst.root(), CstKind::Expression);
        let function = child(&cst, expression, CstKind::FunctionExpression);
        let children = cst.node(function).unwrap().children();
        let arrow = children
            .iter()
            .find(|id| cst.token(**id) == Some(&Token::Arrow))
            .unwrap();
        assert_eq!(cst.source().slice(*arrow), Some("->"));
        child(&cst, function, CstKind::Expression);
        if source.starts_with('(') {
            let parameters = child(&cst, function, CstKind::FunctionParameters);
            let group = child(&cst, parameters, CstKind::Group(Delimiter::Parenthesis));
            let items: Vec<_> = cst
                .node(group)
                .unwrap()
                .children()
                .iter()
                .copied()
                .filter(|id| {
                    cst.node(*id)
                        .is_some_and(|node| node.kind() == CstKind::FunctionParameter)
                })
                .collect();
            assert_eq!(items.len(), 2);
            assert_eq!(cst.source().slice(items[0]), Some("foo"));
            child(&cst, items[1], CstKind::TypeAnnotation);
        } else {
            let parameter = child(&cst, function, CstKind::FunctionParameter);
            assert_eq!(cst.source().slice(parameter), Some("value"));
        }
    }
}

#[test]
fn functions_use_the_shared_expression_grammar() {
    for source in [
        "() -> 0",
        "(val,) -> val",
        "(f: [T] T -> T) -> f",
        "apply(x -> x + 1, 42)",
        "((x) -> x + 1)(42)",
        "x -> y -> x + y",
        "(foo, bar) -> { let x = 123; blah }",
        "(x) -> { value: x }",
    ] {
        let cst = assert_parse_with(source, parse_expression);
        assert!(cst.diagnostics().is_empty(), "{source:?}");
    }
    for (source, parse) in [
        (
            "let id: T -> T = val -> val;",
            parse_let_binding as fn(crate::Lexed) -> Cst,
        ),
        ("def id: T -> T = (val: T) -> val;", parse_definition),
        ("let f = x -> x; def g = f; g(0)", parse_source_file),
    ] {
        assert!(assert_parse_with(source, parse).diagnostics().is_empty());
    }
}

#[test]
fn arrows_do_not_change_existing_tuple_grouping_name_or_call_syntax() {
    for (source, kind) in [
        ("value", CstKind::IdentifierExpression),
        ("(value)", CstKind::ParenthesizedExpression),
        ("(value,)", CstKind::TupleExpression),
        ("()", CstKind::TupleExpression),
        ("f(x)", CstKind::PostfixExpression),
    ] {
        let cst = assert_parse_with(source, parse_expression);
        assert!(cst.diagnostics().is_empty());
        let expression = child(&cst, cst.root(), CstKind::Expression);
        child(&cst, expression, kind);
    }
    for source in ["f(x) -> x", "Core::x -> x", "x[T] -> x", "x: T -> x"] {
        assert!(
            !assert_parse_with(source, parse_expression)
                .diagnostics()
                .is_empty()
        );
    }
}

#[test]
fn body_arrows_nest_to_the_right_and_operators_stay_in_the_inner_body() {
    let cst = assert_parse_with("x -> y -> x + y", parse_expression);
    assert!(cst.diagnostics().is_empty());
    let expression = child(&cst, cst.root(), CstKind::Expression);
    let outer = child(&cst, expression, CstKind::FunctionExpression);
    let outer_body = child(&cst, outer, CstKind::Expression);
    let inner = child(&cst, outer_body, CstKind::FunctionExpression);
    let inner_body = child(&cst, inner, CstKind::Expression);
    let addition = child(&cst, inner_body, CstKind::BinaryExpression);
    assert_eq!(cst.source().slice(addition), Some(" x + y"));
}

#[test]
fn nested_bodies_use_the_shared_expression_budget() {
    for depth in [MAX_EXPRESSION_NESTING, MAX_EXPRESSION_NESTING + 1, 4096] {
        let source = format!("{}x", "x -> ".repeat(depth));
        let cst = assert_parse_with(&source, parse_expression);
        if depth == MAX_EXPRESSION_NESTING {
            assert!(cst.diagnostics().is_empty());
        } else {
            assert!(matches!(
                cst.diagnostics(),
                [diagnostic] if matches!(
                    diagnostic.kind,
                    DiagnosticKind::ExpressionNestingLimitExceeded { .. }
                )
            ));
        }
    }
}
