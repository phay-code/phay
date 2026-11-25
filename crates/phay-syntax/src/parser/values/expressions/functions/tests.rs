use crate::cst::{Cst, CstKind};
use crate::diagnostic::{DiagnosticKind, ExpectedSyntax};
use crate::parser::tests::assert_parse_with;
use crate::source::CstId;
use crate::token::{Delimiter, Token};
use crate::{
    MAX_EXPRESSION_NESTING, parse_definition, parse_expression, parse_let_binding,
    parse_source_file,
};

fn child(cst: &Cst, parent: CstId, kind: CstKind) -> CstId {
    children(cst, parent, kind).next().unwrap()
}

fn children(cst: &Cst, parent: CstId, kind: CstKind) -> impl Iterator<Item = CstId> {
    cst.node(parent)
        .unwrap()
        .children()
        .iter()
        .copied()
        .filter(move |id| cst.node(*id).is_some_and(|node| node.kind() == kind))
}

fn arguments(cst: &Cst) -> impl Iterator<Item = CstId> {
    let expression = child(cst, cst.root(), CstKind::Expression);
    let postfix = child(cst, expression, CstKind::PostfixExpression);
    let call = child(cst, postfix, CstKind::CallSuffix);
    let group = child(cst, call, CstKind::Group(Delimiter::Parenthesis));
    children(cst, group, CstKind::Expression)
}

fn assert_missing_body(cst: &Cst, function: CstId) {
    assert!(cst.diagnostics().iter().any(|diagnostic| {
        diagnostic.kind
            == DiagnosticKind::ExpectedSyntax {
                expected: ExpectedSyntax::Item("expression"),
            }
    }));
    assert!(
        children(cst, function, CstKind::Expression)
            .next()
            .is_none()
    );
    assert!(
        cst.node(function)
            .unwrap()
            .children()
            .iter()
            .any(|id| cst.token(*id) == Some(&Token::Arrow))
    );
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
            let pattern = child(&cst, items[0], CstKind::NamePattern);
            assert_eq!(cst.source().slice(pattern), Some("foo"));
            child(&cst, items[1], CstKind::NamePattern);
            child(&cst, items[1], CstKind::TypeAnnotation);
        } else {
            let parameter = child(&cst, function, CstKind::FunctionParameter);
            let pattern = child(&cst, parameter, CstKind::NamePattern);
            assert_eq!(cst.source().slice(pattern), Some("value"));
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
fn body_owns_operators_and_calls_but_not_the_argument_separator() {
    let cst = assert_parse_with("apply(x -> run(x + 1) * 2, next)", parse_expression);
    assert!(cst.diagnostics().is_empty());
    let args: Vec<_> = arguments(&cst).collect();
    assert_eq!(args.len(), 2);
    let function = child(&cst, args[0], CstKind::FunctionExpression);
    let body = child(&cst, function, CstKind::Expression);
    let product = child(&cst, body, CstKind::BinaryExpression);
    let call = child(&cst, product, CstKind::PostfixExpression);
    child(&cst, call, CstKind::CallSuffix);
    assert_eq!(cst.source().slice(body), Some(" run(x + 1) * 2"));
    assert_eq!(cst.source().slice(args[1]), Some(" next"));
}

#[test]
fn immediate_invocation_calls_the_grouped_function_not_its_body() {
    let cst = assert_parse_with("(x -> x + 1)(42)", parse_expression);
    assert!(cst.diagnostics().is_empty());
    let expression = child(&cst, cst.root(), CstKind::Expression);
    let postfix = child(&cst, expression, CstKind::PostfixExpression);
    let grouped = child(&cst, postfix, CstKind::ParenthesizedExpression);
    let group = child(&cst, grouped, CstKind::Group(Delimiter::Parenthesis));
    let inner = child(&cst, group, CstKind::Expression);
    let function = child(&cst, inner, CstKind::FunctionExpression);
    let body = child(&cst, function, CstKind::Expression);
    assert_eq!(cst.source().slice(body), Some(" x + 1"));
    let suffix = child(&cst, postfix, CstKind::CallSuffix);
    assert_eq!(cst.source().slice(suffix), Some("(42)"));
}

#[test]
fn incomplete_parameter_lists_preserve_later_parameters_and_the_body() {
    let cst = assert_parse_with("(x: , y: T -> U,) -> y(x)", parse_expression);
    assert_eq!(cst.diagnostics().len(), 1);
    assert_eq!(
        cst.diagnostics()[0].kind,
        DiagnosticKind::ExpectedSyntax {
            expected: ExpectedSyntax::Item("type annotation"),
        },
    );
    let expression = child(&cst, cst.root(), CstKind::Expression);
    let function = child(&cst, expression, CstKind::FunctionExpression);
    let list = child(&cst, function, CstKind::FunctionParameters);
    let group = child(&cst, list, CstKind::Group(Delimiter::Parenthesis));
    let params: Vec<_> = children(&cst, group, CstKind::FunctionParameter).collect();
    assert_eq!(params.len(), 2);
    assert_eq!(cst.source().slice(params[0]), Some("x:"));
    let annotation = child(&cst, params[1], CstKind::TypeAnnotation);
    let ty = child(&cst, annotation, CstKind::Type);
    child(&cst, ty, CstKind::FunctionType);
    let body = child(&cst, function, CstKind::Expression);
    assert_eq!(cst.source().slice(body), Some(" y(x)"));
}

#[test]
fn truncating_function_syntax_preserves_source_and_tree_invariants() {
    for source in [
        "def id: [T] T -> T = (value: T,) -> /*é*/ value;",
        "let apply = (f: T -> U, x: T) -> { let result = f(x); result };",
        "apply(x -> x + 1, (y -> y)(42));",
    ] {
        for end in (0..=source.len()).filter(|&end| source.is_char_boundary(end)) {
            assert_parse_with(&source[..end], parse_source_file);
        }
    }
}

#[test]
fn missing_or_malformed_body_does_not_consume_the_next_argument() {
    for source in ["apply(x ->, next)", "apply((x) -> <, next)"] {
        let cst = assert_parse_with(source, parse_expression);
        assert_eq!(cst.diagnostics().len(), 1);
        let args: Vec<_> = arguments(&cst).collect();
        assert_eq!(args.len(), 2);
        let function = child(&cst, args[0], CstKind::FunctionExpression);
        assert_missing_body(&cst, function);
        assert_eq!(cst.source().slice(args[1]), Some(" next"));
    }

    let cst = assert_parse_with("apply(x -> < 1 + 2, next)", parse_expression);
    assert_eq!(cst.diagnostics().len(), 1);
    let args: Vec<_> = arguments(&cst).collect();
    assert_eq!(args.len(), 2);
    let function = child(&cst, args[0], CstKind::FunctionExpression);
    let skipped = child(&cst, function, CstKind::Error);
    assert_eq!(cst.source().slice(skipped), Some(" <"));
    let body = child(&cst, function, CstKind::Expression);
    assert_eq!(cst.source().slice(body), Some(" 1 + 2"));
}

#[test]
fn missing_body_preserves_later_fields_and_statements_without_separators() {
    let cst = assert_parse_with("{ bad: x -> good: 2 }", parse_expression);
    let expression = child(&cst, cst.root(), CstKind::Expression);
    let record = child(&cst, expression, CstKind::RecordExpression);
    let group = child(&cst, record, CstKind::Group(Delimiter::Brace));
    let fields: Vec<_> = children(&cst, group, CstKind::RecordField).collect();
    assert_eq!(fields.len(), 2);
    let value = child(&cst, fields[0], CstKind::Expression);
    assert_missing_body(&cst, child(&cst, value, CstKind::FunctionExpression));
    assert_eq!(cst.source().slice(fields[1]), Some(" good: 2"));

    for (source, surrounding, next) in [
        (
            "x -> < def next = 2",
            CstKind::Expression,
            CstKind::Definition,
        ),
        (
            "let bad = (x) -> type Next = T",
            CstKind::LetBinding,
            CstKind::TypeDefinition,
        ),
    ] {
        let cst = assert_parse_with(source, parse_source_file);
        assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
        let list = child(&cst, cst.root(), CstKind::StatementList);
        let first = child(&cst, list, surrounding);
        let value = if surrounding == CstKind::Expression {
            first
        } else {
            child(&cst, first, CstKind::Expression)
        };
        assert_missing_body(&cst, child(&cst, value, CstKind::FunctionExpression));
        child(&cst, list, next);
    }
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

#[test]
fn depth_recovery_leaves_later_arguments_and_restores_the_budget() {
    for head in ["x -> ", "(x) -> "] {
        let source = format!("apply({}{{ x; }} < z, y -> y)", head.repeat(4096));
        let cst = assert_parse_with(&source, parse_expression);
        let [diagnostic] = cst.diagnostics() else {
            panic!("expected one nesting error for {head:?}");
        };
        assert!(matches!(
            diagnostic.kind,
            DiagnosticKind::ExpressionNestingLimitExceeded { .. }
        ));
        let args: Vec<_> = arguments(&cst).collect();
        assert_eq!(args.len(), 2);
        let later = child(&cst, args[1], CstKind::FunctionExpression);
        child(&cst, later, CstKind::Expression);
        assert_eq!(cst.source().slice(later), Some(" y -> y"));
    }
}
