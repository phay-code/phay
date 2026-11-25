use crate::cst::CstKind::{
    self, Error, Group, NamePattern, ParenthesizedPattern, TuplePattern, WildcardPattern,
};
use crate::diagnostic::{DiagnosticKind, ExpectedSyntax};
use crate::parser::tests::assert_parse_with;
use crate::source::{CstId, Span};
use crate::token::Delimiter;
use crate::{Cst, MAX_EXPRESSION_NESTING, parse_expression, parse_pattern};

fn parse(source: &str) -> Cst {
    assert_parse_with(source, parse_pattern)
}

fn node_children(cst: &Cst, parent: CstId) -> Vec<(CstKind, CstId)> {
    cst.node(parent)
        .unwrap()
        .children()
        .iter()
        .filter_map(|&id| cst.node(id).map(|node| (node.kind(), id)))
        .collect()
}

fn only_child(cst: &Cst, parent: CstId, kind: CstKind) -> CstId {
    let children = node_children(cst, parent);
    assert_eq!(children.len(), 1);
    assert_eq!(children[0].0, kind);
    children[0].1
}

fn pattern_group(cst: &Cst, parent: CstId, kind: CstKind) -> CstId {
    let pattern = only_child(cst, parent, kind);
    let group = only_child(cst, pattern, Group(Delimiter::Parenthesis));
    assert_eq!(cst.node(pattern).unwrap().children(), &[group]);
    group
}

#[test]
fn only_exact_underscore_is_a_wildcard_in_pattern_position() {
    for (source, kind) in [
        ("_", WildcardPattern),
        ("_x", NamePattern),
        ("__", NamePattern),
        ("Point", NamePattern),
    ] {
        let cst = parse(source);
        assert!(cst.diagnostics().is_empty());
        let pattern = only_child(&cst, cst.root(), kind);
        assert_eq!(cst.source().slice(pattern), Some(source));
    }
    let cst = assert_parse_with("_", parse_expression);
    let expression = only_child(&cst, cst.root(), CstKind::Expression);
    only_child(&cst, expression, CstKind::IdentifierExpression);
}

#[test]
fn distinguishes_grouping_and_tuples_using_only_direct_commas() {
    for (source, kind, elements) in [
        ("(x)", ParenthesizedPattern, &[NamePattern][..]),
        ("(x,)", TuplePattern, &[NamePattern][..]),
        ("( /* empty */ )", TuplePattern, &[][..]),
        (
            "(x /* one */, (_, (y)), )",
            TuplePattern,
            &[NamePattern, TuplePattern][..],
        ),
        ("((x, _))", ParenthesizedPattern, &[TuplePattern][..]),
    ] {
        let cst = parse(source);
        assert!(cst.diagnostics().is_empty());
        let group = pattern_group(&cst, cst.root(), kind);
        let children = node_children(&cst, group);
        assert!(children.iter().map(|(kind, _)| kind).eq(elements));
    }

    let cst = parse(" ((x, (_, (y)),)) ");
    let outer = pattern_group(&cst, cst.root(), ParenthesizedPattern);
    let tuple = pattern_group(&cst, outer, TuplePattern);
    let [(NamePattern, x), (TuplePattern, nested)] = node_children(&cst, tuple)[..] else {
        panic!("expected two tuple elements");
    };
    assert_eq!(cst.source().slice(x), Some("x"));
    let nested = only_child(&cst, nested, Group(Delimiter::Parenthesis));
    let [(WildcardPattern, wildcard), (ParenthesizedPattern, grouped)] =
        node_children(&cst, nested)[..]
    else {
        panic!("expected a wildcard and grouped name");
    };
    assert_eq!(cst.source().slice(wildcard), Some("_"));
    let group = only_child(&cst, grouped, Group(Delimiter::Parenthesis));
    let y = only_child(&cst, group, NamePattern);
    assert_eq!(cst.source().slice(y), Some("y"));
}

#[test]
fn malformed_elements_recover_within_their_group() {
    let cst = parse("(first, (,), 42, last,)");
    assert_eq!(cst.diagnostics().len(), 2);
    assert!(cst.diagnostics().iter().all(|diagnostic| diagnostic.kind
        == DiagnosticKind::ExpectedSyntax {
            expected: ExpectedSyntax::Item("pattern"),
        }));
    let tuple = pattern_group(&cst, cst.root(), TuplePattern);
    let [
        (NamePattern, _),
        (TuplePattern, malformed),
        (Error, _),
        (Error, _),
        (NamePattern, last),
    ] = node_children(&cst, tuple)[..]
    else {
        panic!("expected recovery to retain both surrounding names and the malformed tuple");
    };
    let malformed = only_child(&cst, malformed, Group(Delimiter::Parenthesis));
    let comma = only_child(&cst, malformed, Error);
    assert_eq!(cst.source().slice(comma), Some(","));
    assert_eq!(cst.source().slice(last), Some(" last"));
}

#[test]
fn incomplete_groups_and_extra_input_remain_lossless() {
    let cst = parse("(x, _");
    let group = pattern_group(&cst, cst.root(), TuplePattern);
    assert_eq!(cst.node(group).unwrap().closing_delimiter(), None);
    assert!(matches!(
        cst.diagnostics()[0].kind,
        DiagnosticKind::MissingClosingDelimiter { .. }
    ));

    let cst = parse("(x) extra");
    assert!(matches!(
        node_children(&cst, cst.root())[..],
        [(ParenthesizedPattern, _), (Error, _)]
    ));
    assert_eq!(
        cst.diagnostics()[0].kind,
        DiagnosticKind::ExpectedSyntax {
            expected: ExpectedSyntax::EndOfInput,
        }
    );
}

#[test]
fn nesting_limit_retains_the_rejected_group_and_recovers_at_later_elements() {
    let limit = MAX_EXPRESSION_NESTING;
    let accepted = format!("{}x{}", "(".repeat(limit), ")".repeat(limit));
    assert!(parse(&accepted).diagnostics().is_empty());

    let rejected = format!("({accepted}, after)");
    let cst = parse(&rejected);
    let [diagnostic] = cst.diagnostics() else {
        panic!("expected one nesting diagnostic");
    };
    assert_eq!(
        diagnostic.kind,
        DiagnosticKind::ExpressionNestingLimitExceeded { limit }
    );
    assert_eq!(
        diagnostic.span,
        Span {
            start: limit,
            end: limit + 1
        }
    );
    let tuple = pattern_group(&cst, cst.root(), TuplePattern);
    let [(ParenthesizedPattern, mut nested), (NamePattern, after)] = node_children(&cst, tuple)[..]
    else {
        panic!("expected a nested pattern followed by a name");
    };
    assert_eq!(cst.source().slice(after), Some(" after"));
    for _ in 0..limit - 2 {
        let group = only_child(&cst, nested, Group(Delimiter::Parenthesis));
        nested = only_child(&cst, group, ParenthesizedPattern);
    }
    let group = only_child(&cst, nested, Group(Delimiter::Parenthesis));
    let error = only_child(&cst, group, Error);
    let skipped = only_child(&cst, error, Group(Delimiter::Parenthesis));
    assert_eq!(cst.source().slice(skipped), Some("(x)"));
    assert!(node_children(&cst, skipped).is_empty());
}
