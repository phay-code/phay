use crate::cst::CstKind as Kind;
use crate::diagnostic::{DiagnosticKind, ExpectedSyntax as Expected};
use crate::parser::tests::assert_parse_with;
use crate::source::CstId;
use crate::token::{Delimiter, Token};
use crate::{Cst, MAX_EXPRESSION_NESTING, parse_let_binding, parse_pattern};

const BRACE: Kind = Kind::Group(Delimiter::Brace);

fn children(cst: &Cst, parent: CstId, kind: Kind) -> impl Iterator<Item = CstId> {
    cst.node(parent)
        .unwrap()
        .children()
        .iter()
        .copied()
        .filter(move |&id| cst.node(id).is_some_and(|node| node.kind() == kind))
}

fn child(cst: &Cst, parent: CstId, kind: Kind) -> CstId {
    let mut found = children(cst, parent, kind);
    let id = found
        .next()
        .unwrap_or_else(|| panic!("expected {kind:?} under {:?}", cst.node(parent)));
    assert!(found.next().is_none());
    id
}

fn text(cst: &Cst, id: CstId) -> &str {
    cst.source().slice(id).unwrap()
}

fn record_group(cst: &Cst, parent: CstId) -> CstId {
    child(cst, child(cst, parent, Kind::RecordPattern), BRACE)
}

fn has_open_marker(cst: &Cst, group: CstId) -> bool {
    cst.node(group)
        .unwrap()
        .children()
        .iter()
        .any(|&id| cst.token(id) == Some(&Token::DotDot))
}

fn expect_diagnostics(cst: &Cst, expected: &[(DiagnosticKind, &str)]) {
    let actual: Vec<_> = cst
        .diagnostics()
        .iter()
        .map(|diag| (diag.kind, &cst.source().text()[diag.span.range()]))
        .collect();
    assert_eq!(actual, expected, "{:?}", cst.source().text());
}

#[test]
fn field_recovery_preserves_subpatterns_and_later_items() {
    use Expected::{Item, Token as ExpectedToken};

    for (source, expected, focus, recovered_field) in [
        ("{: x, .., good: y}", Item("identifier"), ":", ": x"),
        (
            "{bad x, .., good: y}",
            ExpectedToken(&Token::Colon),
            "x",
            "bad x",
        ),
        (
            "{bad | : x, .., good: y}",
            ExpectedToken(&Token::Colon),
            "|",
            "bad | : x",
        ),
        ("{bad: , .., good: y}", Item("pattern"), ",", "bad:"),
        (
            "{bad: good /* next */ : y, ..}",
            Item("pattern"),
            "good",
            "bad:",
        ),
        ("{bad: .., good: y}", Item("pattern"), "..", "bad:"),
        (
            "{bad: 42 (x,), .., good: y}",
            Item("pattern"),
            "42",
            "bad: 42 (x,)",
        ),
        (
            "{bad: <noise, .., good: y}",
            Item("pattern"),
            "<",
            "bad: <noise",
        ),
    ] {
        let cst = assert_parse_with(source, parse_pattern);
        expect_diagnostics(
            &cst,
            &[(DiagnosticKind::ExpectedSyntax { expected }, focus)],
        );
        let group = record_group(&cst, cst.root());
        let fields: Vec<_> = children(&cst, group, Kind::RecordPatternField).collect();
        assert_eq!(fields.len(), 2, "{source}");
        assert_eq!(text(&cst, fields[0]).trim(), recovered_field);
        assert!(text(&cst, fields[1]).trim_start().starts_with("good"));
        assert_eq!(text(&cst, child(&cst, fields[1], Kind::NamePattern)), " y");
        if recovered_field.ends_with("(x,)") {
            assert_eq!(
                text(&cst, child(&cst, fields[0], Kind::TuplePattern)),
                "(x,)"
            );
        } else if recovered_field.ends_with(" x") {
            assert_eq!(text(&cst, child(&cst, fields[0], Kind::NamePattern)), " x");
        }
        assert!(has_open_marker(&cst, group));
    }
}

#[test]
fn skipped_angle_text_does_not_hide_direct_record_items() {
    use Expected::{Item, Token as ExpectedToken};

    for (source, expectations) in [
        (
            "{<noise .., good: y}",
            &[(Item("record pattern item"), "<")][..],
        ),
        (
            "{bad: <noise good: y, ..}",
            &[
                (Item("pattern"), "<"),
                (ExpectedToken(&Token::Comma), "good"),
            ][..],
        ),
        (
            "{<42 : x, .., good: y}",
            &[
                (Item("record pattern item"), "<"),
                (Item("identifier"), ":"),
            ][..],
        ),
    ] {
        let cst = assert_parse_with(source, parse_pattern);
        let diagnostics: Vec<_> = expectations
            .iter()
            .map(|&(expected, focus)| (DiagnosticKind::ExpectedSyntax { expected }, focus))
            .collect();
        expect_diagnostics(&cst, &diagnostics);
        let group = record_group(&cst, cst.root());
        let field = children(&cst, group, Kind::RecordPatternField)
            .last()
            .unwrap();
        assert_eq!(text(&cst, field), " good: y");
        assert!(has_open_marker(&cst, group));
    }
}

#[test]
fn record_and_tuple_groups_share_the_depth_budget_and_restore_it_for_siblings() {
    let limit = MAX_EXPRESSION_NESTING;
    let layers = limit - 3; // The outer tuple, grouping, and innermost record use the rest.
    let start = "{next: ".repeat(layers);
    let end = "}".repeat(layers);
    for (inner, over_limit) in [("{value: x}", false), ("{extra: {value: x}}", true)] {
        let source = format!("let (({start}{inner}{end}), {{later: _}}): Shape = make()");
        let cst = assert_parse_with(&source, parse_let_binding);
        let binding = child(&cst, cst.root(), Kind::LetBinding);
        let tuple = child(&cst, binding, Kind::TuplePattern);
        let group = child(&cst, tuple, Kind::Group(Delimiter::Parenthesis));
        let later = child(&cst, record_group(&cst, group), Kind::RecordPatternField);
        assert_eq!(text(&cst, later), "later: _");
        child(&cst, later, Kind::WildcardPattern);
        assert_eq!(
            text(&cst, child(&cst, binding, Kind::TypeAnnotation)),
            " Shape"
        );
        assert_eq!(
            text(&cst, child(&cst, binding, Kind::Expression)),
            " make()"
        );

        let grouped = child(&cst, group, Kind::ParenthesizedPattern);
        let paren = child(&cst, grouped, Kind::Group(Delimiter::Parenthesis));
        let mut current = record_group(&cst, paren);
        for _ in 0..layers {
            let field = child(&cst, current, Kind::RecordPatternField);
            current = record_group(&cst, field);
        }
        let field = child(&cst, current, Kind::RecordPatternField);
        if over_limit {
            expect_diagnostics(
                &cst,
                &[(
                    DiagnosticKind::ExpressionNestingLimitExceeded { limit },
                    "{",
                )],
            );
            let rejected = child(&cst, child(&cst, field, Kind::Error), BRACE);
            assert_eq!(text(&cst, rejected), "{value: x}");
            assert!(
                cst.node(rejected)
                    .unwrap()
                    .children()
                    .iter()
                    .all(|&id| cst.token(id).is_some())
            );
            let opener = cst.node(rejected).unwrap().opening_delimiter().unwrap();
            assert_eq!(cst.source().span(opener), Some(cst.diagnostics()[0].span));
        } else {
            assert!(cst.diagnostics().is_empty());
            assert_eq!(text(&cst, child(&cst, field, Kind::NamePattern)), " x");
        }
    }
}
