//! Record values with identifier fields and full expression values.
//!
//! The original brace group remains under a distinct value wrapper. Comma-list
//! recovery and the expression nesting budget come from the shared group helpers;
//! field recovery preserves visible `name:` starts and nameless `:` fields.
//! Record types and their openness markers remain in `records`.

use super::expressions::{parse_expression_until, starts_expression};
use super::grammar::{
    Event, GrammarKind, Recovery, parse_group, parse_group_items, parse_node, skip_to,
};
use super::{Cursor, Expected, ParseError};
use crate::token::Token;

/// Empty braces or an opening `name:` select a record, even if later fields
/// are malformed. This looks only at the direct children of the brace group.
pub(super) fn starts_record(interior: &Cursor<'_>) -> bool {
    interior.peek().is_none() || at_field(interior)
}

/// Parses one recognized brace group without changing its identity or delimiters.
/// Record interiors consume expression depth, never type depth.
pub(super) fn parse_record(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group(
        GrammarKind::RecordExpression,
        cursor,
        events,
        recovery,
        parse_fields,
        starts_field,
    )
}

/// Parses an empty or comma-separated field list, including one trailing comma.
fn parse_fields(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group_items(
        cursor,
        events,
        recovery,
        "record field",
        parse_field,
        starts_field,
    )
}

/// Valid fields start with identifiers. A bare colon also starts a recovered
/// nameless field, preserving its real colon and following value.
fn starts_field(cursor: &Cursor<'_>) -> bool {
    matches!(
        cursor.peek_token(),
        Some(Token::Identifier(_) | Token::Colon)
    )
}

/// A real name or colon commits a field. Recovery retains skipped input locally,
/// preserving commas and later fields instead of treating their names as values.
fn parse_field(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !starts_field(cursor) {
        return Err(cursor.error(Expected::Item("record field")));
    }
    parse_node(
        GrammarKind::RecordField,
        cursor,
        events,
        |cursor, events| {
            if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
                cursor.bump();
            } else {
                recovery.report_once(cursor.error(Expected::Item("identifier")));
            }
            if cursor.eat(&Token::Colon).is_none() {
                recovery.report_once(cursor.error(Expected::Token(&Token::Colon)));
                skip_to(cursor, events, value_boundary, |_| false);
                cursor.eat(&Token::Colon);
            }
            if !starts_value(cursor) {
                recovery.report_once(cursor.error(Expected::Item("expression")));
                skip_to(cursor, events, value_boundary, |_| false);
            }
            if starts_value(cursor) {
                parse_expression_until(cursor, events, recovery, field_boundary)?;
            }
            Ok(())
        },
    )
}

/// Significant direct-child lookahead: `name:` cannot start a valid value.
/// Trivia is ignored, but nested fixed groups remain atomic.
fn at_field(cursor: &Cursor<'_>) -> bool {
    let mut significant = cursor
        .remaining()
        .iter()
        .copied()
        .filter(|id| !matches!(cursor.cst.token(*id), Some(Token::Trivia(_))));
    matches!(
        significant.next().and_then(|id| cursor.cst.token(id)),
        Some(Token::Identifier(_))
    ) && significant.next().and_then(|id| cursor.cst.token(id)) == Some(&Token::Colon)
}

/// A following field belongs to the list, even after an incomplete projection
/// or operator.
fn field_boundary(cursor: &Cursor<'_>) -> bool {
    cursor.at(&Token::Colon) || at_field(cursor)
}

/// Values cannot start at a later field's name or a nameless field's colon.
fn starts_value(cursor: &Cursor<'_>) -> bool {
    starts_expression(cursor) && !field_boundary(cursor)
}

/// Resume at possible values, real colons, or list commas. Angle text is skipped
/// iteratively by the caller; fields inside skipped angle text are not reinterpreted.
fn value_boundary(cursor: &Cursor<'_>) -> bool {
    starts_expression(cursor) || matches!(cursor.peek_token(), Some(Token::Colon | Token::Comma))
}

#[cfg(test)]
mod tests {
    use crate::cst::{Cst, CstKind};
    use crate::diagnostic::DiagnosticKind;
    use crate::parser::Expected;
    use crate::parser::tests::assert_parse_with;
    use crate::source::CstId;
    use crate::token::{Delimiter, Token};
    use crate::{MAX_EXPRESSION_NESTING, group, lex, parse_expression};

    fn checked(source: &str) -> Cst {
        assert_parse_with(source, parse_expression)
    }

    fn child(cst: &Cst, parent: CstId, kind: CstKind) -> CstId {
        *cst.node(parent)
            .unwrap()
            .children()
            .iter()
            .find(|id| cst.node(**id).is_some_and(|node| node.kind() == kind))
            .unwrap()
    }

    fn record_group(cst: &Cst) -> CstId {
        let expression = child(cst, cst.root(), CstKind::Expression);
        let record = child(cst, expression, CstKind::RecordExpression);
        child(cst, record, CstKind::Group(Delimiter::Brace))
    }

    /// Field labels and trimmed value slices, ignoring only list-level errors.
    fn field_parts(cst: &Cst, group: CstId) -> Vec<(Option<&str>, Option<&str>)> {
        cst.node(group)
            .unwrap()
            .children()
            .iter()
            .filter_map(|id| cst.node(*id))
            .filter(|node| node.kind() == CstKind::RecordField)
            .map(|field| {
                let name = field.children().iter().find_map(|id| match cst.token(*id) {
                    Some(Token::Identifier(name)) => Some(name.as_str()),
                    _ => None,
                });
                let value = field.children().iter().find_map(|id| {
                    cst.node(*id)
                        .filter(|node| node.kind() == CstKind::Expression)
                        .map(|_| cst.source().slice(*id).unwrap().trim())
                });
                (name, value)
            })
            .collect()
    }

    fn grammar_errors(cst: &Cst) -> Vec<(Expected, &str)> {
        cst.diagnostics()
            .iter()
            .filter_map(|diagnostic| match diagnostic.kind {
                DiagnosticKind::ExpectedSyntax { expected } => {
                    Some((expected, &cst.source().text()[diagnostic.span.range()]))
                }
                _ => None,
            })
            .collect()
    }

    #[test]
    fn record_values_preserve_empty_singleton_trailing_and_duplicate_fields() {
        for (text, names) in [
            ("{}", vec![]),
            ("{ /*empty*/ }", vec![]),
            ("{x: 1}", vec!["x"]),
            ("{x: 1,}", vec!["x"]),
            ("{x: 1, _y2: \"é🦀\", x: 2,}", vec!["x", "_y2", "x"]),
        ] {
            let source = format!(" /*lead*/ {text} //tail\n");
            let original = group(lex(&source));
            let cst = checked(&source);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            let expression = child(&cst, cst.root(), CstKind::Expression);
            let record = child(&cst, expression, CstKind::RecordExpression);
            let group = record_group(&cst);
            assert_eq!(
                cst.source().slice(expression),
                Some(format!(" /*lead*/ {text}").as_str())
            );
            assert_eq!(cst.source().slice(record), Some(text));
            assert_eq!(cst.source().span(record), cst.source().span(group));
            assert!(original.node(group).is_some());
            assert_eq!(
                cst.node(group).unwrap().opening_delimiter(),
                original.node(group).unwrap().opening_delimiter()
            );
            assert_eq!(
                cst.node(group).unwrap().closing_delimiter(),
                original.node(group).unwrap().closing_delimiter()
            );
            assert_eq!(cst.node(record).unwrap().opening_delimiter(), None);
            let fields: Vec<_> = cst
                .node(group)
                .unwrap()
                .children()
                .iter()
                .filter_map(|id| cst.node(*id))
                .collect();
            assert_eq!(fields.len(), names.len());
            for (field, name) in fields.iter().zip(names) {
                assert_eq!(field.kind(), CstKind::RecordField);
                let significant: Vec<_> = field
                    .children()
                    .iter()
                    .filter(|id| !matches!(cst.token(**id), Some(Token::Trivia(_))))
                    .collect();
                assert_eq!(significant.len(), 3);
                assert_eq!(
                    cst.token(*significant[0]),
                    Some(&Token::Identifier(name.into()))
                );
                assert_eq!(cst.token(*significant[1]), Some(&Token::Colon));
                assert_eq!(
                    cst.node(*significant[2]).unwrap().kind(),
                    CstKind::Expression
                );
            }
        }
    }

    #[test]
    fn field_values_use_the_full_expression_rule_including_nested_records() {
        for (value, kind) in [
            ("name", CstKind::IdentifierExpression),
            ("\"text\"", CstKind::StringLiteralExpression),
            ("-1/0", CstKind::BinaryExpression),
            ("()", CstKind::TupleExpression),
            ("(x)", CstKind::ParenthesizedExpression),
            ("(x, y,)", CstKind::TupleExpression),
            ("[x, x,]", CstKind::CollectionExpression),
            ("{x: 1, nested: {y: 2},}", CstKind::RecordExpression),
            ("compute(x)[i].value", CstKind::PostfixExpression),
        ] {
            let source = format!("{{field: /*value*/ {value},}}");
            let cst = checked(&source);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            let field = child(&cst, record_group(&cst), CstKind::RecordField);
            let expression = child(&cst, field, CstKind::Expression);
            child(&cst, expression, kind);
            assert_eq!(
                cst.source().slice(expression),
                Some(format!(" /*value*/ {value}").as_str())
            );
        }
    }

    #[test]
    fn unsupported_record_forms_and_missing_parts_report_errors_losslessly() {
        for source in [
            "{x:}",
            "{x: 0, y}",
            "{x: 0, y 1}",
            "{x: 1,, y: 2}",
            "{x: 1 y: 2}",
            "{x: 0, : 1}",
            "{x: 0, \"y\": 1}",
            "{x: 0, [y]: 1}",
            "{x: 0, ..}",
            "{x: 0, ..other}",
            "{x: 0, def: 1}",
        ] {
            let cst = checked(source);
            assert!(!cst.diagnostics().is_empty(), "{source:?}");
            record_group(&cst);
        }
    }

    #[test]
    fn record_interiors_use_the_bounded_expression_depth() {
        for depth in [MAX_EXPRESSION_NESTING, MAX_EXPRESSION_NESTING + 1, 4096] {
            let source = format!("{}x{}", "{field:".repeat(depth), "}".repeat(depth));
            let cst = checked(&source);
            assert_eq!(
                cst.diagnostics().len(),
                usize::from(depth > MAX_EXPRESSION_NESTING)
            );
            if depth > MAX_EXPRESSION_NESTING {
                assert_eq!(
                    cst.diagnostics()[0].kind,
                    DiagnosticKind::ExpressionNestingLimitExceeded {
                        limit: MAX_EXPRESSION_NESTING,
                    }
                );
            }
        }
    }

    #[test]
    fn field_recovery_preserves_real_values_and_following_fields() {
        for (source, errors, fields) in [
            (
                "{first: 0, : 1, good: 2}",
                vec![(Expected::Item("identifier"), ":")],
                vec![
                    (Some("first"), Some("0")),
                    (None, Some("1")),
                    (Some("good"), Some("2")),
                ],
            ),
            (
                "{first: 0, bad 1, good: 2}",
                vec![(Expected::Token(&Token::Colon), "1")],
                vec![
                    (Some("first"), Some("0")),
                    (Some("bad"), Some("1")),
                    (Some("good"), Some("2")),
                ],
            ),
            (
                "{bad: , good: 2}",
                vec![(Expected::Item("expression"), ",")],
                vec![(Some("bad"), None), (Some("good"), Some("2"))],
            ),
            (
                "{bad: good: 2}",
                vec![(Expected::Item("expression"), "good")],
                vec![(Some("bad"), None), (Some("good"), Some("2"))],
            ),
            (
                "{first: 0, bad good: 2}",
                vec![(Expected::Token(&Token::Colon), "good")],
                vec![
                    (Some("first"), Some("0")),
                    (Some("bad"), None),
                    (Some("good"), Some("2")),
                ],
            ),
            (
                "{bad: 1 good: 2}",
                vec![(Expected::Token(&Token::Comma), "good")],
                vec![(Some("bad"), Some("1")), (Some("good"), Some("2"))],
            ),
            (
                "{bad: | & good: 2}",
                vec![
                    (Expected::Item("expression"), "|"),
                    (Expected::Token(&Token::Comma), "good"),
                ],
                vec![(Some("bad"), None), (Some("good"), Some("2"))],
            ),
            (
                "{first: 0, bad | & : f()[i], good: 2}",
                vec![(Expected::Token(&Token::Colon), "|")],
                vec![
                    (Some("first"), Some("0")),
                    (Some("bad"), Some("f()[i]")),
                    (Some("good"), Some("2")),
                ],
            ),
            (
                "{bad: @ f()[i], good: 2}",
                vec![(Expected::Item("expression"), "@")],
                vec![(Some("bad"), Some("f()[i]")), (Some("good"), Some("2"))],
            ),
            (
                "{first: 0,, good: 2}",
                vec![(Expected::Item("record field"), ",")],
                vec![(Some("first"), Some("0")), (Some("good"), Some("2"))],
            ),
            (
                "{bad: 1,, good: 2}",
                vec![(Expected::Item("record field"), ",")],
                vec![(Some("bad"), Some("1")), (Some("good"), Some("2"))],
            ),
        ] {
            let cst = checked(source);
            assert_eq!(grammar_errors(&cst), errors, "{source:?}");
            let group = record_group(&cst);
            assert_eq!(field_parts(&cst, group), fields, "{source:?}");
            assert!(cst.node(group).unwrap().closing_delimiter().is_some());
        }
    }

    #[test]
    fn incomplete_projections_do_not_consume_later_record_fields() {
        for (source, errors, fields) in [
            (
                "{bad: f. /*é*/ good: 2}",
                vec![(Expected::Item("identifier"), "good")],
                vec![(Some("bad"), Some("f.")), (Some("good"), Some("2"))],
            ),
            (
                "{bad: f. : 1, good: 2}",
                vec![(Expected::Item("identifier"), ":")],
                vec![
                    (Some("bad"), Some("f.")),
                    (None, Some("1")),
                    (Some("good"), Some("2")),
                ],
            ),
            (
                "{bad: f. def good: 2}",
                vec![
                    (Expected::Item("identifier"), "def"),
                    (Expected::Token(&Token::Comma), "good"),
                ],
                vec![(Some("bad"), Some("f. def")), (Some("good"), Some("2"))],
            ),
            (
                "{bad: f.0 good: 2}",
                vec![
                    (Expected::Item("identifier"), "0"),
                    (Expected::Token(&Token::Comma), "good"),
                ],
                vec![(Some("bad"), Some("f.0")), (Some("good"), Some("2"))],
            ),
            (
                "{bad: f.< good: 2}",
                vec![
                    (Expected::Item("identifier"), "<"),
                    (Expected::Item("expression"), "good"),
                ],
                vec![(Some("bad"), Some("f.<")), (Some("good"), Some("2"))],
            ),
        ] {
            let cst = checked(source);
            assert_eq!(grammar_errors(&cst), errors, "{source:?}");
            assert_eq!(field_parts(&cst, record_group(&cst)), fields, "{source:?}");
        }
    }

    #[test]
    fn operator_recovery_stays_within_its_field_and_nested_scope() {
        for (source, errors, fields) in [
            (
                "{bad: a + * /*é*/ next: 2, last: 3}",
                vec![
                    (Expected::Item("expression"), "*"),
                    (Expected::Token(&Token::Comma), "next"),
                ],
                vec![
                    (Some("bad"), Some("a + *")),
                    (Some("next"), Some("2")),
                    (Some("last"), Some("3")),
                ],
            ),
            (
                "{bad: - : 1, next: 2}",
                vec![(Expected::Item("expression"), ":")],
                vec![
                    (Some("bad"), Some("-")),
                    (None, Some("1")),
                    (Some("next"), Some("2")),
                ],
            ),
            (
                "{bad: a < <, next: x + {inside: y + * z}, last: -q}",
                vec![
                    (Expected::Item("expression"), "<"),
                    (Expected::Item("expression"), "*"),
                ],
                vec![
                    (Some("bad"), Some("a < <")),
                    (Some("next"), Some("x + {inside: y + * z}")),
                    (Some("last"), Some("-q")),
                ],
            ),
            (
                "{bad: a ^ < + next: 2}",
                vec![
                    (Expected::Item("expression"), "<"),
                    (Expected::Token(&Token::Comma), "next"),
                ],
                vec![(Some("bad"), Some("a ^ < +")), (Some("next"), Some("2"))],
            ),
        ] {
            let cst = checked(source);
            assert_eq!(grammar_errors(&cst), errors, "{source:?}");
            let group = record_group(&cst);
            assert_eq!(field_parts(&cst, group), fields, "{source:?}");
            assert!(cst.node(group).unwrap().closing_delimiter().is_some());
        }
    }

    #[test]
    fn recovery_skips_nested_angle_text_and_retains_fixed_groups_atomically() {
        for (bad, skipped) in [
            ("<hidden: 0, <inside: 1>>", " <hidden: 0, <inside: 1>>"),
            (
                "| <hidden: 0, [inside], ({nested: 1},)>",
                " | <hidden: 0, [inside], ({nested: 1},)>",
            ),
        ] {
            let source = format!("{{bad: {bad}, good: 2}}");
            let cst = checked(&source);
            assert_eq!(
                grammar_errors(&cst),
                [(Expected::Item("expression"), &bad[..1])]
            );
            let group = record_group(&cst);
            assert_eq!(
                field_parts(&cst, group),
                [(Some("bad"), None), (Some("good"), Some("2"))]
            );
            let field = child(&cst, group, CstKind::RecordField);
            let error = child(&cst, field, CstKind::Error);
            assert_eq!(cst.source().slice(error), Some(skipped));
            let original = crate::group(lex(&source));
            for id in cst.node(error).unwrap().children() {
                if let Some(node) = cst.node(*id) {
                    let before = original.node(*id).unwrap();
                    assert_eq!(node.kind(), before.kind());
                    assert_eq!(node.children(), before.children());
                    assert_eq!(node.opening_delimiter(), before.opening_delimiter());
                    assert_eq!(node.closing_delimiter(), before.closing_delimiter());
                }
            }
        }
    }

    #[test]
    fn record_value_boundaries_do_not_leak_into_nested_expression_scopes() {
        for value in [
            "f(item: 1).field",
            "(f.good: 1)",
            "f[{item: g().field}].next",
        ] {
            let standalone = checked(&format!(" {value}"));
            let cst = checked(&format!("{{value: {value}, next: 2}}"));
            let group = record_group(&cst);
            assert_eq!(
                field_parts(&cst, group),
                [(Some("value"), Some(value)), (Some("next"), Some("2"))]
            );
            let field = child(&cst, group, CstKind::RecordField);
            let expression = child(&cst, field, CstKind::Expression);
            let expected = child(&standalone, standalone.root(), CstKind::Expression);
            assert_eq!(
                cst.tree(expression).unwrap().to_string(),
                standalone.tree(expected).unwrap().to_string(),
                "{value:?}"
            );
            assert_eq!(grammar_errors(&cst), grammar_errors(&standalone));
        }
    }

    #[test]
    fn records_compose_with_postfix_operations_and_all_expression_containers() {
        for source in [
            "{x: 1}.x",
            "{handler: f}.handler(arg)[i]",
            "make({x: 1}, {y: 2},).point",
            "foo[{i: 0}][{j: 1}]",
            "[{x: 1}, {y: 2},]",
            "({x: 1},)",
            "({x: 1})",
            "{nested: {x: 1}.x, call: f({y: 2})[{i: 0}]}",
        ] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
        for (source, delimiter) in [
            ("{bad: f(, good: 2}", Delimiter::Parenthesis),
            ("f({x: 1).next", Delimiter::Brace),
        ] {
            let cst = checked(source);
            assert!(cst.diagnostics().iter().any(|error| matches!(error.kind,
                DiagnosticKind::MissingClosingDelimiter { delimiter: found, .. } if found == delimiter)));
            let original = group(lex(source));
            for index in original.tokens().len()..original.source().span_count() {
                let id = original.source().id(index).unwrap();
                if matches!(original.node(id).unwrap().kind(), CstKind::Group(_)) {
                    assert_eq!(
                        cst.node(id).unwrap().opening_delimiter(),
                        original.node(id).unwrap().opening_delimiter()
                    );
                    assert_eq!(
                        cst.node(id).unwrap().closing_delimiter(),
                        original.node(id).unwrap().closing_delimiter()
                    );
                }
            }
        }
    }

    #[test]
    fn rejected_record_values_stay_atomic_and_restore_later_fields_and_suffixes() {
        let limit = MAX_EXPRESSION_NESTING;
        let rejected = "{bad: , ignored: {inside: def}}";
        let nested = format!(
            "{}{rejected}{}",
            "{inner:".repeat(limit - 1),
            "}".repeat(limit - 1)
        );
        let source = format!("{{first: {nested}, second: {{ok: x}}}}.second()[i]");
        let original = group(lex(&source));
        let cst = checked(&source);
        assert_eq!(cst.diagnostics().len(), 1);
        assert_eq!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::ExpressionNestingLimitExceeded { limit }
        );
        let rejected_id = (original.tokens().len()..original.source().span_count())
            .map(|index| original.source().id(index).unwrap())
            .find(|id| original.source().slice(*id) == Some(rejected))
            .unwrap();
        assert_eq!(
            cst.node(rejected_id).unwrap().children(),
            original.node(rejected_id).unwrap().children()
        );
        assert!(
            (cst.tokens().len()..cst.source().span_count())
                .map(|index| cst.source().id(index).unwrap())
                .any(|id| cst.node(id).unwrap().kind() == CstKind::Error
                    && cst.node(id).unwrap().children() == [rejected_id])
        );
        let expression = child(&cst, cst.root(), CstKind::Expression);
        let chain = child(&cst, expression, CstKind::PostfixExpression);
        let record = child(&cst, chain, CstKind::RecordExpression);
        let group = child(&cst, record, CstKind::Group(Delimiter::Brace));
        let fields = field_parts(&cst, group);
        assert_eq!(fields[1], (Some("second"), Some("{ok: x}")));
        let second = cst
            .node(group)
            .unwrap()
            .children()
            .iter()
            .copied()
            .filter(|id| {
                cst.node(*id)
                    .is_some_and(|node| node.kind() == CstKind::RecordField)
            })
            .nth(1)
            .unwrap();
        let value = child(&cst, second, CstKind::Expression);
        child(&cst, value, CstKind::RecordExpression);
        for kind in [
            CstKind::ProjectionSuffix,
            CstKind::CallSuffix,
            CstKind::IndexSuffix,
        ] {
            child(&cst, chain, kind);
        }
    }

    #[test]
    fn record_and_other_expression_interiors_share_and_restore_one_budget() {
        let limit = MAX_EXPRESSION_NESTING;
        for (open, close) in [
            ("(", ")"),
            ("(", ",)"),
            ("[", "]"),
            ("f(", ")"),
            ("f[", "]"),
        ] {
            for depth in [limit - 1, limit] {
                let source = format!(
                    "{{first: {}x{}, next: {{ok: y}}}}.next[]",
                    open.repeat(depth),
                    close.repeat(depth)
                );
                let cst = checked(&source);
                assert_eq!(
                    cst.diagnostics().len(),
                    usize::from(depth == limit),
                    "{open:?}"
                );
                if depth == limit {
                    assert_eq!(
                        cst.diagnostics()[0].kind,
                        DiagnosticKind::ExpressionNestingLimitExceeded { limit }
                    );
                }
            }
        }
    }

    #[test]
    fn record_recognition_borrows_the_tree_and_preserves_existing_recovery_state() {
        use crate::parser::Cursor;
        use crate::parser::grammar::{Event, Recovery};

        let cst = group(lex(
            "name = /*lead*/ {x: f({y: z})[i], other: 2} /*gap*/ , outside",
        ));
        let before = cst.tree(cst.root()).unwrap().to_string();
        let spans = cst.source().span_count();
        let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
        cursor.bump();
        cursor.expect(&Token::Equals).unwrap();
        let start = cursor.position();
        let mut events = vec![Event::Placeholder];
        let mut recovery = Recovery {
            depth: crate::MAX_TYPE_NESTING,
            expression_depth: 3,
            ..Recovery::default()
        };
        recovery.report(cursor.error(Expected::Item("earlier error")));
        let diagnostics = recovery.diagnostics.clone();
        super::parse_record(&mut cursor, &mut events, &mut recovery).unwrap();
        let consumed: String = cursor
            .consumed_from(start)
            .iter()
            .map(|id| cst.source().slice(*id).unwrap())
            .collect();
        assert_eq!(consumed, " /*lead*/ {x: f({y: z})[i], other: 2}");
        assert!(cursor.at(&Token::Comma));
        assert_eq!(events[0], Event::Placeholder);
        assert_eq!(recovery.depth, crate::MAX_TYPE_NESTING);
        assert_eq!(recovery.expression_depth, 3);
        assert_eq!(recovery.diagnostics, diagnostics);
        assert_eq!(cst.source().span_count(), spans);
        assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);

        let cst = group(lex("good: 2"));
        let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
        let error = cursor.error(Expected::Item("expression"));
        let mut events = vec![Event::Placeholder];
        assert_eq!(
            super::parse_expression_until(
                &mut cursor,
                &mut events,
                &mut recovery,
                super::field_boundary
            ),
            Err(error)
        );
        assert_eq!(cursor.position(), 0);
        assert_eq!(events, [Event::Placeholder]);
        assert_eq!(recovery.diagnostics, diagnostics);
        assert_eq!(recovery.depth, crate::MAX_TYPE_NESTING);
        assert_eq!(recovery.expression_depth, 3);
    }

    #[test]
    fn record_trivia_and_duplicate_label_occurrences_keep_original_ids_and_groups() {
        let source = " /*é🦀*/ { /*label*/ x /*colon*/ : /*value*/ { /*inner*/ y: f()[i], }, x: 2, } /*dot*/ .x //tail\n";
        let original = group(lex(source));
        let cst = checked(source);
        assert!(cst.diagnostics().is_empty());
        let expression = child(&cst, cst.root(), CstKind::Expression);
        let chain = child(&cst, expression, CstKind::PostfixExpression);
        let record = child(&cst, chain, CstKind::RecordExpression);
        let group = cst.node(record).unwrap().children()[0];
        assert_eq!(
            cst.source().slice(record),
            Some("{ /*label*/ x /*colon*/ : /*value*/ { /*inner*/ y: f()[i], }, x: 2, }")
        );
        let fields: Vec<_> = cst
            .node(group)
            .unwrap()
            .children()
            .iter()
            .copied()
            .filter(|id| {
                cst.node(*id)
                    .is_some_and(|node| node.kind() == CstKind::RecordField)
            })
            .collect();
        assert_eq!(
            cst.source().slice(fields[0]),
            Some(" /*label*/ x /*colon*/ : /*value*/ { /*inner*/ y: f()[i], }")
        );
        assert_eq!(cst.source().slice(fields[1]), Some(" x: 2"));
        let value = child(&cst, fields[0], CstKind::Expression);
        assert_eq!(
            cst.source().slice(value),
            Some(" /*value*/ { /*inner*/ y: f()[i], }")
        );
        let labels: Vec<_> = fields
            .iter()
            .map(|id| {
                *cst.node(*id)
                    .unwrap()
                    .children()
                    .iter()
                    .find(|id| matches!(cst.token(**id), Some(Token::Identifier(_))))
                    .unwrap()
            })
            .collect();
        assert_ne!(labels[0], labels[1]);
        assert_eq!(cst.token(labels[0]), cst.token(labels[1]));
        for label in labels {
            assert_eq!(cst.source().span(label), original.source().span(label));
            assert_eq!(cst.source().slice(label), Some("x"));
        }
        let projection = child(&cst, chain, CstKind::ProjectionSuffix);
        assert_eq!(cst.source().slice(projection), Some(" /*dot*/ .x"));
        for index in original.tokens().len()..original.source().span_count() {
            let id = original.source().id(index).unwrap();
            let before = original.node(id).unwrap();
            let CstKind::Group(delimiter) = before.kind() else {
                continue;
            };
            let after = cst.node(id).unwrap();
            assert_eq!(after.opening_delimiter(), before.opening_delimiter());
            assert_eq!(after.closing_delimiter(), before.closing_delimiter());
            assert_eq!(cst.source().span(id), original.source().span(id));
            let wrappers: Vec<_> = (cst.tokens().len()..cst.source().span_count())
                .map(|index| cst.source().id(index).unwrap())
                .filter(|parent| cst.node(*parent).unwrap().children() == [id])
                .collect();
            assert_eq!(wrappers.len(), 1);
            assert_eq!(
                cst.node(wrappers[0]).unwrap().kind(),
                match delimiter {
                    Delimiter::Brace => CstKind::RecordExpression,
                    Delimiter::Parenthesis => CstKind::CallSuffix,
                    Delimiter::Bracket => CstKind::IndexSuffix,
                }
            );
            assert_eq!(cst.source().span(wrappers[0]), original.source().span(id));
        }
    }

    #[test]
    fn unsupported_record_notation_remains_erroneous_without_losing_later_fields() {
        for prefix in [
            "x",
            "\"x\": 1",
            "1: 2",
            "[key]: 1",
            "..",
            "..other",
            "..: other",
            "...other",
            "type: 1",
            "x = 1",
            "x: 1; y: 2",
        ] {
            let source = format!("{{first: 0, {prefix}, good: 2}}");
            let cst = checked(&source);
            assert!(!cst.diagnostics().is_empty(), "{source:?}");
            assert_eq!(
                field_parts(&cst, record_group(&cst)).last(),
                Some(&(Some("good"), Some("2"))),
                "{source:?}"
            );
            for index in cst.tokens().len()..cst.source().span_count() {
                let id = cst.source().id(index).unwrap();
                assert!(
                    !matches!(
                        cst.node(id).unwrap().kind(),
                        CstKind::Record | CstKind::RecordProperty
                    ),
                    "{source:?}"
                );
            }
        }
    }

    #[test]
    fn incomplete_records_keep_lexical_grouping_and_zero_width_grammar_errors_ordered() {
        let source = "{bad: \"é\\q\", missing:";
        let cst = checked(source);
        let errors = cst.diagnostics();
        assert_eq!(errors.len(), 3);
        assert_eq!(
            errors[0].kind,
            DiagnosticKind::UnsupportedEscape { character: 'q' }
        );
        assert!(matches!(
            errors[1].kind,
            DiagnosticKind::MissingClosingDelimiter {
                delimiter: Delimiter::Brace,
                ..
            }
        ));
        assert_eq!(
            errors[2].kind,
            DiagnosticKind::ExpectedSyntax {
                expected: Expected::Item("expression")
            }
        );
        assert_eq!(errors[1].span, errors[2].span);
        assert_eq!(errors[2].span.start, source.len());
        assert_eq!(errors[2].span.end, source.len());
        let group = record_group(&cst);
        assert_eq!(cst.node(group).unwrap().closing_delimiter(), None);
        assert_eq!(
            field_parts(&cst, group),
            [(Some("bad"), Some("\"é\\q\"")), (Some("missing"), None)]
        );
        let cst = checked("{first: 0, :}");
        assert_eq!(
            grammar_errors(&cst),
            [
                (Expected::Item("identifier"), ":"),
                (Expected::Item("expression"), "")
            ]
        );
        let group = record_group(&cst);
        assert_eq!(
            field_parts(&cst, group),
            [(Some("first"), Some("0")), (None, None)]
        );
        assert!(cst.node(group).unwrap().closing_delimiter().is_some());
        let field = cst
            .node(group)
            .unwrap()
            .children()
            .iter()
            .rev()
            .copied()
            .find(|id| {
                cst.node(*id)
                    .is_some_and(|node| node.kind() == CstKind::RecordField)
            })
            .unwrap();
        assert_eq!(
            cst.node(field)
                .unwrap()
                .children()
                .iter()
                .map(|id| cst.token(*id).unwrap())
                .filter(|token| !matches!(token, Token::Trivia(_)))
                .collect::<Vec<_>>(),
            [&Token::Colon]
        );
    }

    #[test]
    fn field_errors_at_full_depth_restore_the_budget_for_following_suffixes() {
        let leaf = "{bad: f. next: x, : y, final: z}";
        let source = format!(
            "{}{leaf}.final()[]{}",
            "{nested:".repeat(MAX_EXPRESSION_NESTING - 1),
            "}".repeat(MAX_EXPRESSION_NESTING - 1)
        );
        let cst = checked(&source);
        assert_eq!(
            grammar_errors(&cst),
            [
                (Expected::Item("identifier"), "next"),
                (Expected::Item("identifier"), ":")
            ]
        );
        assert_eq!(cst.diagnostics().len(), 2);
        let record = (cst.tokens().len()..cst.source().span_count())
            .map(|index| cst.source().id(index).unwrap())
            .find(|id| {
                cst.node(*id).unwrap().kind() == CstKind::RecordExpression
                    && cst.source().slice(*id) == Some(leaf)
            })
            .unwrap();
        let group = cst.node(record).unwrap().children()[0];
        assert_eq!(
            field_parts(&cst, group),
            [
                (Some("bad"), Some("f.")),
                (Some("next"), Some("x")),
                (None, Some("y")),
                (Some("final"), Some("z"))
            ]
        );
        for (kind, text) in [(CstKind::CallSuffix, "()"), (CstKind::IndexSuffix, "[]")] {
            let suffix = (cst.tokens().len()..cst.source().span_count())
                .map(|index| cst.source().id(index).unwrap())
                .find(|id| {
                    cst.node(*id).unwrap().kind() == kind && cst.source().slice(*id) == Some(text)
                })
                .unwrap();
            let group = cst.node(suffix).unwrap().children()[0];
            assert!(cst.node(group).unwrap().closing_delimiter().is_some());
        }
    }

    #[test]
    fn wide_duplicate_field_lists_do_not_accumulate_expression_depth() {
        let source = format!("{{{}}}", "x: f()[i],".repeat(2048));
        let cst = checked(&source);
        assert!(cst.diagnostics().is_empty());
        let fields = field_parts(&cst, record_group(&cst));
        assert_eq!(fields.len(), 2048);
        assert!(
            fields
                .iter()
                .all(|field| *field == (Some("x"), Some("f()[i]")))
        );
    }
}
