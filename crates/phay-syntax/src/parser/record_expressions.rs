//! Record values with identifier fields and full expression values.
//!
//! The original brace group remains under a distinct value wrapper. Comma-list
//! recovery and the expression nesting budget come from the shared group helpers;
//! record types and their openness markers remain in `records`.

use super::expressions::{parse_expression, starts_expression};
use super::grammar::{Event, GrammarKind, Recovery, parse_group, parse_group_items, parse_node};
use super::{Cursor, Expected, ParseError};
use crate::token::Token;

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

/// Only identifiers start fields; `..`, strings, and computed names do not.
fn starts_field(cursor: &Cursor<'_>) -> bool {
    matches!(cursor.peek_token(), Some(Token::Identifier(_)))
}

/// A real name commits a field, even when the colon or value is missing.
/// The enclosing comma-list parser owns any remaining unexpected input.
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
            cursor.bump();
            if cursor.eat(&Token::Colon).is_none() {
                recovery.report_once(cursor.error(Expected::Token(&Token::Colon)));
            }
            if starts_expression(cursor) {
                parse_expression(cursor, events, recovery)?;
            } else {
                recovery.report_once(cursor.error(Expected::Item("expression")));
            }
            Ok(())
        },
    )
}

#[cfg(test)]
mod tests {
    use crate::cst::{Cst, CstKind};
    use crate::diagnostic::DiagnosticKind;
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
            ("-1/0", CstKind::NumericLiteralExpression),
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
            "{,}",
            "{x}",
            "{x:}",
            "{x 1}",
            "{x: 1,, y: 2}",
            "{x: 1 y: 2}",
            "{: 1}",
            "{\"x\": 1}",
            "{[x]: 1}",
            "{..}",
            "{..other}",
            "{def: 1}",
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
}
