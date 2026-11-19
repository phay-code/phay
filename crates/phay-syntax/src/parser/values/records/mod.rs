//! Record expressions with identifier fields and full expression values.
//!
//! The original brace group remains under a distinct value wrapper. Comma-list
//! recovery and the expression nesting budget come from the shared group helpers;
//! field recovery preserves visible `name:` starts and nameless `:` fields.
//! Record types and their openness markers use `parser::types::records`.

use super::expressions::{parse_expression_until, starts_expression};
use crate::parser::grammar::{
    Event, GrammarKind, GroupBudget, Recovery, parse_group, parse_group_items, parse_node, skip_to,
};
use crate::parser::{Cursor, Expected, ParseError};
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
        GroupBudget::Expression,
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
mod tests;
