//! Record types and their source-ordered property and `..` items.
//!
//! Brace interiors use their own cursors under the shared type nesting budget.
//! A property's type uses the full type grammar. Marker placement,
//! multiplicity, property uniqueness, and name binding are not syntax checks.

use super::{parse_type, starts_type};
use crate::parser::grammar::{
    Event, GrammarKind, GroupBudget, Recovery, parse_group, parse_group_items, parse_node, skip_to,
};
use crate::parser::{Cursor, Expected, ParseError};
use crate::token::Token;

/// Parses a recognized brace group as one record, retaining its original group
/// identity and real delimiters under a Record wrapper, even after recovery.
pub(super) fn parse_record(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group(
        GrammarKind::Record,
        GroupBudget::Type,
        cursor,
        events,
        recovery,
        parse_items,
        starts_item,
    )
}

/// Parses an empty or comma-separated list with an optional trailing comma.
/// An open marker is an ordinary item, not a terminator or a property modifier.
fn parse_items(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group_items(
        cursor,
        events,
        recovery,
        "record item",
        parse_item,
        starts_item,
    )
}

/// Includes a bare colon as a recovery start, so a missing name does not discard
/// its property's type. Valid items start with an identifier or `..` only.
fn starts_item(cursor: &Cursor<'_>) -> bool {
    matches!(
        cursor.peek_token(),
        Some(Token::Identifier(_) | Token::DotDot | Token::Colon)
    )
}

/// Consumes a real `..` token directly under the brace group or parses a property.
/// Keeping markers as tokens preserves all occurrences without semantic flags.
fn parse_item(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if cursor.eat(&Token::DotDot).is_some() {
        return Ok(());
    }
    parse_property(cursor, events, recovery)
}

/// Parses an identifier, colon, and full type. Initial failure consumes nothing;
/// a name or colon commits to completing this node with focused recovery. A
/// visible next property or marker is preserved when the current type is missing.
fn parse_property(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !matches!(
        cursor.peek_token(),
        Some(Token::Identifier(_) | Token::Colon)
    ) {
        return Err(cursor.error(Expected::Item("record item")));
    }
    parse_node(
        GrammarKind::RecordProperty,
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
                skip_to(
                    cursor,
                    events,
                    |cursor| value_boundary(cursor) || cursor.at(&Token::Colon),
                    |_| false,
                );
                cursor.eat(&Token::Colon);
            }
            if starts_type(cursor) && !at_property(cursor) {
                return parse_type(cursor, events, recovery);
            }
            recovery.report_once(cursor.error(Expected::Item("type")));
            skip_to(cursor, events, value_boundary, |_| false);
            if starts_type(cursor) && !at_property(cursor) {
                parse_type(cursor, events, recovery)?;
            }
            Ok(())
        },
    )
}

/// Significant two-item lookahead within this scope only. `name :` cannot begin
/// a valid type, so it marks a later property rather than the missing value.
fn at_property(cursor: &Cursor<'_>) -> bool {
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

/// Values may recover at a type start; commas and markers stay with the item list.
/// Fixed groups are inspected atomically and malformed angle text is skipped.
fn value_boundary(cursor: &Cursor<'_>) -> bool {
    starts_type(cursor) || matches!(cursor.peek_token(), Some(Token::Comma | Token::DotDot))
}

#[cfg(test)]
mod tests;
