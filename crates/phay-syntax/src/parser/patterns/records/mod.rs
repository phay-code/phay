//! Record patterns with identifier fields, recursive subpatterns, and `..` items.
//!
//! The brace interior owns field recovery. Direct list boundaries stay visible
//! even in skipped angle text; nested fixed groups are atomic.

use super::{parse_pattern, starts_pattern};
use crate::parser::grammar::{
    Event, GrammarKind, GroupBudget, Recovery, at_named_field, parse_group,
    parse_group_items_with_boundary, parse_node, skip_to,
};
use crate::parser::{Cursor, Expected, ParseError};
use crate::token::Token;

/// Wraps a recognized brace group, preserving its delimiters and identity.
pub(super) fn parse_record(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group(
        GrammarKind::RecordPattern,
        GroupBudget::Expression,
        cursor,
        events,
        recovery,
        |cursor, events, recovery| {
            parse_group_items_with_boundary(
                cursor,
                events,
                recovery,
                "record pattern item",
                parse_item,
                starts_item,
                at_list_boundary,
            )
        },
        starts_item,
    )
}

/// A real colon also starts a recovered field even when its name is missing.
fn starts_item(cursor: &Cursor<'_>) -> bool {
    matches!(
        cursor.peek_token(),
        Some(Token::Identifier(_) | Token::DotDot | Token::Colon)
    )
}

/// The openness marker is a list item, not a terminator or a field modifier.
/// Keep each occurrence as a token directly under the brace group.
fn parse_item(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if cursor.eat(&Token::DotDot).is_some() {
        return Ok(());
    }
    parse_field(cursor, events, recovery)
}

/// A name or colon commits the field. Recover its subpattern if possible
/// without consuming the next item or its separator.
fn parse_field(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    debug_assert!(matches!(
        cursor.peek_token(),
        Some(Token::Identifier(_) | Token::Colon)
    ));
    parse_node(
        GrammarKind::RecordPatternField,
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
                skip_to(cursor, events, starts_pattern, at_list_boundary);
                cursor.eat(&Token::Colon);
            }
            if !starts_subpattern(cursor) {
                recovery.report_once(cursor.error(Expected::Item("pattern")));
                skip_to(cursor, events, starts_pattern, at_list_boundary);
            }
            if starts_subpattern(cursor) {
                parse_pattern(cursor, events, recovery)?;
            }
            Ok(())
        },
    )
}

/// `name:` cannot start a subpattern; leave it to the next field.
fn starts_subpattern(cursor: &Cursor<'_>) -> bool {
    starts_pattern(cursor) && !at_named_field(cursor)
}

/// Keep direct field starts and list punctuation out of skipped text. Before
/// the field's own colon is consumed, a bare colon can still supply it.
fn at_list_boundary(cursor: &Cursor<'_>) -> bool {
    matches!(
        cursor.peek_token(),
        Some(Token::Comma | Token::DotDot | Token::Colon)
    ) || at_named_field(cursor)
}

#[cfg(test)]
mod tests;
