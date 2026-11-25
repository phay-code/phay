//! Record patterns with identifier fields, recursive subpatterns, and `..` items.

use super::parse_pattern;
use crate::parser::grammar::{
    Event, GrammarKind, GroupBudget, Recovery, parse_group, parse_group_items, parse_node,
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
            parse_group_items(
                cursor,
                events,
                recovery,
                "record pattern item",
                parse_item,
                starts_item,
            )
        },
        starts_item,
    )
}

fn starts_item(cursor: &Cursor<'_>) -> bool {
    matches!(
        cursor.peek_token(),
        Some(Token::Identifier(_) | Token::DotDot)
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

/// A name commits the field. Missing punctuation or a missing subpattern
/// leaves an incomplete node and returns control to the field list.
fn parse_field(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    debug_assert!(matches!(cursor.peek_token(), Some(Token::Identifier(_))));
    parse_node(
        GrammarKind::RecordPatternField,
        cursor,
        events,
        |cursor, events| {
            cursor.bump();
            if cursor.eat(&Token::Colon).is_none() {
                recovery.report_once(cursor.error(Expected::Token(&Token::Colon)));
            } else if let Err(error) = parse_pattern(cursor, events, recovery) {
                recovery.report_once(error);
            }
            Ok(())
        },
    )
}
