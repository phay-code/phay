//! Record patterns with identifier field names and recursive subpatterns.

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
                "record pattern field",
                parse_field,
                starts_field,
            )
        },
        starts_field,
    )
}

fn starts_field(cursor: &Cursor<'_>) -> bool {
    matches!(cursor.peek_token(), Some(Token::Identifier(_)))
}

/// A name commits the field. Missing punctuation or a missing subpattern
/// leaves an incomplete node and returns control to the field list.
fn parse_field(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    debug_assert!(starts_field(cursor));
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
