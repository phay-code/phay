//! Shared recognition of name, wildcard, grouped, tuple, and record patterns.

use super::grammar::{
    Event, GrammarKind, GroupBudget, Recovery, at_group, at_parentheses, parentheses_are_tuple,
    parse_group, parse_group_items, parse_node,
};
use super::{Cursor, Expected, MAX_EXPRESSION_NESTING, ParseError};
use crate::token::{Delimiter, Token};

mod records;

/// Tests for a pattern start without entering a group.
pub(super) fn starts_pattern(cursor: &Cursor<'_>) -> bool {
    matches!(cursor.peek_token(), Some(Token::Identifier(_)))
        || at_parentheses(cursor)
        || at_group(cursor, Delimiter::Brace)
}

/// Recognizes one pattern, leaving punctuation in the enclosing scope untouched.
/// Initial failure consumes nothing. Committed groups recover in their own scope.
pub(super) fn parse_pattern(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if let Some(Token::Identifier(name)) = cursor.peek_token() {
        let kind = if name == "_" {
            GrammarKind::WildcardPattern
        } else {
            GrammarKind::NamePattern
        };
        return parse_node(kind, cursor, events, |cursor, _| {
            cursor.bump();
            Ok(())
        });
    }
    if at_group(cursor, Delimiter::Brace) {
        return records::parse_record(cursor, events, recovery);
    }
    if !at_parentheses(cursor) {
        return Err(cursor.error(Expected::Item("pattern")));
    }
    // At the depth limit the helper retains the group without entering it,
    // so the wrapper kind does not matter and there is no need for lookahead.
    let tuple = recovery.expression_depth < MAX_EXPRESSION_NESTING && parentheses_are_tuple(cursor);
    let kind = if tuple {
        GrammarKind::TuplePattern
    } else {
        GrammarKind::ParenthesizedPattern
    };
    parse_group(
        kind,
        GroupBudget::Expression,
        cursor,
        events,
        recovery,
        |cursor, events, recovery| {
            if tuple {
                parse_group_items(
                    cursor,
                    events,
                    recovery,
                    "pattern",
                    parse_pattern,
                    starts_pattern,
                )
            } else {
                parse_pattern(cursor, events, recovery)
            }
        },
        starts_pattern,
    )
}

#[cfg(test)]
mod tests;
