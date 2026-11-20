//! Identifier-only type parameter lists shared by definitions and annotations.

use crate::parser::grammar::{
    Event, GrammarKind, GroupBudget, Recovery, at_group, parse_group, parse_group_items,
};
use crate::parser::{Cursor, ParseError};
use crate::token::{Delimiter, Token};

pub(super) fn starts_parameters(cursor: &Cursor<'_>) -> bool {
    at_group(cursor, Delimiter::Bracket)
}

fn starts_name(cursor: &Cursor<'_>) -> bool {
    matches!(cursor.peek_token(), Some(Token::Identifier(_)))
}

/// Parses a possibly empty bracket group of identifier declarations.
/// Parameters never parse types or consume the recursive type budget.
pub(super) fn parse_parameters(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group(
        GrammarKind::TypeParameters,
        GroupBudget::Unmetered,
        cursor,
        events,
        recovery,
        |cursor, events, recovery| {
            parse_group_items(
                cursor,
                events,
                recovery,
                "identifier",
                |cursor, _, _| {
                    cursor.bump();
                    Ok(())
                },
                starts_name,
            )
        },
        starts_name,
    )
}

#[cfg(test)]
mod tests;
