//! Brace-delimited blocks, independent of value-side brace disambiguation.

use super::grammar::{Event, GrammarKind, GroupBudget, Recovery, parse_group};
use super::statements::{parse_statements, starts_statement};
use super::{Cursor, Expected, ParseError};
use crate::token::Token;

/// Parses a known block group under the caller's nesting budget. The lone `;`
/// marker belongs to the brace group; all other interiors use the shared list.
pub(super) fn parse_block(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    budget: GroupBudget,
) -> Result<(), ParseError> {
    parse_group(
        GrammarKind::Block,
        budget,
        cursor,
        events,
        recovery,
        |cursor, events, recovery| {
            if cursor.peek().is_none() {
                return Err(cursor.error(Expected::Item("statement")));
            }
            if cursor.at(&Token::Semicolon)
                && cursor
                    .remaining()
                    .iter()
                    .filter(|id| !matches!(cursor.cst.token(**id), Some(Token::Trivia(_))))
                    .take(2)
                    .count()
                    == 1
            {
                cursor.bump();
                Ok(())
            } else {
                parse_statements(cursor, events, recovery)
            }
        },
        starts_statement,
    )
}

#[cfg(test)]
mod tests;
