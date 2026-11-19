//! Brace-delimited blocks, independent of value-side brace disambiguation.

use super::grammar::{Event, GrammarKind, GroupBudget, Recovery, parse_group};
use super::statements::{parse_statements, starts_statement};
use super::{Cursor, ParseError};
use crate::token::Token;

/// Parses a known block group. Empty interiors and lone `;` markers have no
/// statement list; a marker belongs directly to its original brace group.
pub(super) fn parse_block(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group(
        GrammarKind::Block,
        GroupBudget::Expression,
        cursor,
        events,
        recovery,
        |cursor, events, recovery| {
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
                return Ok(());
            }
            parse_statements(cursor, events, recovery)
        },
        starts_statement,
    )
}

#[cfg(test)]
mod tests;
