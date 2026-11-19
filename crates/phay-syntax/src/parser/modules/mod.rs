//! In-source module declarations with explicit brace bodies.

use super::blocks::parse_block;
use super::grammar::{Event, GrammarKind, Recovery, at_group, parse_node, skip_to};
use super::statements::{at_statement_marker, starts_statement};
use super::{Cursor, Expected, ParseError};
use crate::token::{Delimiter, Token};

/// Recognizes `mod Identifier Block`. The caller bounds
/// the cursor at the next hard item marker in the current scope. A real `mod`
/// commits recognition even if the name or body is missing.
pub(super) fn parse_module(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !cursor.at(&Token::Mod) {
        return Err(cursor.error(Expected::Token(&Token::Mod)));
    }
    parse_node(GrammarKind::Module, cursor, events, |cursor, events| {
        cursor.bump();
        let at_name =
            |cursor: &Cursor<'_>| matches!(cursor.peek_token(), Some(Token::Identifier(_)));
        let at_body = |cursor: &Cursor<'_>| at_group(cursor, Delimiter::Brace);
        if !at_name(cursor) {
            recovery.report(cursor.error(Expected::Item("identifier")));
            skip_to(cursor, events, starts_statement, |cursor| {
                at_body(cursor) || at_statement_marker(cursor)
            });
        }
        if at_name(cursor) {
            cursor.bump();
        }
        if !at_body(cursor) {
            recovery.report_once(cursor.error(Expected::Token(&Token::OpenBrace)));
            skip_to(cursor, events, starts_statement, |cursor| {
                at_body(cursor) || at_statement_marker(cursor)
            });
        }
        if at_body(cursor) {
            parse_block(cursor, events, recovery)?;
        }
        Ok(())
    })
}

#[cfg(test)]
mod tests;
