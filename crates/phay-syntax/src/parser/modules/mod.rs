//! Module and ruleset items with explicit brace bodies.

use super::blocks::parse_block;
use super::grammar::{Event, GrammarKind, Recovery, at_group, parse_node, skip_to};
use super::statements::{at_statement_marker, starts_statement};
use super::{Cursor, Expected, ParseError};
use crate::token::{Delimiter, Token};

/// Recognizes `keyword Identifier Block` for `mod` or `ruleset`. The caller
/// bounds the cursor at the next hard item marker in the current scope.
/// A real keyword commits recognition even if the name or body is missing.
pub(super) fn parse_named_block(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    keyword: &'static Token,
) -> Result<(), ParseError> {
    let kind = match keyword {
        Token::Mod => GrammarKind::Module,
        Token::Ruleset => GrammarKind::Ruleset,
        _ => unreachable!("only modules and rulesets have named block bodies"),
    };
    if !cursor.at(keyword) {
        return Err(cursor.error(Expected::Token(keyword)));
    }
    parse_node(kind, cursor, events, |cursor, events| {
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
