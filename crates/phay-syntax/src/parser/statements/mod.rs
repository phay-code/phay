//! Shared source-file and block statement lists.

use super::grammar::{Event, GrammarKind, Recovery, parse_node, record_error, skip_to};
use super::{Cursor, Expected, ParseError, modules, types, values};
use crate::token::Token;

pub(super) fn starts_statement(cursor: &Cursor<'_>) -> bool {
    cursor.peek_token().is_some_and(starts_keyword_item) || values::starts_expression(cursor)
}

fn starts_keyword_item(token: &Token) -> bool {
    matches!(
        token,
        Token::Type | Token::Def | Token::Let | Token::Mod | Token::Ruleset | Token::Axiom
    )
}

/// These tokens cannot occur in a valid declaration after its opening keyword.
/// Unlike `type`, they can end a declaration even in malformed angle text.
fn hard_boundary(token: &Token) -> bool {
    *token == Token::Semicolon || (*token != Token::Type && starts_keyword_item(token))
}

pub(super) fn at_statement_marker(cursor: &Cursor<'_>) -> bool {
    cursor
        .peek_token()
        .is_some_and(|token| *token == Token::Semicolon || starts_keyword_item(token))
}

/// Consumes a whole root or group interior, retaining one optional terminator
/// after each statement. Empty or trivia-only input produces no list node.
pub(super) fn parse_statements(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if cursor.peek().is_none() {
        return Ok(());
    }
    let cst = cursor.cst;
    let start = cursor.position();
    // Scan each direct child at most once for declaration boundaries, even
    // when many semicolon-free `type` items share the same hard boundary.
    let mut ends = cursor
        .remaining()
        .iter()
        .enumerate()
        .filter_map(|(offset, id)| {
            cst.token(*id)
                .is_some_and(hard_boundary)
                .then_some(start + offset)
        })
        .peekable();

    parse_node(
        GrammarKind::StatementList,
        cursor,
        events,
        |cursor, events| {
            while let Some(index) = cursor.significant_index() {
                match cursor.peek_token() {
                    Some(
                        token @ (Token::Type
                        | Token::Def
                        | Token::Let
                        | Token::Mod
                        | Token::Ruleset),
                    ) => {
                        let keyword = match token {
                            Token::Type => &Token::Type,
                            Token::Def => &Token::Def,
                            Token::Let => &Token::Let,
                            Token::Mod => &Token::Mod,
                            Token::Ruleset => &Token::Ruleset,
                            _ => unreachable!(),
                        };
                        while ends.next_if(|end| *end <= index).is_some() {}
                        cursor.parse_to(ends.peek().copied(), |cursor| match keyword {
                            Token::Type => types::parse_definition(cursor, events, recovery),
                            Token::Mod | Token::Ruleset => {
                                modules::parse_named_block(cursor, events, recovery, keyword)
                            }
                            _ => values::parse_list_declaration(cursor, events, recovery, keyword),
                        })?;
                    }
                    Some(Token::Axiom) => {
                        parse_node(GrammarKind::Axiom, cursor, events, |cursor, _| {
                            cursor.bump();
                            Ok(())
                        })?;
                    }
                    Some(Token::Semicolon) => {
                        recovery.report_once(cursor.error(Expected::Item("statement")));
                        let start = cursor.position();
                        cursor.bump();
                        record_error(cursor, events, start);
                        continue;
                    }
                    _ if values::starts_expression(cursor) => {
                        values::parse_expression_until(
                            cursor,
                            events,
                            recovery,
                            at_statement_marker,
                        )?;
                    }
                    _ => {
                        recovery.report_once(cursor.error(Expected::Item("statement")));
                        skip_to(cursor, events, starts_statement, at_statement_marker);
                    }
                }
                cursor.eat(&Token::Semicolon);
            }
            Ok(())
        },
    )
}

#[cfg(test)]
mod tests;
