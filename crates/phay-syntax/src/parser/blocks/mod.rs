//! Brace disambiguation and sequences of value statements.

use super::expressions::{parse_expression_until, starts_expression};
use super::grammar::{Event, GrammarKind, Recovery, parse_group, record_error, skip_to};
use super::{
    Cursor, Expected, MAX_EXPRESSION_NESTING, ParseError, declarations, record_expressions,
};
use crate::token::Token;

/// Selects a record or block before entering the group, without backtracking.
/// At the depth limit the shared group parser rejects the entire group; its
/// interior does not need classification.
pub(super) fn parse_braced_expression(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if recovery.expression_depth < MAX_EXPRESSION_NESTING {
        let interior = Cursor::new(cursor.cst, cursor.peek().unwrap()).unwrap();
        if record_expressions::starts_record(&interior) {
            return record_expressions::parse_record(cursor, events, recovery);
        }
    }
    parse_group(
        GrammarKind::BlockExpression,
        cursor,
        events,
        recovery,
        parse_statements,
        starts_statement,
    )
}

fn starts_statement(cursor: &Cursor<'_>) -> bool {
    starts_expression(cursor) || matches!(cursor.peek_token(), Some(Token::Def | Token::Let))
}

/// Ends a statement at this block's depth, even during skipped angle text.
pub(super) fn statement_marker(token: &Token) -> bool {
    matches!(token, Token::Semicolon | Token::Def | Token::Let)
}

fn at_statement_marker(cursor: &Cursor<'_>) -> bool {
    cursor.peek_token().is_some_and(statement_marker)
}

/// Runs in one brace scope. Normal expression parsing decides how far a
/// statement extends; punctuation or a token that cannot continue it ends it.
/// A single semicolon may follow a statement, or stand alone as the empty
/// block marker. The group owns these tokens, not the statement nodes.
fn parse_statements(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    // A lone semicolon denotes an empty block. All other leading or repeated
    // semicolons are diagnosed by the statement loop.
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
    while cursor.peek().is_some() {
        match cursor.peek_token() {
            Some(Token::Def) => {
                declarations::parse_block_declaration(cursor, events, recovery, &Token::Def)?;
            }
            Some(Token::Let) => {
                declarations::parse_block_declaration(cursor, events, recovery, &Token::Let)?;
            }
            _ if starts_expression(cursor) => {
                parse_expression_until(cursor, events, recovery, at_statement_marker)?;
            }
            _ => {
                recovery.report_once(cursor.error(Expected::Item("statement")));
                if cursor.at(&Token::Semicolon) {
                    let start = cursor.position();
                    cursor.bump();
                    record_error(cursor, events, start);
                } else {
                    skip_to(cursor, events, starts_statement, at_statement_marker);
                    cursor.eat(&Token::Semicolon);
                }
                continue;
            }
        }
        cursor.eat(&Token::Semicolon);
    }
    Ok(())
}

#[cfg(test)]
mod tests;
