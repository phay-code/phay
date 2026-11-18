//! Identifier-only type parameter lists shared by definitions and annotations.
//!
//! Callers choose recovery boundaries for syntax following a missing `>`.
//! Recognition never parses types, binds names, or consumes the nesting budget.

use crate::parser::grammar::{Event, GrammarKind, Recovery, parse_node, record_error, skip_to};
use crate::parser::{Cursor, Expected, ParseError};
use crate::token::Token;

/// Parses a recognized `<` list of identifier declarations. Empty lists and one
/// trailing comma after a name are valid; constraints and nested types are not.
/// `boundary` preserves caller-owned syntax even inside skipped unbalanced angle
/// text. Boundaries must exclude valid parameter names, commas, and `>`.
/// `need_name` distinguishes item and separator slots. Missing closers are
/// diagnosed even after trailing commas; no missing syntax gets a placeholder.
pub(super) fn parse_parameters(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    boundary: impl Fn(&Cursor<'_>) -> bool,
) -> Result<(), ParseError> {
    debug_assert!(cursor.at(&Token::LessThan));
    parse_node(
        GrammarKind::TypeParameters,
        cursor,
        events,
        |cursor, events| {
            cursor.expect(&Token::LessThan)?;
            let mut need_name = true;
            let mut reported = false;
            loop {
                if cursor.at(&Token::GreaterThan) {
                    cursor.bump();
                    return Ok(());
                }
                if cursor.peek().is_none() || boundary(cursor) {
                    if !reported {
                        recovery.report(cursor.error(Expected::Token(&Token::GreaterThan)));
                    }
                    if cursor.peek().is_none() {
                        cursor.position += cursor.remaining().len();
                    }
                    return Ok(());
                }
                if need_name {
                    if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
                        cursor.bump();
                        need_name = false;
                        reported = false;
                    } else {
                        if !reported {
                            recovery.report(cursor.error(Expected::Item("identifier")));
                        }
                        if cursor.at(&Token::Comma) {
                            let start = cursor.position();
                            cursor.bump();
                            record_error(cursor, events, start);
                        } else {
                            skip_to(cursor, events, parameter_boundary, &boundary);
                        }
                        reported = true;
                    }
                } else if cursor.eat(&Token::Comma).is_some() {
                    need_name = true;
                    reported = false;
                } else {
                    if !reported {
                        recovery.report(cursor.error(Expected::Token(&Token::Comma)));
                    }
                    skip_to(cursor, events, parameter_boundary, &boundary);
                    need_name = matches!(cursor.peek_token(), Some(Token::Identifier(_)));
                    reported = true;
                }
            }
        },
    )
}

/// List-local synchronization points. Caller-owned boundaries are supplied
/// separately so they can stop recovery even inside unbalanced angle text.
fn parameter_boundary(cursor: &Cursor<'_>) -> bool {
    matches!(
        cursor.peek_token(),
        Some(Token::Identifier(_) | Token::Comma | Token::GreaterThan)
    )
}

#[cfg(test)]
mod tests;
