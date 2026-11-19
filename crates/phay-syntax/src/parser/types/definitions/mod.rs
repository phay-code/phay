//! Optional-body type definitions with shared identifier-only parameters.
//!
//! Header tuples and the body delegate to the type parser. Header recovery
//! preserves a following tuple, visible `=` and `type` tokens, as well as `|` and
//! `&`, even inside unbalanced angle text. Parameter lists delegate to
//! `parameters`; fixed groups remain atomic. No binding or name checks occur.

use super::{parameters, parse_tuple, parse_type, starts_type};
use crate::parser::grammar::{
    Event, GrammarKind, GroupBudget, Recovery, at_parentheses, can_descend, parse_group,
    parse_node, skip_to,
};
use crate::parser::{Cursor, Expected, ParseError};
use crate::token::Token;

/// Recognizes one definition, including singleton tuple wrappers. Initial failure is
/// non-consuming; once committed, all emitted events finish even with missing
/// header fields, tuple elements, or explicit body syntax. The optional tuple
/// follows parameter declarations and precedes `=`. Without `=`, the declaration is
/// bodyless and leaves following infix/list punctuation to its owner. With `=`,
/// its body consumes a complete type under the shared recursion budget.
pub(in crate::parser) fn parse_definition(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if at_parentheses(cursor) {
        return parse_group(
            GrammarKind::Tuple,
            GroupBudget::Type,
            cursor,
            events,
            recovery,
            parse_definition_element,
            starts_definition,
        );
    }
    if !cursor.at(&Token::Type) {
        return Err(cursor.error(Expected::Token(&Token::Type)));
    }
    parse_node(
        GrammarKind::TypeDefinition,
        cursor,
        events,
        |cursor, events| {
            cursor.bump();
            if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
                cursor.bump();
            } else {
                recovery.report(cursor.error(Expected::Item("identifier")));
                skip_to(
                    cursor,
                    events,
                    |cursor| {
                        at_parentheses(cursor)
                            || matches!(
                                cursor.peek_token(),
                                Some(
                                    Token::Identifier(_)
                                        | Token::LessThan
                                        | Token::Equals
                                        | Token::Type
                                        | Token::Pipe
                                        | Token::Ampersand
                                        | Token::Comma
                                        | Token::GreaterThan
                                )
                            )
                    },
                    header_boundary,
                );
                if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
                    cursor.bump();
                }
            }
            if cursor.at(&Token::LessThan) {
                parameters::parse_parameters(cursor, events, recovery, header_boundary)?;
            }
            if at_parentheses(cursor) {
                parse_tuple(cursor, events, recovery)?;
            }
            if cursor.eat(&Token::Equals).is_none() {
                return Ok(());
            }
            if !starts_type(cursor) {
                recovery.report_once(cursor.error(Expected::Item("type")));
                skip_to(
                    cursor,
                    events,
                    |cursor| {
                        starts_type(cursor)
                            || matches!(
                                cursor.peek_token(),
                                Some(Token::Comma | Token::GreaterThan)
                            )
                    },
                    |_| false,
                );
            }
            if !starts_type(cursor) {
                return Ok(());
            }
            if !can_descend(cursor, recovery) {
                skip_to(
                    cursor,
                    events,
                    |cursor| matches!(cursor.peek_token(), Some(Token::Comma | Token::GreaterThan)),
                    |_| false,
                );
                return Ok(());
            }
            recovery.depth += 1;
            parse_type(cursor, events, recovery)?;
            recovery.depth -= 1;
            Ok(())
        },
    )
}

/// Parses the sole element of a standalone definition's tuple wrapper, including
/// its optional trailing comma. The enclosing scope rejects further input, so
/// this does not accept multi-element tuples or consume a root-level comma.
fn parse_definition_element(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_definition(cursor, events, recovery)?;
    cursor.eat(&Token::Comma);
    Ok(())
}

/// Singleton tuples may wrap a standalone definition as well as a definition operand.
pub(in crate::parser) fn starts_definition(cursor: &Cursor<'_>) -> bool {
    cursor.at(&Token::Type) || at_parentheses(cursor)
}

/// Header markers and tuple groups cannot occur in parameter declarations.
/// Preserve them even when skipped angle brackets are unbalanced, so tuple
/// elements and the body can still be recognized after a missing `>`.
fn header_boundary(cursor: &Cursor<'_>) -> bool {
    at_parentheses(cursor)
        || matches!(
            cursor.peek_token(),
            Some(Token::Equals | Token::Type | Token::Pipe | Token::Ampersand)
        )
}

#[cfg(test)]
mod tests;
