//! Tuple-prefixed function types and their complete return types.
//!
//! A provisional event wraps a parsed tuple only when a following arrow commits
//! to a function type. Tuple scopes and IDs stay unchanged. Return types recurse
//! into the full type grammar under the shared type nesting budget.

use super::{parse_tuple, parse_type, starts_type};
use crate::parser::grammar::{Event, GrammarKind, Recovery, at_parentheses, can_descend, skip_to};
use crate::parser::{Cursor, Expected, MAX_TYPE_NESTING, ParseError};
use crate::token::Token;

/// Parses a recognized parenthesis group as a tuple, optionally followed by
/// `-> Type`. Only type atoms use this rule; header and reference suffixes call
/// the tuple rule directly. Leading trivia belongs to a committed function type,
/// otherwise to the tuple's parent. Recognition allocates no syntax identities.
pub(super) fn parse_tuple_or_function(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    debug_assert!(at_parentheses(cursor));
    let marker = events.len();
    let position = cursor.position();
    events.push(Event::Placeholder);
    let parameters_rejected = recovery.depth >= MAX_TYPE_NESTING;
    parse_tuple(cursor, events, recovery)?;
    if cursor.eat(&Token::Arrow).is_none() {
        return Ok(());
    }
    events[marker] = Event::Start {
        kind: GrammarKind::FunctionType,
        position,
    };
    // A rejected parameter group already explains this over-depth function type.
    // Skip its return as well instead of issuing another limit/missing-type error.
    let result = if parameters_rejected {
        skip_return(cursor, events);
        Ok(())
    } else {
        parse_return(cursor, events, recovery)
    };
    events.push(Event::Finish {
        position: cursor.position(),
    });
    result
}

/// Recognizes a complete return type, making arrow chains right-associative.
/// Missing types recover at a type start or enclosing list punctuation. A
/// rejected return stays opaque, and its budget is restored before siblings.
fn parse_return(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !starts_type(cursor) {
        recovery.report_once(cursor.error(Expected::Item("type")));
        skip_to(
            cursor,
            events,
            |cursor| starts_type(cursor) || at_return_boundary(cursor),
            |_| false,
        );
    }
    if !starts_type(cursor) {
        return Ok(());
    }
    if !can_descend(cursor, recovery) {
        skip_return(cursor, events);
        return Ok(());
    }
    recovery.depth += 1;
    let result = parse_type(cursor, events, recovery);
    recovery.depth -= 1;
    result
}

/// Commas and angle closers belong to enclosing lists, not the return type.
/// Fixed-group closers are outside the cursor; infix operators belong to a full
/// return type and must not become boundaries when skipping a rejected return.
fn at_return_boundary(cursor: &Cursor<'_>) -> bool {
    matches!(cursor.peek_token(), Some(Token::Comma | Token::GreaterThan))
}

/// Retains an over-depth return without descending through groups or arrows.
fn skip_return(cursor: &mut Cursor<'_>, events: &mut Vec<Event>) {
    skip_to(cursor, events, at_return_boundary, |_| false);
}

#[cfg(test)]
mod tests;
