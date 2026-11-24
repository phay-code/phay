//! Function types with tuple or shorthand parameters and complete return types.
//!
//! A provisional event wraps the parsed parameter syntax only when a following
//! arrow commits to a function type. Return types recurse into the full type
//! grammar under the shared type nesting budget.

use super::{parse_tuple, parse_type, parse_type_ref, starts_type};
use crate::parser::grammar::{Event, GrammarKind, Recovery, at_parentheses, can_descend, skip_to};
use crate::parser::{Cursor, Expected, MAX_TYPE_NESTING, ParseError};
use crate::token::Token;

/// Parses a tuple or reference atom and wraps it in a function type only when
/// it can be followed by `-> Type`. A reference with a tuple suffix cannot use
/// the shorthand. Header and reference suffixes call the tuple rule directly.
pub(super) fn parse_tuple_or_reference_atom(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    let marker = events.len();
    let position = cursor.position();
    events.push(Event::Placeholder);
    let tuple_rejected = if at_parentheses(cursor) {
        let rejected = recovery.depth >= MAX_TYPE_NESTING;
        parse_tuple(cursor, events, recovery)?;
        rejected
    } else {
        debug_assert!(matches!(cursor.peek_token(), Some(Token::Identifier(_))));
        if parse_type_ref(cursor, events, recovery)? {
            return Ok(());
        }
        false
    };
    if cursor.eat(&Token::Arrow).is_none() {
        return Ok(());
    }
    events[marker] = Event::Start {
        kind: GrammarKind::FunctionType,
        position,
    };
    // A rejected parameter group already explains this over-depth function type.
    // Skip its return as well instead of issuing another limit/missing-type error.
    let result = if tuple_rejected {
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

/// Commas belong to enclosing lists, not the return type.
/// Fixed-group closers are outside the cursor; infix operators belong to a full
/// return type and must not become boundaries when skipping a rejected return.
fn at_return_boundary(cursor: &Cursor<'_>) -> bool {
    cursor.at(&Token::Comma)
}

/// Retains an over-depth return without descending through groups or arrows.
fn skip_return(cursor: &mut Cursor<'_>, events: &mut Vec<Event>) {
    skip_to(cursor, events, at_return_boundary, |_| false);
}

#[cfg(test)]
mod tests;
