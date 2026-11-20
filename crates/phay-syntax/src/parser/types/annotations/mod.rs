//! Optional type-parameter prefixes followed by a full type.
//!
//! Annotations wrap existing type grammar without becoming type atoms themselves.
//! Parameter lists share identifier-only recognition with type definitions.

use super::{parameters, parse_type, starts_type};
use crate::parser::grammar::{Event, GrammarKind, Recovery, parse_node, skip_to};
use crate::parser::{Cursor, Expected, ParseError};
use crate::token::Token;

/// Parses `[ TypeParameters ] Type`, excluding any preceding declaration colon.
/// Initial failure consumes nothing and emits no events. A bracket group commits to an
/// annotation even if its list or following type is missing. The prefix adds
/// no recursive type depth and performs no binding or polymorphism checks.
pub(in crate::parser) fn parse_annotation(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !starts_annotation(cursor) {
        return Err(cursor.error(Expected::Item("type annotation")));
    }
    parse_node(
        GrammarKind::TypeAnnotation,
        cursor,
        events,
        |cursor, events| {
            if parameters::starts_parameters(cursor) {
                parameters::parse_parameters(cursor, events, recovery)?;
            }
            if !starts_type(cursor) {
                recovery.report_once(cursor.error(Expected::Item("type")));
                skip_to(
                    cursor,
                    events,
                    |cursor| starts_type(cursor) || at_boundary(cursor),
                    |cursor| cursor.at(&Token::Equals),
                );
            }
            if starts_type(cursor) {
                parse_type(cursor, events, recovery)?;
            }
            Ok(())
        },
    )
}

/// A leading parameter list or any ordinary type starts an annotation.
pub(in crate::parser) fn starts_annotation(cursor: &Cursor<'_>) -> bool {
    parameters::starts_parameters(cursor) || starts_type(cursor)
}

/// Leave list punctuation and any initializer marker for the enclosing rule.
/// Complete `Type` parsing still gives type-definition bodies their usual greedy `=`.
fn at_boundary(cursor: &Cursor<'_>) -> bool {
    matches!(cursor.peek_token(), Some(Token::Comma | Token::Equals))
}

#[cfg(test)]
mod tests;
