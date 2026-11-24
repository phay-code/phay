//! Operator, primary, and postfix recognition within one cursor scope.
//!
//! Literals and names retain original tokens. Name paths are flat and their type
//! arguments use the type budget. Grouping, tuples,
//! records, blocks, and calls enter groups under the same depth budget as
//! function bodies. Postfix suffixes form a flat, left-to-right chain without recursive
//! descent per suffix or shifting already-emitted events.
//! Prefix/infix operations use an explicit stack and completed-operand wrap events;
//! operator count adds neither recursive recognition nor recursive ownership.

use super::records;
use crate::cst::CstKind;
use crate::parser::blocks::parse_block;
use crate::parser::grammar::{
    Event, GrammarKind, GroupBudget, Recovery, at_group, at_parentheses, parse_group,
    parse_group_items, parse_node, record_error, skip_to,
};
use crate::parser::statements::at_statement_marker;
use crate::parser::types::{parse_name_segment, parse_optional_generic_arguments};
use crate::parser::{Cursor, Expected, MAX_EXPRESSION_NESTING, ParseError};
use crate::source::CstId;
use crate::token::{Delimiter, Token};

mod functions;

/// Parses one expression, including leading trivia. Trailing trivia stays
/// unconsumed unless recovery skips through the end of the scope.
/// Initial failure changes neither cursor nor events. Malformed string tokens
/// remain recognizable without repeating lexical checks. Value group interiors
/// use the expression budget; explicit type arguments use the separate type budget.
pub(in crate::parser) fn parse_expression(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_expression_until(cursor, events, recovery, |_| false)
}

/// Recognizes an expression without consuming a caller-owned boundary.
/// The caller can add boundaries to the current scope's commas and closers.
/// Boundaries apply during operand and name recovery as well as recognition.
/// Nested groups use their own expression rules.
/// Initial failure leaves the cursor, events, and recovery unchanged.
pub(in crate::parser) fn parse_expression_until(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    boundary: impl Fn(&Cursor<'_>) -> bool,
) -> Result<(), ParseError> {
    let at_boundary = |cursor: &Cursor<'_>| {
        matches!(
            cursor.peek_token(),
            Some(
                Token::Comma
                    | Token::Semicolon
                    | Token::CloseParen
                    | Token::CloseBracket
                    | Token::CloseBrace
            )
        ) || boundary(cursor)
    };
    parse_bounded_expression(cursor, events, recovery, &at_boundary)
}

/// Parses inside the current scope, including function bodies that reuse the
/// enclosing boundary. Nested groups install their own boundary in their scope.
fn parse_bounded_expression(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    boundary: &dyn Fn(&Cursor<'_>) -> bool,
) -> Result<(), ParseError> {
    if boundary(cursor) || !starts_expression(cursor) {
        return Err(cursor.error(Expected::Item("expression")));
    }
    parse_node(GrammarKind::Expression, cursor, events, |cursor, events| {
        let mut operators: Vec<Operator> = Vec::new();
        loop {
            // A prefix begins the pending operand; it cannot reduce a power
            // that is still waiting for that operand, as in `2^-3`.
            while !boundary(cursor) && cursor.at(&Token::Minus) {
                operators.push(Operator {
                    kind: GrammarKind::UnaryExpression,
                    precedence: NEGATION_PRECEDENCE,
                    start: cursor.position(),
                });
                cursor.bump();
            }
            if boundary(cursor) || !starts_primary(cursor) {
                recovery.report_once(cursor.error(Expected::Item("expression")));
                if recover_operand(cursor, events, boundary) {
                    // Retry at a real operand, including any new prefix minuses.
                    continue;
                }
                break;
            }
            let mut start = cursor.position();
            parse_postfix(cursor, events, recovery, boundary)?;
            if boundary(cursor) {
                break;
            }
            let Some((precedence, right)) = binary_precedence(cursor.peek_token()) else {
                break;
            };
            while operators.last().is_some_and(|op| {
                op.precedence > precedence || (op.precedence == precedence && !right)
            }) {
                let op = operators.pop().unwrap();
                // The completed operation becomes the next operator's left operand.
                start = op.start;
                op.finish(cursor, events);
            }
            operators.push(Operator {
                kind: GrammarKind::BinaryExpression,
                precedence,
                start,
            });
            cursor.bump();
        }
        while let Some(op) = operators.pop() {
            op.finish(cursor, events);
        }
        Ok(())
    })
}

/// After an operator or function arrow, keep unexpected input under Error
/// until the next expression start or boundary. Fixed groups are single
/// cursor items. Angle tokens are comparison punctuation here, not delimiters:
/// an extra `<` must not hide a following operand or a later list item or field.
fn recover_operand(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    boundary: &dyn Fn(&Cursor<'_>) -> bool,
) -> bool {
    let start = cursor.position();
    let found_operand = loop {
        if cursor.peek().is_none() || boundary(cursor) {
            break false;
        }
        if starts_expression(cursor) {
            break true;
        }
        cursor.bump();
    };
    if cursor.position() != start {
        record_error(cursor, events, start);
    }
    found_operand
}

/// A pending prefix/infix operation; explicit stacks keep chains nonrecursive.
struct Operator {
    kind: GrammarKind,
    precedence: u8,
    start: usize,
}

impl Operator {
    /// Reduces one real operator over the completed source suffix in this scope.
    fn finish(self, cursor: &Cursor<'_>, events: &mut Vec<Event>) {
        events.push(Event::Wrap {
            kind: self.kind,
            start: self.start,
            position: cursor.position(),
        });
    }
}

/// Unary minus sits between power and multiplication.
const NEGATION_PRECEDENCE: u8 = 7;

/// Returns precedence and right-associativity; higher numbers bind tighter.
fn binary_precedence(token: Option<&Token>) -> Option<(u8, bool)> {
    Some((
        match token? {
            Token::PipePipe => 1,
            Token::AmpersandAmpersand => 2,
            Token::EqualsEquals | Token::BangEquals => 3,
            Token::LessThan
            | Token::LessThanEquals
            | Token::GreaterThan
            | Token::GreaterThanEquals => 4,
            Token::Plus | Token::Minus => 5,
            Token::Star | Token::Slash | Token::Percent => 6,
            Token::Caret => return Some((8, true)),
            _ => return None,
        },
        false,
    ))
}

/// One primary followed by a flat postfix chain, before any operators.
fn parse_postfix(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    boundary: &dyn Fn(&Cursor<'_>) -> bool,
) -> Result<(), ParseError> {
    let marker = events.len();
    let position = cursor.position();
    events.push(Event::Placeholder);
    parse_primary(cursor, events, recovery, boundary)?;
    let mut postfix = false;
    while !boundary(cursor) && starts_suffix(cursor) {
        if !postfix {
            events[marker] = Event::Start {
                kind: GrammarKind::PostfixExpression,
                position,
            };
            postfix = true;
        }
        if cursor.at(&Token::Dot) {
            parse_projection(cursor, events, recovery, boundary)?;
        } else {
            parse_group(
                GrammarKind::CallSuffix,
                GroupBudget::Expression,
                cursor,
                events,
                recovery,
                parse_elements,
                starts_expression,
            )?;
        }
    }
    if postfix {
        events.push(Event::Finish {
            position: cursor.position(),
        });
    }
    Ok(())
}

/// Recognizes one already-selected primary, preserving original group structure.
fn parse_primary(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    boundary: &dyn Fn(&Cursor<'_>) -> bool,
) -> Result<(), ParseError> {
    let parenthesized = at_parentheses(cursor);
    if parenthesized || matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
        let after = cursor
            .remaining()
            .iter()
            .copied()
            .filter(|id| !matches!(cursor.cst.token(*id), Some(Token::Trivia(_))))
            .nth(1);
        if after.and_then(|id| cursor.cst.token(id)) == Some(&Token::Arrow) {
            return functions::parse_function(cursor, events, recovery, boundary);
        }
        return if parenthesized {
            parse_parentheses(cursor, events, recovery)
        } else {
            parse_name(cursor, events, recovery, boundary, after)
        };
    }
    if at_group(cursor, Delimiter::Brace) {
        // At the limit neither form needs interior lookahead; the group parser
        // keeps the rejected brace group intact.
        if recovery.expression_depth < MAX_EXPRESSION_NESTING {
            let interior = Cursor::new(cursor.cst, cursor.peek().unwrap()).unwrap();
            if records::starts_record(&interior) {
                return records::parse_record(cursor, events, recovery);
            }
        }
        return parse_block(cursor, events, recovery);
    }
    let kind = match cursor.peek_token() {
        Some(Token::StringLiteral(_)) => GrammarKind::StringLiteralExpression,
        Some(Token::NumericLiteral(_)) => GrammarKind::NumericLiteralExpression,
        _ => unreachable!("expression start must identify a supported primary"),
    };
    parse_node(kind, cursor, events, |cursor, _| {
        cursor.bump();
        Ok(())
    })
}

/// Keeps a lone bare identifier in its own expression kind. A `::` or bracket
/// group after the first name commits to a flat path before any value suffixes.
fn parse_name(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    boundary: &dyn Fn(&Cursor<'_>) -> bool,
    after_name: Option<CstId>,
) -> Result<(), ParseError> {
    let is_path = after_name.is_some_and(|id| {
        cursor.cst.token(id) == Some(&Token::ColonColon)
            || cursor
                .cst
                .node(id)
                .is_some_and(|node| node.kind() == CstKind::Group(Delimiter::Bracket))
    });
    if !is_path {
        return parse_node(
            GrammarKind::IdentifierExpression,
            cursor,
            events,
            |cursor, _| {
                cursor.bump();
                Ok(())
            },
        );
    }

    parse_node(
        GrammarKind::NamePathExpression,
        cursor,
        events,
        |cursor, events| {
            let segment = GrammarKind::NameSegment;
            parse_name_segment(segment, cursor, events, recovery)?;
            let at_name =
                |cursor: &Cursor<'_>| matches!(cursor.peek_token(), Some(Token::Identifier(_)));
            while !boundary(cursor) && cursor.eat(&Token::ColonColon).is_some() {
                if boundary(cursor) || !at_name(cursor) {
                    recovery.report_once(cursor.error(Expected::Item("identifier")));
                    skip_to(
                        cursor,
                        events,
                        |cursor| {
                            boundary(cursor)
                                || at_name(cursor)
                                || cursor.at(&Token::ColonColon)
                                || starts_suffix(cursor)
                                || binary_precedence(cursor.peek_token()).is_some()
                        },
                        |_| false, // `<` and `>` are operator stops, not skipped angle text.
                    );
                }
                if !boundary(cursor) && at_name(cursor) {
                    parse_name_segment(segment, cursor, events, recovery)?;
                }
            }
            Ok(())
        },
    )
}

/// Suffix lookahead ignores trivia, including newlines. After a primary,
/// parentheses are calls rather than new primary expressions.
fn starts_suffix(cursor: &Cursor<'_>) -> bool {
    cursor.at(&Token::Dot) || at_parentheses(cursor)
}

/// A dot commits to projection. Missing names recover at identifiers or later
/// suffixes, leaving binary operators and scope boundaries for their owners.
/// A real name token may carry type arguments, independent of any later call.
fn parse_projection(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    boundary: &dyn Fn(&Cursor<'_>) -> bool,
) -> Result<(), ParseError> {
    parse_node(
        GrammarKind::ProjectionSuffix,
        cursor,
        events,
        |cursor, events| {
            cursor.expect(&Token::Dot)?;
            if boundary(cursor) || !matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
                recovery.report_once(cursor.error(Expected::Item("identifier")));
                skip_to(
                    cursor,
                    events,
                    |cursor| {
                        boundary(cursor)
                            || matches!(cursor.peek_token(), Some(Token::Identifier(_)))
                            || starts_suffix(cursor)
                            || binary_precedence(cursor.peek_token()).is_some()
                    },
                    // An unmatched `<` in skipped text cannot hide a direct
                    // statement boundary. Keep comma recovery angle-local.
                    |cursor| boundary(cursor) && at_statement_marker(cursor),
                );
            }
            if !boundary(cursor) && matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
                cursor.bump();
                if !boundary(cursor) {
                    parse_optional_generic_arguments(cursor, events, recovery)?;
                }
            }
            Ok(())
        },
    )
}

/// A unary minus or primary form can start an expression.
pub(in crate::parser) fn starts_expression(cursor: &Cursor<'_>) -> bool {
    cursor.at(&Token::Minus) || starts_primary(cursor)
}

fn starts_primary(cursor: &Cursor<'_>) -> bool {
    matches!(
        cursor.peek_token(),
        Some(Token::StringLiteral(_) | Token::NumericLiteral(_) | Token::Identifier(_))
    ) || at_parentheses(cursor)
        || at_group(cursor, Delimiter::Brace)
}

/// Classifies parentheses from their original direct children, not recovered
/// element counts. Empty interiors or real commas indicate tuples; other
/// interiors indicate grouping. Nested commas cannot change the outer kind.
/// The lookahead is linear in direct children and never enters nested groups.
fn parse_parentheses(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    // Rejected groups need no classification or interior lookahead. The shared
    // helper retains the whole group under Error before invoking its callback.
    if recovery.expression_depth >= MAX_EXPRESSION_NESTING {
        return parse_group(
            GrammarKind::ParenthesizedExpression,
            GroupBudget::Expression,
            cursor,
            events,
            recovery,
            parse_expression,
            starts_expression,
        );
    }
    let id = cursor.peek().unwrap();
    let inner = Cursor::new(cursor.cst, id).unwrap();
    let tuple = inner.peek().is_none()
        || inner
            .children
            .iter()
            .any(|id| cursor.cst.token(*id) == Some(&Token::Comma));
    let kind = if tuple {
        GrammarKind::TupleExpression
    } else {
        GrammarKind::ParenthesizedExpression
    };
    parse_group(
        kind,
        GroupBudget::Expression,
        cursor,
        events,
        recovery,
        |cursor, events, recovery| {
            if tuple {
                parse_elements(cursor, events, recovery)
            } else {
                parse_expression(cursor, events, recovery)
            }
        },
        starts_expression,
    )
}

/// Shares empty/trailing-comma rules and local list recovery with type groups.
/// Items are full expressions; commas and enclosing closers stay group-local.
fn parse_elements(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group_items(
        cursor,
        events,
        recovery,
        "expression",
        parse_expression,
        starts_expression,
    )
}

#[cfg(test)]
mod tests;
