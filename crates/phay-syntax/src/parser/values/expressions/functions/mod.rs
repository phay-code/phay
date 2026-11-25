//! Function primaries with a bare name or wildcard, or a parenthesized list of
//! parameter patterns.

use super::{parse_bounded_expression, recover_operand, starts_expression};
use crate::parser::grammar::{
    Event, GrammarKind, GroupBudget, Recovery, at_parentheses, can_descend_expression, parse_group,
    parse_group_items, parse_node, skip_to,
};
use crate::parser::patterns::{parse_pattern, starts_pattern};
use crate::parser::types::{parse_annotation, starts_annotation};
use crate::parser::{Cursor, Expected, MAX_EXPRESSION_NESTING, ParseError};
use crate::token::Token;

/// Parses a function after the caller has recognized a parameter head and arrow.
/// Parameters and the body use the expression depth budget independently; type
/// annotations use the type budget. The body inherits the caller's boundary.
pub(super) fn parse_function(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    boundary: &dyn Fn(&Cursor<'_>) -> bool,
) -> Result<(), ParseError> {
    parse_node(
        GrammarKind::FunctionExpression,
        cursor,
        events,
        |cursor, events| {
            let parameters_rejected = if at_parentheses(cursor) {
                let rejected = recovery.expression_depth >= MAX_EXPRESSION_NESTING;
                parse_group(
                    GrammarKind::FunctionParameters,
                    GroupBudget::Expression,
                    cursor,
                    events,
                    recovery,
                    parse_parameters,
                    starts_pattern,
                )?;
                rejected
            } else {
                parse_parameter(cursor, events, recovery)?;
                false
            };
            cursor.expect(&Token::Arrow)?;

            if parameters_rejected {
                skip_to(cursor, events, |_| false, boundary);
                Ok(())
            } else {
                parse_body(cursor, events, recovery, boundary)
            }
        },
    )
}

/// After the real arrow, recover like an operand: leave the caller's boundary
/// untouched, or resume at a full expression. Rejected bodies stay opaque;
/// skipping their direct children cannot consume the next list item or statement.
fn parse_body(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    boundary: &dyn Fn(&Cursor<'_>) -> bool,
) -> Result<(), ParseError> {
    if boundary(cursor) || !starts_expression(cursor) {
        recovery.report_once(cursor.error(Expected::Item("expression")));
        if !recover_operand(cursor, events, boundary) {
            return Ok(());
        }
    }
    if !can_descend_expression(cursor, recovery) {
        skip_to(cursor, events, |_| false, boundary);
        return Ok(());
    }
    recovery.expression_depth += 1;
    let result = parse_bounded_expression(cursor, events, recovery, boundary);
    recovery.expression_depth -= 1;
    result
}

fn parse_parameters(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group_items(
        cursor,
        events,
        recovery,
        "parameter",
        parse_parameter,
        starts_pattern,
    )
}

/// Parses one pattern with an optional annotation on the whole parameter. In
/// the bare form, the caller has already recognized an identifier and arrow,
/// so no group or annotation can occur.
fn parse_parameter(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    debug_assert!(starts_pattern(cursor));
    parse_node(
        GrammarKind::FunctionParameter,
        cursor,
        events,
        |cursor, events| {
            parse_pattern(cursor, events, recovery)?;
            if cursor.eat(&Token::Colon).is_some() {
                if starts_annotation(cursor) {
                    parse_annotation(cursor, events, recovery)?;
                } else {
                    recovery.report_once(cursor.error(Expected::Item("type annotation")));
                }
            }
            Ok(())
        },
    )
}

#[cfg(test)]
mod tests;
