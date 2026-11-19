//! Recursive-descent recognition of unions, intersections, references, definitions,
//! tuples, collections, records, and literal types.
//!
//! Each grammar rule has its own parser. Type references keep path segments as
//! siblings, as do operands within a union or intersection. Intersections bind
//! tighter than unions. Generic arguments, tuple/collection/record interiors,
//! definition bodies, and function returns recurse under one shared depth limit.
//! Record types and function types delegate to their own modules. Type
//! definitions and annotations share the identifier-only type parameter parser.
//! Parsers consume a prefix of one scope, leaving enclosing punctuation to callers.
//!
//! Output records nested grammar boundaries at raw cursor positions, not owned
//! syntax nodes. This leaves source IDs and the grouped CST untouched and avoids
//! recursively owned parser output. Recovery completes balanced events, retaining
//! skipped ranges as error nodes and leaving enclosing punctuation to its owner.

use super::grammar::{
    Event, GrammarKind, GroupBudget, Recovery, at_group, at_parentheses, can_descend, parse_group,
    parse_group_items, parse_node, record_error, skip_to, skip_unexpected,
};
use super::{Cursor, Expected, ParseError};
use crate::token::{Delimiter, NumericLiteral, Token};

mod annotations;
mod definitions;
mod functions;
mod parameters;
mod records;

pub(super) use annotations::{parse_annotation, starts_annotation};
pub(super) use definitions::{parse_definition, starts_definition};

/// Parses one `Type`. Unrecognized significant input fails
/// with one "type" expectation without consumption. Valid recognition leaves
/// trailing trivia and enclosing punctuation unconsumed; recovery can consume
/// trailing trivia at a scope boundary. This rule is not an EOF check.
/// Appends events without replacing earlier output from the same cursor scope.
/// Initial recognition failure changes neither input nor events. Once an
/// operand commits to a type, local recovery always completes its events.
pub(super) fn parse_type(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !starts_type(cursor) {
        return Err(cursor.error(Expected::Item("type")));
    }
    parse_node(GrammarKind::Type, cursor, events, |cursor, events| {
        parse_union(cursor, events, recovery)
    })
}

/// Types can begin with a reference, declaration, tuple, collection, record, or literal.
/// This deliberately permits declarations in generic arguments and both infix forms.
pub(super) fn starts_type(cursor: &Cursor<'_>) -> bool {
    matches!(
        cursor.peek_token(),
        Some(
            Token::Identifier(_)
                | Token::Type
                | Token::StringLiteral(_)
                | Token::NumericLiteral(_)
                | Token::Minus
        )
    ) || at_parentheses(cursor)
        || at_group(cursor, Delimiter::Bracket)
        || at_group(cursor, Delimiter::Brace)
}

/// Parses a union of intersections, giving `&` higher precedence than `|`.
fn parse_union(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_infix_chain(
        cursor,
        events,
        recovery,
        GrammarKind::Union,
        &Token::Pipe,
        parse_intersection,
    )
}

/// Parses an intersection of atoms; any unconsumed pipe belongs to the union rule.
fn parse_intersection(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_infix_chain(
        cursor,
        events,
        recovery,
        GrammarKind::Intersection,
        &Token::Ampersand,
        parse_atom,
    )
}

/// Records a flat infix chain, activating a provisional marker only when its
/// operator occurs. Initial failure changes no events; recognized operands must
/// recover internally. Recovery resumes at another operand or operator, leaving
/// lower-precedence pipes, list punctuation, and scope boundaries to their owner.
/// The loop, not recursive folding, handles arbitrarily long same-operator chains.
/// `kind` and `operator` must describe either a union with intersection operands
/// or an intersection with atom operands.
fn parse_infix_chain(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    kind: GrammarKind,
    operator: &Token,
    parse_operand: impl Fn(&mut Cursor<'_>, &mut Vec<Event>, &mut Recovery) -> Result<(), ParseError>,
) -> Result<(), ParseError> {
    if !starts_type(cursor) {
        return Err(cursor.error(Expected::Item("type")));
    }
    let marker = events.len();
    let position = cursor.position();
    events.push(Event::Placeholder);
    parse_operand(cursor, events, recovery)?;
    let mut infix = false;
    while cursor.eat(operator).is_some() {
        infix = true;
        events[marker] = Event::Start { kind, position };
        if let Err(error) = parse_operand(cursor, events, recovery) {
            recovery.report_once(error);
            skip_to(
                cursor,
                events,
                |cursor| {
                    starts_type(cursor)
                        || cursor.at(operator)
                        || matches!(
                            cursor.peek_token(),
                            Some(Token::Pipe | Token::Comma | Token::GreaterThan)
                        )
                },
                |_| false,
            );
            if starts_type(cursor) {
                parse_operand(cursor, events, recovery)?;
            }
        }
    }
    if infix {
        events.push(Event::Finish {
            position: cursor.position(),
        });
    }
    Ok(())
}

/// Definitions and function types consume complete right-hand types. A tuple
/// prefix becomes a function only when followed by an arrow; reference and
/// definition header suffixes remain ordinary tuples.
fn parse_atom(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if at_parentheses(cursor) {
        functions::parse_tuple_or_function(cursor, events, recovery)
    } else if at_group(cursor, Delimiter::Bracket) {
        parse_collection(cursor, events, recovery)
    } else if at_group(cursor, Delimiter::Brace) {
        records::parse_record(cursor, events, recovery)
    } else if cursor.at(&Token::Type) {
        definitions::parse_definition(cursor, events, recovery)
    } else if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
        parse_type_ref(cursor, events, recovery)
    } else if matches!(cursor.peek_token(), Some(Token::StringLiteral(_))) {
        parse_string_literal_type(cursor, events)
    } else if matches!(
        cursor.peek_token(),
        Some(Token::NumericLiteral(_) | Token::Minus)
    ) {
        parse_numeric_literal_type(cursor, events, recovery)
    } else {
        Err(cursor.error(Expected::Item("type")))
    }
}

/// Parses one string token as a singleton type without decoding its spelling.
/// Lexically malformed strings retain this shape and their existing diagnostics.
/// No suffix or recursive nesting budget belongs to a literal.
fn parse_string_literal_type(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
) -> Result<(), ParseError> {
    if !matches!(cursor.peek_token(), Some(Token::StringLiteral(_))) {
        return Err(cursor.error(Expected::Item("type")));
    }
    parse_node(
        GrammarKind::StringLiteralType,
        cursor,
        events,
        |cursor, _| {
            cursor.bump();
            Ok(())
        },
    )
}

/// Parses `["-"] (Decimal | Integer ["/" Integer])`, including inter-token trivia.
/// A real minus or slash commits to an incomplete singleton on missing numbers.
/// No conversion, denominator validation, or recursive depth cost belongs here.
fn parse_numeric_literal_type(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_node(
        GrammarKind::NumericLiteralType,
        cursor,
        events,
        |cursor, _| {
            cursor.eat(&Token::Minus);
            let integer = matches!(
                cursor.peek_token(),
                Some(Token::NumericLiteral(NumericLiteral::Integer(_)))
            );
            if !matches!(cursor.peek_token(), Some(Token::NumericLiteral(_))) {
                recovery.report_once(cursor.error(Expected::Item("number")));
                return Ok(());
            }
            cursor.bump();
            if integer && cursor.eat(&Token::Slash).is_some() {
                if matches!(
                    cursor.peek_token(),
                    Some(Token::NumericLiteral(NumericLiteral::Integer(_)))
                ) {
                    cursor.bump();
                } else {
                    recovery.report_once(cursor.error(Expected::Item("integer")));
                }
            }
            Ok(())
        },
    )
}

/// Parses a possibly empty tuple, including singleton grouping and suffix tuples.
/// The original parenthesis group owns both real delimiters; its interior cursor
/// cannot consume punctuation from an enclosing tuple or argument list.
fn parse_tuple(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group(
        GrammarKind::Tuple,
        GroupBudget::Type,
        cursor,
        events,
        recovery,
        parse_type_elements,
        starts_type,
    )
}

/// Parses a possibly empty collection, retaining its original bracket group.
/// Elements use full types; singleton collections remain collections, not grouping.
fn parse_collection(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group(
        GrammarKind::Collection,
        GroupBudget::Type,
        cursor,
        events,
        recovery,
        parse_type_elements,
        starts_type,
    )
}

/// Recognizes comma-separated full types within one tuple or collection scope.
/// Missing items and separators recover locally; empty lists and one trailing
/// comma are valid.
/// Each iteration consumes input, changes the expected slot, or ends at the
/// group's boundary. Skipped nested angle text cannot supply outer list separators.
fn parse_type_elements(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group_items(cursor, events, recovery, "type", parse_type, starts_type)
}

/// Parses flat path segments followed by at most one optional tuple. The suffix
/// belongs to the whole reference, not a segment. Consuming `::` commits to another
/// segment: a missing identifier is diagnosed and synchronized locally, not
/// silently accepted as the end of a valid prefix.
fn parse_type_ref(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_node(GrammarKind::TypeRef, cursor, events, |cursor, events| {
        parse_type_segment(cursor, events, recovery)?;
        while cursor.eat(&Token::ColonColon).is_some() {
            if let Err(error) = parse_type_segment(cursor, events, recovery) {
                recovery.report(error);
                skip_to(
                    cursor,
                    events,
                    |cursor| {
                        at_parentheses(cursor)
                            || matches!(
                                cursor.peek_token(),
                                Some(
                                    Token::Identifier(_)
                                        | Token::ColonColon
                                        | Token::Type
                                        | Token::Comma
                                        | Token::GreaterThan
                                        | Token::Pipe
                                        | Token::Ampersand
                                )
                            )
                    },
                    |_| false,
                );
                if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
                    parse_type_segment(cursor, events, recovery)?;
                }
            }
        }
        if at_parentheses(cursor) {
            parse_tuple(cursor, events, recovery)?;
        }
        Ok(())
    })
}

/// Parses an identifier and optional generic arguments. Once `<` is seen, a
/// malformed argument list is recovered rather than falling back to the identifier.
fn parse_type_segment(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
        return Err(cursor.error(Expected::Item("identifier")));
    }
    parse_node(
        GrammarKind::TypeSegment,
        cursor,
        events,
        |cursor, events| {
            cursor.bump();
            if cursor.at(&Token::LessThan) {
                parse_generic_arguments(cursor, events, recovery)?;
            }
            Ok(())
        },
    )
}

/// Parses a nonempty comma-separated list of types in angle brackets. The list
/// helper owns these delimiters on the valid path; recovery continues from its
/// first failure. Recursive type parsers leave list punctuation for this rule.
fn parse_generic_arguments(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !can_descend(cursor, recovery) {
        // Skip exactly this rejected list. The stop predicate is called only at
        // angle depth zero, before the first opener and after its matching closer.
        let mut first = true;
        skip_unexpected(cursor, events, |_| {
            let stop = !first;
            first = false;
            stop
        });
        return Ok(());
    }
    parse_node(
        GrammarKind::GenericArguments,
        cursor,
        events,
        |cursor, events| {
            recovery.depth += 1;
            let result = cursor.delimited_nonempty(
                &Token::LessThan,
                &Token::Comma,
                &Token::GreaterThan,
                "type",
                |cursor| parse_type(cursor, events, recovery),
            );
            if let Err(error) = result {
                recovery.report(error);
                recover_arguments(cursor, events, recovery, error.expected);
            }
            recovery.depth -= 1;
            Ok(())
        },
    )
}

/// Continues a list after the strict helper's first error. `reported` suppresses
/// repeats while synchronizing the same failed item/separator; a completed item
/// resets it. Every iteration consumes input, changes the expected slot, or ends.
fn recover_arguments(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    expected: Expected,
) {
    let mut need_item = matches!(expected, Expected::Item(_));
    let mut reported = true;
    loop {
        if cursor.at(&Token::GreaterThan) {
            if need_item && !reported {
                recovery.report(cursor.error(Expected::Item("type")));
            }
            cursor.bump();
            return;
        }
        if cursor.peek().is_none() {
            if !reported {
                let expected = if need_item {
                    Expected::Item("type")
                } else {
                    Expected::Token(&Token::GreaterThan)
                };
                recovery.report(cursor.error(expected));
            }
            cursor.position += cursor.remaining().len();
            return;
        }
        if need_item {
            if cursor.at(&Token::Comma) {
                if !reported {
                    recovery.report(cursor.error(Expected::Item("type")));
                }
                // A comma in an item slot is malformed source, not a separator
                // between two items. Consume it under an error node to advance.
                let start = cursor.position();
                cursor.bump();
                record_error(cursor, events, start);
                reported = true;
            } else if let Err(error) = parse_type(cursor, events, recovery) {
                if !reported {
                    recovery.report(error);
                }
                skip_to(cursor, events, argument_boundary, |_| false);
                reported = true;
            } else {
                need_item = false;
                reported = false;
            }
        } else if cursor.eat(&Token::Comma).is_some() {
            // A real closer may follow one separator after an item. At EOF the
            // same prefix needs a closer, not another item.
            need_item = cursor.peek().is_some() && !cursor.at(&Token::GreaterThan);
            reported = false;
        } else {
            if !reported {
                recovery.report(cursor.error(Expected::Token(&Token::Comma)));
            }
            skip_to(cursor, events, argument_boundary, |_| false);
            // A type can start the next item even when its comma is
            // missing. Other synchronization points are handled by the loop.
            need_item = starts_type(cursor);
            reported = true;
        }
    }
}

/// Local list synchronization points, including tuple, collection, and record starts.
fn argument_boundary(cursor: &Cursor<'_>) -> bool {
    starts_type(cursor) || matches!(cursor.peek_token(), Some(Token::Comma | Token::GreaterThan))
}

#[cfg(test)]
mod tests;
