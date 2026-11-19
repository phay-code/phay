//! Shared `def`/`let` headers followed by one expression initializer.
//!
//! Only the keyword and resulting CST kind differ. Type annotations use their
//! existing full-type rule; initializers use the supported expression grammar.
//! Binding, visibility, recursion, and polymorphism checks do not occur here.

use super::expressions;
use crate::parser::grammar::{Event, GrammarKind, Recovery, parse_node, skip_to};
use crate::parser::types::{parse_annotation, starts_annotation};
use crate::parser::{Cursor, Expected, ParseError};
use crate::token::Token;

/// Parses `keyword Identifier [ ":" TypeAnnotation ] "=" Expression`.
/// `keyword` must be `Def` or `Let`. Initial failure consumes nothing and emits
/// no events; a recognized keyword commits even if the entire header is missing.
/// Name recovery preserves `:` and `=` even inside skipped unbalanced angle text.
/// Missing `=` is diagnosed without discarding a possible initializer; the
/// initializer uses expression recognition, recovering at the next expression
/// start if needed. Extra significant input remains for the enclosing scope.
/// A direct semicolon ends recovery, leaving the terminator to the caller.
/// Missing fields never create synthetic tokens or empty placeholder nodes.
pub(in crate::parser) fn parse_declaration(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    keyword: &'static Token,
) -> Result<(), ParseError> {
    parse_declaration_inner(cursor, events, recovery, keyword, false)
}

/// Parses a declaration in a list. The caller bounds the cursor at the next
/// hard marker; `type` remains visible to annotations but cannot be a name or
/// part of a value initializer in this scope.
pub(in crate::parser) fn parse_list_declaration(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    keyword: &'static Token,
) -> Result<(), ParseError> {
    parse_declaration_inner(cursor, events, recovery, keyword, true)
}

fn parse_declaration_inner(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    keyword: &'static Token,
    in_list: bool,
) -> Result<(), ParseError> {
    let kind = match keyword {
        Token::Def => GrammarKind::Definition,
        Token::Let => GrammarKind::LetBinding,
        _ => unreachable!("value declarations must start with def or let"),
    };
    if !cursor.at(keyword) {
        return Err(cursor.error(Expected::Token(keyword)));
    }
    parse_node(kind, cursor, events, |cursor, events| {
        cursor.bump();
        if in_list {
            parse_header_and_initializer(cursor, events, recovery, true)
        } else {
            let end = cursor
                .remaining()
                .iter()
                .position(|id| cursor.cst.token(*id) == Some(&Token::Semicolon))
                .map(|offset| cursor.position() + offset);
            cursor.parse_to(end, |cursor| {
                parse_header_and_initializer(cursor, events, recovery, false)
            })
        }
    })
}

/// Parses the remainder after a committed keyword. The cursor's end already
/// excludes hard statement markers, including from annotation-local recovery.
fn parse_header_and_initializer(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    in_list: bool,
) -> Result<(), ParseError> {
    let next_type = |cursor: &Cursor<'_>| in_list && cursor.at(&Token::Type);
    if !matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
        recovery.report_once(cursor.error(Expected::Item("identifier")));
        skip_to(
            cursor,
            events,
            |cursor| {
                matches!(cursor.peek_token(), Some(Token::Identifier(_))) || header_marker(cursor)
            },
            |cursor| header_marker(cursor) || next_type(cursor),
        );
    }
    if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
        cursor.bump();
    }
    if cursor.eat(&Token::Colon).is_some() {
        if !starts_annotation(cursor) {
            recovery.report_once(cursor.error(Expected::Item("type annotation")));
            skip_to(
                cursor,
                events,
                |cursor| starts_annotation(cursor) || cursor.at(&Token::Equals),
                |cursor| cursor.at(&Token::Equals),
            );
        }
        if starts_annotation(cursor) {
            parse_annotation(cursor, events, recovery)?;
        }
    }
    if cursor.eat(&Token::Equals).is_none() {
        recovery.report_once(cursor.error(Expected::Token(&Token::Equals)));
    }
    if let Err(error) = expressions::parse_expression_until(cursor, events, recovery, next_type) {
        recovery.report_once(error);
        skip_to(cursor, events, expressions::starts_expression, next_type);
        if expressions::starts_expression(cursor) {
            expressions::parse_expression_until(cursor, events, recovery, next_type)?;
        }
    }
    Ok(())
}

/// Header punctuation that cannot belong to a declaration name.
fn header_marker(cursor: &Cursor<'_>) -> bool {
    matches!(cursor.peek_token(), Some(Token::Colon | Token::Equals))
}

#[cfg(test)]
mod tests;
