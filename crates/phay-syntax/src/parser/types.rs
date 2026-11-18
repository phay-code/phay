//! Recursive-descent recognition of unions, intersections, references, definitions,
//! tuples, collections, records, and literal types.
//!
//! Each grammar rule has its own parser. Type references keep path segments as
//! siblings, as do operands within a union or intersection. Intersections bind
//! tighter than unions. Generic arguments, tuple/collection/record interiors,
//! definition bodies, and function returns recurse under one shared depth limit.
//! Record and function atoms delegate to their own modules. Parsers consume a
//! prefix of one scope, leaving enclosing punctuation to callers.
//!
//! Output records nested grammar boundaries at raw cursor positions, not owned
//! syntax nodes. This leaves source IDs and the grouped CST untouched and avoids
//! recursively owned parser output. Recovery completes balanced events, retaining
//! skipped ranges as error nodes and leaving enclosing punctuation to its owner.

use super::grammar::{
    Event, GrammarKind, Recovery, at_group, at_parentheses, can_descend, parse_group,
    parse_group_items, parse_node, record_error, skip_to, skip_unexpected,
};
use super::{Cursor, Expected, ParseError, definitions, functions, records};
use crate::token::{Delimiter, NumericLiteral, Token};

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
pub(super) fn parse_tuple(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group(
        GrammarKind::Tuple,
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
mod tests {
    use std::ops::Range;

    use super::{Event, GrammarKind, Recovery};
    use crate::cst::CstKind;
    use crate::diagnostic::DiagnosticKind;
    use crate::parser::tests::assert_parse_with;
    use crate::parser::{Cursor, Expected, ParseError};
    use crate::source::Span;
    use crate::token::{Delimiter, NumericLiteral, Token};
    use crate::{Cst, group, lex};
    use crate::{parse_type as parse_public, parse_type_definition};
    use proptest::prelude::*;

    /// Public pipeline verification includes every original group ID and span,
    /// token occurrence, contiguous node range, and diagnostic stage ordering.
    fn checked(source: &str) -> Cst {
        assert_parse_with(source, parse_public)
    }

    fn child(cst: &Cst, parent: crate::source::CstId, kind: CstKind) -> crate::source::CstId {
        *cst.node(parent)
            .unwrap()
            .children()
            .iter()
            .find(|id| cst.node(**id).is_some_and(|node| node.kind() == kind))
            .unwrap()
    }

    fn operands(cst: &Cst, union: crate::source::CstId) -> Vec<crate::source::CstId> {
        cst.node(union)
            .unwrap()
            .children()
            .iter()
            .copied()
            .filter(|id| cst.node(*id).is_some())
            .collect()
    }

    /// Returns the source-ordered element nodes within a tuple's original group.
    fn elements(cst: &Cst, tuple: crate::source::CstId) -> Vec<crate::source::CstId> {
        operands(
            cst,
            child(
                cst,
                tuple,
                CstKind::Group(crate::token::Delimiter::Parenthesis),
            ),
        )
    }

    /// Returns element and recovery nodes within a collection's original group.
    fn collection_elements(
        cst: &Cst,
        collection: crate::source::CstId,
    ) -> Vec<crate::source::CstId> {
        operands(
            cst,
            child(cst, collection, CstKind::Group(Delimiter::Bracket)),
        )
    }

    #[test]
    fn collections_are_full_type_atoms_in_every_type_position() {
        for source in [
            "[]",
            "[ /*empty*/ ]",
            "[A]",
            "[A,]",
            "[A, B, A]",
            "[[A], [], (B, C), {value: D}, \"tag\", -1/0, type E, (F) -> G,]",
            "[A] | [B] & [C]",
            "Box<[A], [B, C],>",
            "module::Outer<[A]>::Inner<[B]>([C],)",
            "([A], [B, C],)",
            "([A], [B]) -> [C, D]",
            "(A) -> [B] | [C]",
            "{value: [A | B, {nested: [C]}], ..}",
            "type Alias<T>([T],) = [T, type Tag = A | B]",
            "[type Alias = [A, B] | [C], D]",
        ] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
        for source in [
            "type Empty = []",
            "type Alias<T>([T],) = [T, type Tag = A | B]",
            "(type Alias = [[A], [B, C]],)",
        ] {
            assert!(
                assert_parse_with(source, parse_type_definition)
                    .diagnostics()
                    .is_empty(),
                "{source:?}"
            );
        }
        for source in [
            "A[]",
            "A[B]",
            "[A](B)",
            "[A]<B>",
            "[A]::B",
            "[A] -> B",
            "[..]",
            "[A, ..]",
            "[<T> (T) -> T]",
            "[def x = value]",
            "[let x = value]",
        ] {
            assert!(!checked(source).diagnostics().is_empty(), "{source:?}");
        }
        for source in ["[]", "[type Alias]", "([type Alias],)"] {
            assert!(
                !assert_parse_with(source, parse_type_definition)
                    .diagnostics()
                    .is_empty(),
                "{source:?}"
            );
        }
    }

    #[test]
    fn collection_shapes_keep_empty_singleton_and_nested_collections() {
        let a = Shape::Ref(vec![]);
        for (source, expected) in [
            ("[]", Shape::Collection(vec![])),
            ("[A]", Shape::Collection(vec![a.clone()])),
            ("[A,]", Shape::Collection(vec![a.clone()])),
            (
                "[[A], [], [A, A]]",
                Shape::Collection(vec![
                    Shape::Collection(vec![a.clone()]),
                    Shape::Collection(vec![]),
                    Shape::Collection(vec![a.clone(), a.clone()]),
                ]),
            ),
        ] {
            let cst = checked(source);
            assert!(cst.diagnostics().is_empty());
            assert_eq!(
                lowered(&cst, child(&cst, cst.root(), CstKind::Type)),
                expected,
                "{source:?}"
            );
        }
    }

    #[test]
    fn collection_nodes_retain_group_identity_delimiters_trivia_order_and_duplicates() {
        let source = " /*lead*/ [ /*first*/ A, /*second*/ B, A, /*end*/ ] //tail\n";
        let grouped = group(lex(source));
        let group = *grouped
            .node(grouped.root())
            .unwrap()
            .children()
            .iter()
            .find(|id| {
                grouped
                    .node(**id)
                    .is_some_and(|node| node.kind() == CstKind::Group(Delimiter::Bracket))
            })
            .unwrap();
        let cst = checked(source);
        assert!(cst.diagnostics().is_empty());
        let ty = child(&cst, cst.root(), CstKind::Type);
        let collection = child(&cst, ty, CstKind::Collection);
        assert_eq!(cst.node(collection).unwrap().children(), &[group]);
        assert_eq!(cst.source().span(collection), cst.source().span(group));
        assert_eq!(
            cst.source().slice(collection),
            Some("[ /*first*/ A, /*second*/ B, A, /*end*/ ]")
        );
        let original = grouped.node(group).unwrap();
        let parsed = cst.node(group).unwrap();
        assert_eq!(parsed.opening_delimiter(), original.opening_delimiter());
        assert_eq!(parsed.closing_delimiter(), original.closing_delimiter());
        assert_eq!(
            cst.token(parsed.opening_delimiter().unwrap()),
            Some(&Token::OpenBracket)
        );
        assert_eq!(
            cst.token(parsed.closing_delimiter().unwrap()),
            Some(&Token::CloseBracket)
        );
        let elements: Vec<_> = collection_elements(&cst, collection)
            .into_iter()
            .map(|id| cst.source().slice(id).unwrap())
            .collect();
        assert_eq!(elements, [" /*first*/ A", " /*second*/ B", " A"]);
        assert_eq!(
            cst.source().slice(ty),
            Some(" /*lead*/ [ /*first*/ A, /*second*/ B, A, /*end*/ ]")
        );
        assert!(
            cst.tree(cst.root())
                .unwrap()
                .to_string()
                .contains("Collection\n")
        );
    }

    #[test]
    fn collection_elements_preserve_precedence_function_returns_and_definition_bodies() {
        let a = Shape::Ref(vec![]);
        let collection = || Shape::Collection(vec![a.clone()]);
        for (source, expected) in [
            (
                "[A | B & C, D]",
                Shape::Collection(vec![
                    Shape::Union(vec![
                        a.clone(),
                        Shape::Intersection(vec![a.clone(), a.clone()]),
                    ]),
                    a.clone(),
                ]),
            ),
            (
                "[A] | [B] & [C]",
                Shape::Union(vec![
                    collection(),
                    Shape::Intersection(vec![collection(), collection()]),
                ]),
            ),
            (
                "[type B = C | D, E]",
                Shape::Collection(vec![
                    Shape::Declaration(Some(Box::new(Shape::Union(vec![a.clone(), a.clone()])))),
                    a.clone(),
                ]),
            ),
            (
                "[type B = (C) | D, E]",
                Shape::Collection(vec![
                    Shape::Declaration(Some(Box::new(Shape::Union(vec![a.clone(), a.clone()])))),
                    a.clone(),
                ]),
            ),
            (
                "[A & type B = C | D, E]",
                Shape::Collection(vec![
                    Shape::Intersection(vec![
                        a.clone(),
                        Shape::Declaration(Some(Box::new(Shape::Union(vec![
                            a.clone(),
                            a.clone(),
                        ])))),
                    ]),
                    a.clone(),
                ]),
            ),
            (
                "[A | (type B = C) | D, E]",
                Shape::Collection(vec![
                    Shape::Union(vec![
                        a.clone(),
                        Shape::Declaration(Some(Box::new(a.clone()))),
                        a.clone(),
                    ]),
                    a.clone(),
                ]),
            ),
            (
                "[(A) -> (B) -> C | D, E]",
                Shape::Collection(vec![
                    Shape::Function(
                        vec![a.clone()],
                        Box::new(Shape::Function(
                            vec![a.clone()],
                            Box::new(Shape::Union(vec![a.clone(), a.clone()])),
                        )),
                    ),
                    a.clone(),
                ]),
            ),
            (
                "([A]) -> [B] | [C]",
                Shape::Function(
                    vec![collection()],
                    Box::new(Shape::Union(vec![collection(), collection()])),
                ),
            ),
        ] {
            let cst = checked(source);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            assert_eq!(
                lowered(&cst, child(&cst, cst.root(), CstKind::Type)),
                expected,
                "{source:?}"
            );
        }
    }

    #[test]
    fn collection_recovery_keeps_later_elements_and_nested_separators_local() {
        for (source, expected, focus, contents) in [
            ("[,]", Expected::Item("type"), ",", vec![]),
            ("[,A]", Expected::Item("type"), ",", vec!["A"]),
            ("[A,,]", Expected::Item("type"), ",", vec!["A"]),
            ("[A,,B]", Expected::Item("type"), ",", vec!["A", "B"]),
            (
                "[A B,C]",
                Expected::Token(&Token::Comma),
                "B",
                vec!["A", " B", "C"],
            ),
            (
                "[A [B,C], D]",
                Expected::Token(&Token::Comma),
                "[",
                vec!["A", " [B,C]", " D"],
            ),
            ("[A |, B]", Expected::Item("type"), ",", vec!["A |", " B"]),
            ("[A &, B]", Expected::Item("type"), ",", vec!["A &", " B"]),
            (
                "[type = A, B]",
                Expected::Item("identifier"),
                "=",
                vec!["type = A", " B"],
            ),
            (
                "[A, =<B,C>, D]",
                Expected::Item("type"),
                "=",
                vec!["A", " D"],
            ),
            ("[A, >, D]", Expected::Item("type"), ">", vec!["A", " D"]),
            (
                "[A, [B,,C], D]",
                Expected::Item("type"),
                ",",
                vec!["A", " [B,,C]", " D"],
            ),
            (
                "[A, (B,,C), D]",
                Expected::Item("type"),
                ",",
                vec!["A", " (B,,C)", " D"],
            ),
        ] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            let error = cst.diagnostics()[0];
            assert_eq!(error.kind, DiagnosticKind::ExpectedSyntax { expected });
            assert_eq!(&source[error.span.range()], focus);
            let ty = child(&cst, cst.root(), CstKind::Type);
            let collection = child(&cst, ty, CstKind::Collection);
            let actual: Vec<_> = collection_elements(&cst, collection)
                .into_iter()
                .filter(|id| cst.node(*id).unwrap().kind() == CstKind::Type)
                .map(|id| cst.source().slice(id).unwrap())
                .collect();
            assert_eq!(actual, contents, "{source:?}");
            let group = child(&cst, collection, CstKind::Group(Delimiter::Bracket));
            assert!(cst.node(group).unwrap().closing_delimiter().is_some());
        }
    }

    #[test]
    fn collection_delimiter_recovery_keeps_enclosing_closers_and_diagnostic_order() {
        for source in ["[", "[A", "[A,", "[[A], B"] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert!(matches!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::MissingClosingDelimiter {
                    delimiter: Delimiter::Bracket,
                    ..
                }
            ));
            let ty = child(&cst, cst.root(), CstKind::Type);
            let collection = child(&cst, ty, CstKind::Collection);
            let group = child(&cst, collection, CstKind::Group(Delimiter::Bracket));
            assert_eq!(cst.node(group).unwrap().closing_delimiter(), None);
            assert_eq!(
                cst.diagnostics()[0].span,
                Span {
                    start: source.len(),
                    end: source.len()
                }
            );
        }

        let cst = checked("([A)");
        assert_eq!(cst.diagnostics().len(), 1);
        let ty = child(&cst, cst.root(), CstKind::Type);
        let tuple = child(&cst, ty, CstKind::Tuple);
        let parens = child(&cst, tuple, CstKind::Group(Delimiter::Parenthesis));
        let collection = child(&cst, elements(&cst, tuple)[0], CstKind::Collection);
        let brackets = child(&cst, collection, CstKind::Group(Delimiter::Bracket));
        assert_eq!(cst.source().slice(brackets), Some("[A"));
        assert_eq!(cst.node(brackets).unwrap().closing_delimiter(), None);
        assert_eq!(cst.diagnostics()[0].span, Span { start: 3, end: 3 });
        assert_eq!(
            cst.token(cst.node(parens).unwrap().closing_delimiter().unwrap()),
            Some(&Token::CloseParen)
        );

        let cst = checked("[A]]");
        assert_eq!(cst.diagnostics().len(), 2);
        assert!(matches!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::UnexpectedClosingDelimiter {
                delimiter: Delimiter::Bracket
            }
        ));
        assert_eq!(
            cst.diagnostics()[1].kind,
            DiagnosticKind::ExpectedSyntax {
                expected: Expected::EndOfInput
            }
        );
        assert_eq!(cst.diagnostics()[0].span, cst.diagnostics()[1].span);

        let cst = checked("[A, @, B]");
        assert_eq!(cst.diagnostics().len(), 2);
        assert_eq!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::UnrecognizedCharacter { character: '@' }
        );
        assert_eq!(
            cst.diagnostics()[1].kind,
            DiagnosticKind::ExpectedSyntax {
                expected: Expected::Item("type")
            }
        );
        assert_eq!(cst.diagnostics()[0].span, cst.diagnostics()[1].span);
    }

    #[test]
    fn collections_share_type_depth_and_restore_the_budget_between_elements() {
        let limit = crate::MAX_TYPE_NESTING;
        for (prefix, suffix) in [
            ("", ""),
            ("Box<", ">"),
            ("(", ")"),
            ("[", "]"),
            ("{value: ", "}"),
            ("type Alias = ", ""),
            ("(A) -> ", ""),
        ] {
            let available = limit - usize::from(!prefix.is_empty());
            for depth in [available, available + 1] {
                let source = format!(
                    "{prefix}{}A{}{suffix}",
                    "[".repeat(depth),
                    "]".repeat(depth)
                );
                let cst = checked(&source);
                assert_eq!(
                    cst.diagnostics().len(),
                    usize::from(depth > available),
                    "{source:?}"
                );
                if depth > available {
                    assert_eq!(
                        cst.diagnostics()[0].kind,
                        DiagnosticKind::TypeNestingLimitExceeded { limit }
                    );
                    let start = prefix.len() + available;
                    assert_eq!(
                        cst.diagnostics()[0].span,
                        Span {
                            start,
                            end: start + 1
                        }
                    );
                }
            }
        }
        let nested = format!("{}A{}", "[".repeat(limit - 1), "]".repeat(limit - 1));
        assert!(
            checked(&format!("[{nested}, {nested}]"))
                .diagnostics()
                .is_empty()
        );

        let source = format!("[{}A{}, [B, C]]", "[".repeat(4096), "]".repeat(4096));
        let cst = checked(&source);
        assert_eq!(cst.diagnostics().len(), 1);
        assert_eq!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::TypeNestingLimitExceeded { limit }
        );
        let ty = child(&cst, cst.root(), CstKind::Type);
        let collection = child(&cst, ty, CstKind::Collection);
        let items = collection_elements(&cst, collection);
        assert_eq!(items.len(), 2);
        let later = child(&cst, items[1], CstKind::Collection);
        assert_eq!(collection_elements(&cst, later).len(), 2);

        let source = format!(
            "[{}]",
            std::iter::repeat_n("A", 4096).collect::<Vec<_>>().join(",")
        );
        let cst = checked(&source);
        assert!(cst.diagnostics().is_empty());
        let ty = child(&cst, cst.root(), CstKind::Type);
        let collection = child(&cst, ty, CstKind::Collection);
        assert_eq!(collection_elements(&cst, collection).len(), 4096);
    }

    #[test]
    fn collection_recognition_is_immutable_and_leaves_enclosing_punctuation() {
        let source = " /*lead*/ [A, type B = C | D, [E]], Next";
        let cst = group(lex(source));
        let before = cst.tree(cst.root()).unwrap().to_string();
        let spans = cst.source().span_count();
        let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
        let mut events = Vec::new();
        let mut recovery = Recovery::default();
        super::parse_type(&mut cursor, &mut events, &mut recovery).unwrap();
        assert!(recovery.diagnostics.is_empty());
        assert_eq!(recovery.depth, 0);
        assert!(cursor.at(&Token::Comma));
        assert_eq!(
            text(&cst, &cursor, 0..cursor.position()),
            " /*lead*/ [A, type B = C | D, [E]]"
        );
        assert_eq!(
            events
                .iter()
                .filter(|event| matches!(
                    event,
                    Event::Start {
                        kind: GrammarKind::Collection,
                        ..
                    }
                ))
                .count(),
            2
        );
        assert_eq!(cst.source().span_count(), spans);
        assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);
    }

    #[test]
    fn collection_utf8_truncations_preserve_valid_and_malformed_source() {
        for source in [
            " /*é🦀*/ [Box<A,>, (A) -> [B | C], type D = {x: \"é\"}, -1/0,] //tail",
            "[A,, Box<type Tag = [\"é\\q\", B]>, C]",
            "[A, (B, C], D)",
            "[type Tag<T = [A, [B, C]], D]",
        ] {
            for end in 0..=source.len() {
                if source.is_char_boundary(end) {
                    checked(&source[..end]);
                }
            }
        }
    }

    #[test]
    fn string_literal_types_are_valid_in_every_type_position() {
        for source in [
            r#""""#,
            r#""é🦀""#,
            r#""quote: \" slash: \\ newline: \n return: \r tab: \t nul: \0""#,
            r#""open" | "closed""#,
            r#""tag" & Named"#,
            r#"Box<"tag", ("open" | "closed"),>"#,
            r#"("first", "second",)"#,
            r#"module::Foo<"tag">("value",)"#,
            r#"type Tag<T>("header",) = "body""#,
            r#"{ kind: "circle", radius: Number, nested: { kind: "point" } }"#,
            r#"Box<type Tag = "a" | "b">"#,
            r#"A<"x,y>",B>"#,
        ] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
        for source in [
            r#"type Status = "open" | "closed""#,
            r#"(type Tag("header",) = "body",)"#,
        ] {
            assert!(
                assert_parse_with(source, parse_type_definition)
                    .diagnostics()
                    .is_empty()
            );
        }
        for source in [
            r#"{ "kind": "circle" }"#,
            r#"type "name" = A"#,
            r#"type Tag<"parameter"> = A"#,
            r#""tag"<A>"#,
            r#""tag"::Name"#,
            r#""tag"(A)"#,
        ] {
            assert!(!checked(source).diagnostics().is_empty(), "{source:?}");
        }
        for source in [r#""tag""#, r#"("tag",)"#] {
            assert!(
                !assert_parse_with(source, parse_type_definition)
                    .diagnostics()
                    .is_empty()
            );
        }
    }

    #[test]
    fn string_literal_nodes_preserve_the_original_token_spelling_and_trivia() {
        let spelling = r#""é🦀 \" \\ \n | & : .. <>(){}[]""#;
        let source = format!(" /*lead*/ {spelling} /*tail*/ ");
        let cst = checked(&source);
        assert!(cst.diagnostics().is_empty());
        let ty = child(&cst, cst.root(), CstKind::Type);
        let literal = child(&cst, ty, CstKind::StringLiteralType);
        let token = cst
            .node(literal)
            .unwrap()
            .children()
            .iter()
            .copied()
            .find(|id| matches!(cst.token(*id), Some(Token::StringLiteral(_))))
            .unwrap();
        assert_eq!(
            cst.source().slice(literal),
            Some(format!(" /*lead*/ {spelling}").as_str())
        );
        assert_eq!(cst.source().slice(token), Some(spelling));
        assert_eq!(
            cst.token(token),
            Some(&Token::StringLiteral(spelling.to_owned()))
        );
        assert_eq!(
            cst.node(cst.root())
                .unwrap()
                .children()
                .last()
                .and_then(|id| cst.source().slice(*id)),
            Some(" ")
        );
        assert_eq!(
            cst.tree(cst.root()).unwrap().to_string(),
            concat!(
                "Root\n",
                "  Type\n",
                "    StringLiteralType\n",
                "      Trivia \" \"\n",
                "      Trivia \"/*lead*/\"\n",
                "      Trivia \" \"\n",
                "      StringLiteral \"\\\"é🦀 \\\\\\\" \\\\\\\\ \\\\n | & : .. <>(){}[]\\\"\"\n",
                "  Trivia \" \"\n",
                "  Trivia \"/*tail*/\"\n",
                "  Trivia \" \"",
            )
        );
    }

    #[test]
    fn string_literal_operands_follow_existing_precedence_and_body_association() {
        let literal = |text: &str| Shape::StringLiteral(format!("\"{text}\""));
        for (source, expected) in [
            (
                r#""a" | "b" & A"#,
                Shape::Union(vec![
                    literal("a"),
                    Shape::Intersection(vec![literal("b"), Shape::Ref(vec![])]),
                ]),
            ),
            (
                r#"("a" | "b") & "c""#,
                Shape::Intersection(vec![
                    Shape::Union(vec![literal("a"), literal("b")]),
                    literal("c"),
                ]),
            ),
            (
                r#""a" & type Tag = "b" | "c""#,
                Shape::Intersection(vec![
                    literal("a"),
                    Shape::Declaration(Some(Box::new(Shape::Union(vec![
                        literal("b"),
                        literal("c"),
                    ])))),
                ]),
            ),
        ] {
            let cst = checked(source);
            assert!(cst.diagnostics().is_empty());
            assert_eq!(
                lowered(&cst, child(&cst, cst.root(), CstKind::Type)),
                expected
            );
        }
    }

    #[test]
    fn malformed_strings_remain_literal_types_with_only_their_lexical_errors() {
        for source in [
            r#""\q""#,
            "\"unterminated",
            "\"dangling\\",
            "{ kind: \"open\n, next: \"closed\" }",
        ] {
            let lexical = lex(source).diagnostics().to_vec();
            assert!(!lexical.is_empty());
            let cst = checked(source);
            assert_eq!(cst.diagnostics(), lexical);
            assert!(
                cst.tree(cst.root())
                    .unwrap()
                    .to_string()
                    .contains("StringLiteralType")
            );
        }
    }

    #[test]
    fn string_type_recovery_retains_later_operands_arguments_and_properties() {
        for (source, expected, count) in [
            (r#"Box<"a" "b">"#, Expected::Token(&Token::Comma), 2),
            (r#"("a" "b",)"#, Expected::Token(&Token::Comma), 2),
            (r#"Box<"a" |, "b">"#, Expected::Item("type"), 2),
            (r#"("a" & , "b")"#, Expected::Item("type"), 2),
            (r#"{ kind: , next: "ok" }"#, Expected::Item("type"), 1),
            (
                r#"{ kind "a", next: "b" }"#,
                Expected::Token(&Token::Colon),
                2,
            ),
            (r#"= "ok""#, Expected::Item("type"), 1),
            (r#""a" "b""#, Expected::EndOfInput, 1),
        ] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert_eq!(
                cst.diagnostics()[0].kind,
                crate::diagnostic::DiagnosticKind::ExpectedSyntax { expected },
                "{source:?}"
            );
            assert_eq!(
                cst.tree(cst.root())
                    .unwrap()
                    .to_string()
                    .matches("StringLiteralType")
                    .count(),
                count,
                "{source:?}"
            );
        }
    }

    #[test]
    fn literal_type_recognition_is_immutable_and_leaves_enclosing_syntax() {
        for spelling in [r#""tag""#, "-007", "-001.0200", "-001/002"] {
            let cst = group(lex(format!(" /*lead*/ {spelling} /*tail*/, Next")));
            let before = cst.tree(cst.root()).unwrap().to_string();
            let spans = cst.source().span_count();
            let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
            let mut events = Vec::new();
            parse_type(&mut cursor, &mut events).unwrap();
            assert_eq!(nodes(&events, cursor.position()).len(), 2);
            assert_eq!(
                text(&cst, &cursor, 0..cursor.position()),
                format!(" /*lead*/ {spelling}")
            );
            assert_eq!(
                text(&cst, &cursor, cursor.position()..cursor.children.len()),
                " /*tail*/, Next"
            );
            assert!(cursor.at(&Token::Comma));
            assert_eq!(cst.source().span_count(), spans);
            assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);
        }
    }

    #[test]
    fn numeric_literal_types_are_valid_in_every_type_position_without_value_checks() {
        for source in [
            "0",
            "42",
            "007",
            "-0",
            "-42",
            "001.0200",
            "-001.0200",
            "123/456",
            "-001/002",
            "1/0",
            "-0/000",
            "Box<42, -1.5, -1/2,>",
            "(42, -1.5, -1/2,)",
            "module::Foo<-1/2>(42,)",
            "type Tag<T>(-1.5,) = -1/2",
            "{ code: 200, nested: { scale: -1/2 }, .. }",
            r#"Box<type Tag = -1 | "none">"#,
        ] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
        for source in ["type Code = 42 | -1.5 | -1/0", "(type Tag(-1/2,) = 42,)"] {
            assert!(
                assert_parse_with(source, parse_type_definition)
                    .diagnostics()
                    .is_empty()
            );
        }
        for source in [
            "+1",
            ".5",
            "5.",
            "1e3",
            "0x10",
            "1_000",
            "1u8",
            "1.2.3",
            "1/-2",
            "--42",
            "{ 42: A }",
            "type 42 = A",
            "type Tag<-1.5> = A",
            "42<A>",
            "-1.5::Name",
            "-1/2(A)",
        ] {
            assert!(!checked(source).diagnostics().is_empty(), "{source:?}");
        }
        for source in ["42", "(-1/2,)"] {
            assert!(
                !assert_parse_with(source, parse_type_definition)
                    .diagnostics()
                    .is_empty()
            );
        }
    }

    #[test]
    fn numeric_literal_nodes_preserve_the_original_variants_spelling_and_trivia() {
        for (spelling, number, expected) in [
            ("-007", "007", NumericLiteral::Integer("007".into())),
            (
                "-001.0200",
                "001.0200",
                NumericLiteral::Decimal("001.0200".into()),
            ),
            ("-001/000", "001", NumericLiteral::Integer("001".into())),
        ] {
            let cst = checked(&format!(" /*é*/ {spelling} /*tail*/"));
            assert!(cst.diagnostics().is_empty());
            let ty = child(&cst, cst.root(), CstKind::Type);
            let literal = child(&cst, ty, CstKind::NumericLiteralType);
            let token = cst
                .node(literal)
                .unwrap()
                .children()
                .iter()
                .copied()
                .find(|id| matches!(cst.token(*id), Some(Token::NumericLiteral(_))))
                .unwrap();
            assert_eq!(
                cst.source().slice(literal),
                Some(format!(" /*é*/ {spelling}").as_str())
            );
            assert_eq!(cst.source().slice(token), Some(number));
            assert_eq!(
                cst.token(token),
                Some(&Token::NumericLiteral(expected.clone()))
            );
            assert_eq!(lowered(&cst, ty), numeric_shape(spelling));
        }
        let cst = checked(" /*é*/ -001/000 /*tail*/");
        assert_eq!(
            cst.tree(cst.root()).unwrap().to_string(),
            concat!(
                "Root\n",
                "  Type\n",
                "    NumericLiteralType\n",
                "      Trivia \" \"\n",
                "      Trivia \"/*é*/\"\n",
                "      Trivia \" \"\n",
                "      Minus \"-\"\n",
                "      Integer \"001\"\n",
                "      Slash \"/\"\n",
                "      Integer \"000\"\n",
                "  Trivia \" \"\n",
                "  Trivia \"/*tail*/\"",
            )
        );
        for spelling in [
            format!("-{}", "9".repeat(4096)),
            format!("-0.{}1", "0".repeat(4096)),
            format!("-{}/{}", "9".repeat(4096), "0".repeat(4096)),
        ] {
            let cst = checked(&spelling);
            assert!(cst.diagnostics().is_empty());
            let ty = child(&cst, cst.root(), CstKind::Type);
            assert_eq!(
                cst.source()
                    .slice(child(&cst, ty, CstKind::NumericLiteralType)),
                Some(spelling.as_str())
            );
        }
    }

    #[test]
    fn numeric_literal_operands_follow_precedence_and_definition_body_association() {
        let numeric = numeric_shape;
        for (source, expected) in [
            (
                "0 | -1.5 & A",
                Shape::Union(vec![
                    numeric("0"),
                    Shape::Intersection(vec![numeric("-1.5"), Shape::Ref(vec![])]),
                ]),
            ),
            (
                r#"(0 | -1/2) & "s""#,
                Shape::Intersection(vec![
                    Shape::Union(vec![numeric("0"), numeric("-1/2")]),
                    Shape::StringLiteral(r#""s""#.into()),
                ]),
            ),
            (
                "-1 & type Tag = -1.5 | -1/0",
                Shape::Intersection(vec![
                    numeric("-1"),
                    Shape::Declaration(Some(Box::new(Shape::Union(vec![
                        numeric("-1.5"),
                        numeric("-1/0"),
                    ])))),
                ]),
            ),
        ] {
            let cst = checked(source);
            assert!(cst.diagnostics().is_empty());
            assert_eq!(
                lowered(&cst, child(&cst, cst.root(), CstKind::Type)),
                expected
            );
        }
    }

    #[test]
    fn numeric_type_recovery_retains_later_operands_arguments_and_properties() {
        for (source, expected, count) in [
            ("Box<42 -1.5>", Expected::Token(&Token::Comma), 2),
            ("(-1.5 -1/2,)", Expected::Token(&Token::Comma), 2),
            ("Box<-1/2 |, 42>", Expected::Item("type"), 2),
            ("(42 & , -1.5)", Expected::Item("type"), 2),
            ("{ code: , next: -1/2 }", Expected::Item("type"), 1),
            ("{ code 42, next: -1.5 }", Expected::Token(&Token::Colon), 2),
            ("= -1/2", Expected::Item("type"), 1),
            ("42 -1.5", Expected::EndOfInput, 1),
        ] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert_eq!(
                cst.diagnostics()[0].kind,
                crate::diagnostic::DiagnosticKind::ExpectedSyntax { expected },
                "{source:?}"
            );
            assert_eq!(
                cst.tree(cst.root())
                    .unwrap()
                    .to_string()
                    .matches("NumericLiteralType")
                    .count(),
                count,
                "{source:?}"
            );
        }
    }

    #[test]
    fn literal_types_add_no_recursive_nesting_cost_and_truncate_losslessly() {
        for (prefix, suffix) in [("Box<", ">"), ("(", ")"), ("{x:", "}"), ("type T = ", "")] {
            for spelling in [r#""tag""#, "-42", "-001.0200", "-1/0"] {
                for depth in [crate::MAX_TYPE_NESTING, crate::MAX_TYPE_NESTING + 1] {
                    let cst = checked(&format!(
                        "{}{spelling}{}",
                        prefix.repeat(depth),
                        suffix.repeat(depth)
                    ));
                    assert_eq!(
                        cst.diagnostics().len(),
                        usize::from(depth > crate::MAX_TYPE_NESTING)
                    );
                }
            }
        }
        for source in [
            r#" /*é🦀*/ type Status = "open" | "closed" & Named"#,
            r#"Box<"é🦀 \" \\ \n", {kind: "circle"}, ("a", "b",)>"#,
            "{ kind: \"broken\n, next: \"ok\" }",
            r#" /*é🦀*/ type Code = -42 | -001.0200 & Number | -1/0"#,
            r#"Box<-001/002, {code: 200}, (-42, "tag",)>"#,
            "Box<1.2.3, {code: --1}, 1 / 2>",
            "Box<- /*é*/ 001 / /*🦀*/ 002, {code: - /*é*/, next: 7 / /*🦀*/ }>",
        ] {
            for end in 0..=source.len() {
                if source.is_char_boundary(end) {
                    checked(&source[..end]);
                }
            }
        }
    }

    #[test]
    fn trailing_commas_are_valid_in_every_list_form_without_changing_singleton_meaning() {
        for source in [
            "(A,)",
            "(A, B,)",
            "Foo<A, B,>",
            "Foo(A, B,)",
            "Foo<A,>::Bar<B,>(C, type D,)",
            "type Foo<A, B,>(C, type D,)",
            "(type Foo<A,>(A,) = Bar<B,>(C,),)",
            "((type Foo,),)",
        ] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
        for source in [
            "type Foo<A, B,>(C, type D,)",
            "(type Foo<A,>(A,) = Bar<B,>(C,),)",
            "((type Foo,),)",
        ] {
            assert!(
                assert_parse_with(source, parse_type_definition)
                    .diagnostics()
                    .is_empty(),
                "{source:?}"
            );
        }
        for source in ["A", "(A)", "(A,)"] {
            let cst = checked(source);
            assert_eq!(
                lowered(&cst, child(&cst, cst.root(), CstKind::Type)),
                Shape::Ref(vec![])
            );
        }
    }

    #[test]
    fn trailing_commas_do_not_allow_empty_elements_repeated_commas_or_missing_operands() {
        for source in [
            "Foo<>",
            "Foo<,>",
            "Foo<A,,>",
            "(,)",
            "(A,,)",
            "Foo(,)",
            "type Foo<,>",
            "type Foo<A,,>",
            "type Foo(,)",
            "A,",
            "Foo<A |,>",
            "Foo<A &,>",
            "(A |,)",
            "(A &,)",
        ] {
            assert!(!checked(source).diagnostics().is_empty(), "{source:?}");
        }
        for source in ["(,)", "(type Foo,,)", "(type Foo, type Bar,)", "type Foo,"] {
            assert!(
                !assert_parse_with(source, parse_type_definition)
                    .diagnostics()
                    .is_empty(),
                "{source:?}"
            );
        }
    }

    #[test]
    fn trailing_comma_tokens_stay_under_their_own_list_without_extra_elements() {
        let cst = assert_parse_with(
            " /*é*/ type Foo<T,> ( Bar<A,>(B,), ) = Baz<C,>",
            parse_type_definition,
        );
        assert!(cst.diagnostics().is_empty());
        let definition = child(&cst, cst.root(), CstKind::TypeDefinition);
        let parameters = child(&cst, definition, CstKind::TypeParameters);
        assert_eq!(
            cst.node(parameters)
                .unwrap()
                .children()
                .iter()
                .filter(|id| cst.token(**id) == Some(&Token::Comma))
                .count(),
            1
        );
        let tuple = child(&cst, definition, CstKind::Tuple);
        let items = elements(&cst, tuple);
        assert_eq!(items.len(), 1);
        assert_eq!(cst.source().slice(items[0]), Some(" Bar<A,>(B,)"));
        let group = cst.node(cst.node(tuple).unwrap().children()[0]).unwrap();
        assert_eq!(
            group
                .children()
                .iter()
                .filter(|id| cst.token(**id) == Some(&Token::Comma))
                .count(),
            1
        );
        let dump = cst.tree(cst.root()).unwrap().to_string();
        assert_eq!(dump.matches("Comma \",\"").count(), 5);
        assert!(!dump.contains("Error"));
    }

    #[test]
    fn trailing_commas_after_recovery_preserve_focused_errors_and_later_items() {
        for (source, expected) in [
            ("Foo<A B,>", Expected::Token(&Token::Comma)),
            ("Foo<A,,B,>", Expected::Item("type")),
            ("(A B,)", Expected::Token(&Token::Comma)),
            ("type Foo<T U,> = X", Expected::Token(&Token::Comma)),
            ("type Foo<T,,U,> = X", Expected::Item("identifier")),
            ("type Foo<T,() = X", Expected::Token(&Token::GreaterThan)),
            ("Foo<A,", Expected::Token(&Token::GreaterThan)),
            ("type Foo<T,", Expected::Token(&Token::GreaterThan)),
        ] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert_eq!(
                cst.diagnostics()[0].kind,
                crate::diagnostic::DiagnosticKind::ExpectedSyntax { expected }
            );
        }
        for source in ["Foo<A B,", "type Foo<T U,"] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 2, "{source:?}");
            assert_eq!(
                cst.diagnostics()[1].kind,
                crate::diagnostic::DiagnosticKind::ExpectedSyntax {
                    expected: Expected::Token(&Token::GreaterThan)
                }
            );
        }
        for source in ["(A,", "(type A,"] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1);
            assert!(matches!(
                cst.diagnostics()[0].kind,
                crate::diagnostic::DiagnosticKind::MissingClosingDelimiter { .. }
            ));
        }
    }

    #[test]
    fn trailing_commas_do_not_change_depth_accounting_or_skip_safety() {
        for (prefix, suffix) in [("Foo<", ",>"), ("Foo(", ",)")] {
            for depth in [crate::MAX_TYPE_NESTING, crate::MAX_TYPE_NESTING + 1, 4096] {
                let source = format!("{}A{}", prefix.repeat(depth), suffix.repeat(depth));
                let cst = checked(&source);
                assert_eq!(
                    cst.diagnostics().len(),
                    usize::from(depth > crate::MAX_TYPE_NESTING)
                );
            }
        }
        let source = format!(
            "{}type A{}",
            "(".repeat(crate::MAX_TYPE_NESTING),
            ",)".repeat(crate::MAX_TYPE_NESTING)
        );
        assert!(
            assert_parse_with(&source, parse_type_definition)
                .diagnostics()
                .is_empty()
        );
    }

    #[test]
    fn empty_tuples_keep_real_delimiters_and_trivia_without_synthetic_elements() {
        for source in ["()", "( /*é🦀*/ )", "(())", "Box<()>", "() & A | ((), B)"] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
        let cst = checked("( /*é🦀*/ )");
        let ty = child(&cst, cst.root(), CstKind::Type);
        let tuple = child(&cst, ty, CstKind::Tuple);
        assert!(elements(&cst, tuple).is_empty());
        let group = cst.node(cst.node(tuple).unwrap().children()[0]).unwrap();
        assert!(group.opening_delimiter().is_some());
        assert!(group.closing_delimiter().is_some());
        assert!(group.children().iter().all(|id| cst.token(*id).is_some()));
        let incomplete = checked("( /*é*/");
        assert_eq!(incomplete.diagnostics().len(), 1);
        assert!(matches!(
            incomplete.diagnostics()[0].kind,
            crate::diagnostic::DiagnosticKind::MissingClosingDelimiter { .. }
        ));
        for source in ["(,)", "(A,,)", "Foo(,)", "Foo(A,,)"] {
            assert!(!checked(source).diagnostics().is_empty(), "{source:?}");
        }
    }

    #[test]
    fn reference_tuple_suffixes_attach_after_the_entire_qualified_path() {
        let source = " /*lead*/ module::Outer<A>::Inner<B> /*suffix*/ (Quxx, type Foo, ()) //tail";
        let cst = checked(source);
        assert!(cst.diagnostics().is_empty());
        let ty = child(&cst, cst.root(), CstKind::Type);
        let reference = child(&cst, ty, CstKind::TypeRef);
        let tuple = child(&cst, reference, CstKind::Tuple);
        assert_eq!(cst.source().slice(tuple), Some("(Quxx, type Foo, ())"));
        assert_eq!(elements(&cst, tuple).len(), 3);
        let segments: Vec<_> = operands(&cst, reference)
            .into_iter()
            .filter(|id| cst.node(*id).unwrap().kind() == CstKind::TypeSegment)
            .collect();
        assert_eq!(segments.len(), 3);
        assert!(
            segments
                .iter()
                .all(|id| !cst.node(*id).unwrap().children().iter().any(|id| cst
                    .node(*id)
                    .is_some_and(|node| node.kind() == CstKind::Tuple)))
        );
        for source in [
            "Corge(Quxx, Foo)",
            "Foo()",
            "Foo (Bar)",
            "Box<Foo(Bar), ()>",
            "(A (B, C), D)",
            "Foo(A) & Bar(B) | Baz()",
        ] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
        let cst = checked("Foo() | Foo");
        let ty = child(&cst, cst.root(), CstKind::Type);
        let union = child(&cst, ty, CstKind::Union);
        let references = operands(&cst, union);
        assert_eq!(operands(&cst, references[0]).len(), 2); // Segment and empty suffix.
        assert_eq!(operands(&cst, references[1]).len(), 1); // Absent suffix.
    }

    #[test]
    fn tuple_suffixes_are_optional_once_only_and_not_per_segment_or_general_postfix() {
        for source in [
            "Foo(A)(B)",
            "Foo(A)::Bar",
            "Foo(A)<B>",
            "(Foo)(Bar)",
            "()(A)",
        ] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert_eq!(
                cst.diagnostics()[0].kind,
                crate::diagnostic::DiagnosticKind::ExpectedSyntax {
                    expected: Expected::EndOfInput
                }
            );
        }
    }

    #[test]
    fn reference_suffix_recovery_keeps_later_elements_and_path_errors_local() {
        for (source, expected, count) in [
            ("Foo(A,,B)", Expected::Item("type"), 2),
            ("Foo(A,,)", Expected::Item("type"), 1),
            ("Foo(A |, B)", Expected::Item("type"), 2),
            ("Foo(A, [B,,C], D)", Expected::Item("type"), 3),
            ("Foo(= <X,Y>, B)", Expected::Item("type"), 1),
            ("Foo::(A, B)", Expected::Item("identifier"), 2),
        ] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert_eq!(
                cst.diagnostics()[0].kind,
                crate::diagnostic::DiagnosticKind::ExpectedSyntax { expected }
            );
            let ty = child(&cst, cst.root(), CstKind::Type);
            let reference = child(&cst, ty, CstKind::TypeRef);
            let tuple = child(&cst, reference, CstKind::Tuple);
            assert_eq!(
                elements(&cst, tuple)
                    .into_iter()
                    .filter(|id| cst.node(*id).unwrap().kind() == CstKind::Type)
                    .count(),
                count
            );
        }
        for source in ["Foo(A, /*é*/", "Outer<Foo((A,B],D), Next>"] {
            assert!(!checked(source).diagnostics().is_empty());
        }
    }

    #[test]
    fn suffix_tuple_nesting_shares_the_existing_budget_and_recognition_stays_immutable() {
        for prefix in ["A(", "type A("] {
            for depth in [crate::MAX_TYPE_NESTING, crate::MAX_TYPE_NESTING + 1, 4096] {
                let cst = checked(&format!("{}A{}", prefix.repeat(depth), ")".repeat(depth)));
                assert_eq!(
                    cst.diagnostics().len(),
                    usize::from(depth > crate::MAX_TYPE_NESTING)
                );
            }
        }
        let source = format!(
            "(A({}B{}), C(), type D() = E())",
            "A(".repeat(4096),
            ")".repeat(4096)
        );
        assert_eq!(checked(&source).diagnostics().len(), 1);
        let cst = group(lex("A<B>::C /*suffix*/ ((), type D), Next"));
        let before = cst.tree(cst.root()).unwrap().to_string();
        let spans = cst.source().span_count();
        let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
        let mut events = Vec::new();
        let mut recovery = Recovery::default();
        super::parse_type(&mut cursor, &mut events, &mut recovery).unwrap();
        assert!(recovery.diagnostics.is_empty());
        assert_eq!(recovery.depth, 0);
        assert!(cursor.at(&Token::Comma));
        assert_eq!(cst.source().span_count(), spans);
        assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);
    }

    #[test]
    fn intersections_bind_tighter_than_unions_and_keep_operands_flat() {
        for (source, kind, members) in [
            ("A & B & C", CstKind::Intersection, vec!["A", " B", " C"]),
            ("A | B & C", CstKind::Union, vec!["A", " B & C"]),
            ("A & B | C", CstKind::Union, vec!["A & B", " C"]),
            ("A & B | C & D", CstKind::Union, vec!["A & B", " C & D"]),
            (
                "A | B & C | D & E & F",
                CstKind::Union,
                vec!["A", " B & C", " D & E & F"],
            ),
            ("(A | B) & C", CstKind::Intersection, vec!["(A | B)", " C"]),
            ("A & (B | C)", CstKind::Intersection, vec!["A", "(B | C)"]),
        ] {
            let cst = checked(source);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            let ty = child(&cst, cst.root(), CstKind::Type);
            let infix = child(&cst, ty, kind);
            assert_eq!(
                operands(&cst, infix)
                    .iter()
                    .map(|id| cst.source().slice(*id).unwrap())
                    .collect::<Vec<_>>(),
                members,
                "{source:?}"
            );
        }
        let cst = checked("A | B & C & D");
        let ty = child(&cst, cst.root(), CstKind::Type);
        let union = child(&cst, ty, CstKind::Union);
        let intersection = child(&cst, union, CstKind::Intersection);
        assert_eq!(operands(&cst, intersection).len(), 3);
        let dump = cst.tree(cst.root()).unwrap().to_string();
        assert_eq!(dump.matches("Intersection").count(), 1);
        assert_eq!(dump.matches("Union").count(), 1);
        assert!(dump.contains("Ampersand \"&\""));
        for source in ["A", "A | B", "(A)"] {
            let cst = checked(source);
            assert!(
                !cst.tree(cst.root())
                    .unwrap()
                    .to_string()
                    .contains("Intersection")
            );
        }
    }

    #[test]
    fn intersections_accept_declarations_and_preserve_greedy_definition_bodies() {
        for (source, body) in [
            ("A & type B = C | D & E", " C | D & E"),
            ("A & type B = C & D | E", " C & D | E"),
            ("A & (type B = C) & D", " C"),
        ] {
            let cst = checked(source);
            assert!(cst.diagnostics().is_empty());
            let ty = child(&cst, cst.root(), CstKind::Type);
            let intersection = child(&cst, ty, CstKind::Intersection);
            let mut definition = operands(&cst, intersection)[1];
            if cst.node(definition).unwrap().kind() == CstKind::Tuple {
                definition = child(&cst, elements(&cst, definition)[0], CstKind::TypeDefinition);
            }
            let rhs = child(&cst, definition, CstKind::Type);
            assert_eq!(cst.source().slice(rhs), Some(body));
        }
        for source in [
            "type A & type B | type C",
            "Box<type A & B, C | D & E>",
            "(A & B | C, type D = E | F & G)",
            "(A, B) & (C, D)",
        ] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
        let cst = assert_parse_with("type T<A> = A & B | C", parse_type_definition);
        assert!(cst.diagnostics().is_empty());
        let definition = child(&cst, cst.root(), CstKind::TypeDefinition);
        let rhs = child(&cst, definition, CstKind::Type);
        let union = child(&cst, rhs, CstKind::Union);
        child(&cst, union, CstKind::Intersection);
        assert!(
            !assert_parse_with("type A & type B", parse_type_definition)
                .diagnostics()
                .is_empty()
        );
    }

    #[test]
    fn missing_intersection_operands_preserve_unions_and_enclosing_list_boundaries() {
        for (source, expected) in [
            ("A &", Expected::Item("type")),
            ("A && B", Expected::EndOfInput),
            ("Box<A &, B>", Expected::Item("type")),
            ("(A &, B)", Expected::Item("type")),
            ("(A &)", Expected::Item("type")),
            ("A & | B", Expected::Item("type")),
            ("A | B & | C", Expected::Item("type")),
            ("A | & B & C", Expected::Item("type")),
            ("A:: & B", Expected::Item("identifier")),
            ("A & type", Expected::Item("identifier")),
            (
                "A & type Bad<T & type Good",
                Expected::Token(&Token::GreaterThan),
            ),
        ] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert_eq!(
                cst.diagnostics()[0].kind,
                crate::diagnostic::DiagnosticKind::ExpectedSyntax { expected }
            );
        }
        let cst = checked("A & | B");
        let ty = child(&cst, cst.root(), CstKind::Type);
        let union = child(&cst, ty, CstKind::Union);
        let members = operands(&cst, union);
        assert_eq!(cst.node(members[0]).unwrap().kind(), CstKind::Intersection);
        assert_eq!(cst.source().slice(members[1]), Some(" B"));
        let cst = checked("(A &, B)");
        let ty = child(&cst, cst.root(), CstKind::Type);
        let tuple = child(&cst, ty, CstKind::Tuple);
        let items = elements(&cst, tuple);
        assert_eq!(items.len(), 2);
        assert_eq!(cst.source().slice(items[1]), Some(" B"));
        for source in [
            "& A",
            "A & [B,,]",
            "A & @ & B",
            "(A &",
            "A & type Bad<@ <X & type Good",
        ] {
            assert!(!checked(source).diagnostics().is_empty());
        }
    }

    #[test]
    fn long_intersections_and_mixed_chains_do_not_consume_the_nesting_budget() {
        for (separator, kind) in [(" & ", CstKind::Intersection), (" & B | ", CstKind::Union)] {
            let source = (0..4096)
                .map(|index| format!("type T{index}"))
                .collect::<Vec<_>>()
                .join(separator);
            let cst = checked(&source);
            assert!(cst.diagnostics().is_empty());
            let ty = child(&cst, cst.root(), CstKind::Type);
            assert_eq!(operands(&cst, child(&cst, ty, kind)).len(), 4096);
        }
        let source = format!(
            "{}A & B | C{}",
            "Box<".repeat(crate::MAX_TYPE_NESTING),
            ">".repeat(crate::MAX_TYPE_NESTING)
        );
        assert!(checked(&source).diagnostics().is_empty());
    }

    #[test]
    fn tuples_parse_references_declarations_and_unions_as_full_elements() {
        let source = " /*lead*/ (Foo, type Bar<A>, Baz | Qux) //tail";
        let cst = checked(source);
        assert!(cst.diagnostics().is_empty());
        let ty = child(&cst, cst.root(), CstKind::Type);
        let tuple = child(&cst, ty, CstKind::Tuple);
        assert_eq!(
            cst.source().slice(tuple),
            Some("(Foo, type Bar<A>, Baz | Qux)")
        );
        let items = elements(&cst, tuple);
        assert_eq!(
            items
                .iter()
                .map(|id| cst.source().slice(*id).unwrap())
                .collect::<Vec<_>>(),
            ["Foo", " type Bar<A>", " Baz | Qux"]
        );
        assert!(
            items
                .iter()
                .all(|id| cst.node(*id).unwrap().kind() == CstKind::Type)
        );
        child(&cst, items[0], CstKind::TypeRef);
        let definition = child(&cst, items[1], CstKind::TypeDefinition);
        child(&cst, definition, CstKind::TypeParameters);
        child(&cst, items[2], CstKind::Union);
        assert!(
            cst.tree(tuple)
                .unwrap()
                .to_string()
                .starts_with("Tuple\n  Group(Parenthesis)\n")
        );

        for source in ["(Foo)", "((Foo))", "(type Bar<A>)", "(A | B)"] {
            let cst = checked(source);
            assert!(cst.diagnostics().is_empty());
            let ty = child(&cst, cst.root(), CstKind::Type);
            let tuple = child(&cst, ty, CstKind::Tuple);
            assert_eq!(elements(&cst, tuple).len(), 1);
        }
        let cst = assert_parse_with("((type Bar<A> = (B, C)))", parse_type_definition);
        assert!(cst.diagnostics().is_empty());
        let tuple = child(&cst, cst.root(), CstKind::Tuple);
        assert_eq!(elements(&cst, tuple).len(), 1);
        // The standalone entry still accepts only one definition, not a tuple
        // of multiple definitions or a tuple whose element is a plain reference.
        for source in ["(type A, type B)", "(A)"] {
            assert!(
                !assert_parse_with(source, parse_type_definition)
                    .diagnostics()
                    .is_empty()
            );
        }
    }

    #[test]
    fn tuple_commas_end_definition_bodies_without_flattening_nested_associations() {
        for (source, expected) in [
            (
                "(type A = B | C, D)",
                Shape::Tuple(vec![
                    Shape::Declaration(Some(Box::new(Shape::Union(vec![
                        Shape::Ref(vec![]),
                        Shape::Ref(vec![]),
                    ])))),
                    Shape::Ref(vec![]),
                ]),
            ),
            (
                "(A | type B = C, (D, E))",
                Shape::Tuple(vec![
                    Shape::Union(vec![
                        Shape::Ref(vec![]),
                        Shape::Declaration(Some(Box::new(Shape::Ref(vec![])))),
                    ]),
                    Shape::Tuple(vec![Shape::Ref(vec![]), Shape::Ref(vec![])]),
                ]),
            ),
            (
                "(A, B) | (C, D)",
                Shape::Union(vec![
                    Shape::Tuple(vec![Shape::Ref(vec![]), Shape::Ref(vec![])]),
                    Shape::Tuple(vec![Shape::Ref(vec![]), Shape::Ref(vec![])]),
                ]),
            ),
            (
                "Box<(A, type B = (C, D)), E>",
                Shape::Ref(vec![
                    Shape::Tuple(vec![
                        Shape::Ref(vec![]),
                        Shape::Declaration(Some(Box::new(Shape::Tuple(vec![
                            Shape::Ref(vec![]),
                            Shape::Ref(vec![]),
                        ])))),
                    ]),
                    Shape::Ref(vec![]),
                ]),
            ),
        ] {
            let cst = checked(source);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            assert_eq!(
                lowered(&cst, child(&cst, cst.root(), CstKind::Type)),
                expected,
                "{source:?}"
            );
        }
    }

    #[test]
    fn tuple_recovery_retains_later_elements_and_keeps_nested_commas_local() {
        for (source, expected, names) in [
            ("(A,,)", Expected::Item("type"), vec!["A"]),
            ("(A, B,,)", Expected::Item("type"), vec!["A", " B"]),
            ("(,A)", Expected::Item("type"), vec!["A"]),
            ("(A,,B)", Expected::Item("type"), vec!["A", "B"]),
            (
                "(A B, C)",
                Expected::Token(&Token::Comma),
                vec!["A", " B", " C"],
            ),
            (
                "(A, [B,, C], D)",
                Expected::Item("type"),
                vec!["A", " [B,, C]", " D"],
            ),
            ("(A, = <B, C>, D)", Expected::Item("type"), vec!["A", " D"]),
            ("(A, >, D)", Expected::Item("type"), vec!["A", " D"]),
            ("(A |, B)", Expected::Item("type"), vec!["A |", " B"]),
            (
                "(type = A, B)",
                Expected::Item("identifier"),
                vec!["type = A", " B"],
            ),
        ] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert_eq!(
                cst.diagnostics()[0].kind,
                crate::diagnostic::DiagnosticKind::ExpectedSyntax { expected }
            );
            let ty = child(&cst, cst.root(), CstKind::Type);
            let tuple = child(&cst, ty, CstKind::Tuple);
            let items: Vec<_> = elements(&cst, tuple)
                .into_iter()
                .filter(|id| cst.node(*id).unwrap().kind() == CstKind::Type)
                .map(|id| cst.source().slice(id).unwrap())
                .collect();
            assert_eq!(items, names, "{source:?}");
        }
        for source in [
            "(A, (B, C], D)",
            "(A, /*🦀*/",
            "(A, @, B)",
            "Box<(A,, B), C>",
        ] {
            assert!(!checked(source).diagnostics().is_empty());
        }
    }

    #[test]
    fn tuple_width_is_iterative_and_depth_budget_is_restored_between_elements() {
        let source = format!(
            "({})",
            (0..4096)
                .map(|index| format!("type T{index} = A | B"))
                .collect::<Vec<_>>()
                .join(", ")
        );
        let cst = checked(&source);
        assert!(cst.diagnostics().is_empty());
        let ty = child(&cst, cst.root(), CstKind::Type);
        let tuple = child(&cst, ty, CstKind::Tuple);
        assert_eq!(elements(&cst, tuple).len(), 4096);

        for depth in [crate::MAX_TYPE_NESTING, crate::MAX_TYPE_NESTING + 1, 4096] {
            let source = format!("{}A{}", "(A, ".repeat(depth), ")".repeat(depth));
            let cst = checked(&source);
            assert_eq!(
                cst.diagnostics().len(),
                usize::from(depth > crate::MAX_TYPE_NESTING)
            );
        }
        let source = format!(
            "({}A{}, (B, type C = D | E))",
            "(".repeat(4096),
            ")".repeat(4096)
        );
        let cst = checked(&source);
        assert_eq!(cst.diagnostics().len(), 1);
        let ty = child(&cst, cst.root(), CstKind::Type);
        let tuple = child(&cst, ty, CstKind::Tuple);
        let items = elements(&cst, tuple);
        let later = child(&cst, items[1], CstKind::Tuple);
        assert_eq!(elements(&cst, later).len(), 2);
    }

    #[test]
    fn tuple_recognition_consumes_one_group_without_mutating_the_grouped_tree() {
        let source = " /*é*/ (Foo, type Bar<A>, Baz | Qux), Next";
        let cst = group(lex(source));
        let before = cst.tree(cst.root()).unwrap().to_string();
        let spans = cst.source().span_count();
        let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
        let mut events = Vec::new();
        let mut recovery = Recovery::default();
        super::parse_type(&mut cursor, &mut events, &mut recovery).unwrap();
        assert!(recovery.diagnostics.is_empty());
        assert_eq!(recovery.depth, 0);
        assert!(cursor.at(&Token::Comma));
        assert!(events.iter().any(|event| matches!(
            event,
            Event::Start {
                kind: GrammarKind::Tuple,
                ..
            }
        )));
        assert_eq!(cst.source().span_count(), spans);
        assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);
    }

    #[test]
    fn enum_variants_are_bodyless_definitions_under_a_flat_union() {
        let cst = assert_parse_with(
            "type boolean = type true | type false",
            parse_type_definition,
        );
        assert!(cst.diagnostics().is_empty());
        let definition = child(&cst, cst.root(), CstKind::TypeDefinition);
        let body = child(&cst, definition, CstKind::Type);
        let union = child(&cst, body, CstKind::Union);
        let members = operands(&cst, union);
        assert_eq!(members.len(), 2);
        for (member, name) in members.iter().zip(["true", "false"]) {
            let node = cst.node(*member).unwrap();
            assert_eq!(node.kind(), CstKind::TypeDefinition);
            assert!(!node.children().iter().any(|id| {
                cst.node(*id)
                    .is_some_and(|node| node.kind() == CstKind::Type)
            }));
            assert!(
                node.children()
                    .iter()
                    .any(|id| cst.token(*id) == Some(&Token::Identifier(name.into())))
            );
        }
        for source in [
            "type true",
            "type tag<T>",
            "Box<type bar>",
            "Box<A | type bad = B | C, (type other)>",
        ] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
        assert!(
            parse_type_definition(lex("type true"))
                .diagnostics()
                .is_empty()
        );
        // Identifier-only parameter declarations remain a different grammar.
        assert!(
            !parse_type_definition(lex("type F<type bad> = T"))
                .diagnostics()
                .is_empty()
        );
    }

    #[test]
    fn definition_bodies_take_whole_unions_until_parentheses_end_the_definition() {
        let cst = checked("A | type B = C | D");
        assert!(cst.diagnostics().is_empty());
        let ty = child(&cst, cst.root(), CstKind::Type);
        let outer = child(&cst, ty, CstKind::Union);
        let members = operands(&cst, outer);
        assert_eq!(members.len(), 2);
        let definition = members[1];
        assert_eq!(
            cst.node(definition).unwrap().kind(),
            CstKind::TypeDefinition
        );
        let body = child(&cst, definition, CstKind::Type);
        assert_eq!(operands(&cst, child(&cst, body, CstKind::Union)).len(), 2);

        let cst = checked("A | (type B = C) | D");
        assert!(cst.diagnostics().is_empty());
        let ty = child(&cst, cst.root(), CstKind::Type);
        let members = operands(&cst, child(&cst, ty, CstKind::Union));
        assert_eq!(members.len(), 3);
        let group = child(
            &cst,
            members[1],
            CstKind::Group(crate::token::Delimiter::Parenthesis),
        );
        let inner_type = child(&cst, group, CstKind::Type);
        let definition = child(&cst, inner_type, CstKind::TypeDefinition);
        let body = child(&cst, definition, CstKind::Type);
        assert_eq!(cst.source().slice(body), Some(" C"));
    }

    #[test]
    fn parentheses_preserve_associations_group_identity_and_local_delimiters() {
        for source in [
            "(A | B) | C",
            "A | (B | C)",
            "(((A)))",
            "Box<(A | B), (type tag<T>)>",
            "(type F<T> = A | B)",
        ] {
            let cst = checked(source);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            let grouped = group(lex(source));
            for index in grouped.tokens().len()..grouped.source().span_count() {
                let id = grouped.source().id(index).unwrap();
                let node = grouped.node(id).unwrap();
                if matches!(node.kind(), CstKind::Group(_)) {
                    let parsed = cst.node(id).unwrap();
                    assert_eq!(parsed.opening_delimiter(), node.opening_delimiter());
                    assert_eq!(parsed.closing_delimiter(), node.closing_delimiter());
                }
            }
        }
        for source in ["(type tag)", "((type F<T> = A | B))"] {
            let cst = assert_parse_with(source, parse_type_definition);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
        }
        assert!(
            !parse_type_definition(lex("(A | B)"))
                .diagnostics()
                .is_empty()
        );
    }

    #[test]
    fn missing_union_operands_recover_without_consuming_enclosing_punctuation() {
        for source in [
            "A |",
            "A || B",
            "Box<A |, B>",
            "(A |)",
            "A | type",
            "A | type Bad<T | type Good",
        ] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
        }
        let cst = checked("Box<A |, B>");
        let ty = child(&cst, cst.root(), CstKind::Type);
        let reference = child(&cst, ty, CstKind::TypeRef);
        let segment = child(&cst, reference, CstKind::TypeSegment);
        let arguments = child(&cst, segment, CstKind::GenericArguments);
        let types: Vec<_> = operands(&cst, arguments)
            .into_iter()
            .filter(|id| cst.node(*id).unwrap().kind() == CstKind::Type)
            .collect();
        assert_eq!(types.len(), 2);
        assert_eq!(cst.source().slice(types[1]), Some(" B"));
        let cst = checked("A | @ | B");
        assert_eq!(cst.diagnostics().len(), 2); // Lexical error, then grammar expectation.
        let incomplete = checked("(A |");
        assert_eq!(incomplete.diagnostics().len(), 2); // Fixed closer and operand, both missing.
        assert!(
            incomplete
                .tree(incomplete.root())
                .unwrap()
                .to_string()
                .contains("missing closer")
        );
        for source in ["A | [B,,]", "A | {B}"] {
            assert!(!checked(source).diagnostics().is_empty());
        }
    }

    #[test]
    fn long_unions_and_deep_mixed_forms_have_bounded_recursive_recognition() {
        for declaration in [false, true] {
            let source = (0..4096)
                .map(|index| {
                    if declaration {
                        format!("type T{index}")
                    } else {
                        format!("T{index}")
                    }
                })
                .collect::<Vec<_>>()
                .join(" | ");
            let cst = checked(&source);
            assert!(cst.diagnostics().is_empty());
            let ty = child(&cst, cst.root(), CstKind::Type);
            assert_eq!(operands(&cst, child(&cst, ty, CstKind::Union)).len(), 4096);
        }
        for source in [
            format!("{}A{}", "(".repeat(4096), ")".repeat(4096)),
            format!("{}A{}", "[".repeat(4096), "]".repeat(4096)),
            format!("{}A", "type T = ".repeat(4096)),
            format!("{}A{}", "Box<(type T = ".repeat(40), ")>".repeat(40)),
        ] {
            let cst = checked(&source);
            assert_eq!(cst.diagnostics().len(), 1);
            assert!(matches!(
                cst.diagnostics()[0].kind,
                crate::diagnostic::DiagnosticKind::TypeNestingLimitExceeded { .. }
            ));
        }
        for depth in [crate::MAX_TYPE_NESTING, crate::MAX_TYPE_NESTING + 1] {
            for source in [
                format!("{}A{}", "(".repeat(depth), ")".repeat(depth)),
                format!("{}A{}", "[".repeat(depth), "]".repeat(depth)),
                format!("{}A", "type T = ".repeat(depth)),
            ] {
                let cst = checked(&source);
                assert_eq!(
                    cst.diagnostics().is_empty(),
                    depth == crate::MAX_TYPE_NESTING
                );
            }
        }
        let cst = checked(&format!(
            "Box<{}A{}, (type Done = B | C)>",
            "(".repeat(4096),
            ")".repeat(4096)
        ));
        assert_eq!(cst.diagnostics().len(), 1); // The rejected first argument restores the budget.
        let missing = checked(&format!(
            "{}type Tag ={}",
            "Box<".repeat(crate::MAX_TYPE_NESTING),
            ">".repeat(crate::MAX_TYPE_NESTING)
        ));
        assert_eq!(missing.diagnostics().len(), 1);
        assert_eq!(
            missing.diagnostics()[0].kind,
            crate::diagnostic::DiagnosticKind::ExpectedSyntax {
                expected: Expected::Item("type")
            }
        );
    }

    #[test]
    fn truncations_preserve_nested_union_and_definition_sources() {
        for source in [
            " /*é🦀*/ type boolean = (type true) | (type false)",
            "Box<(A | type B = (C | D)), type E> //tail",
            "(A | type B<T | (type C = D)",
            " /*é🦀*/ (Foo, type Bar<A>, Baz | Qux) //tail",
            "Box<(type A = B | C, (D, E)), type F>",
            " /*é🦀*/ A & (type B<T> = C | D & E) | F //tail",
            "Box<(A & type B = C | D, E & F), G & H>",
            " /*é🦀*/ type Foo<A, B>(Bar, type Baz) = Corge(Quxx, Foo)",
            "module::Foo<A>((), type Baz(Qux) = Corge()) & Bar() | () //tail",
            " /*é🦀*/ type Foo<A, B,>(Bar<C,>(D,), type Baz,) = Corge(Quxx, Foo,)",
            "((type Foo<A,>(type Bar(B,),) = Baz<C,>,),) //tail",
        ] {
            for end in 0..=source.len() {
                if source.is_char_boundary(end) {
                    checked(&source[..end]);
                }
            }
        }
    }

    /// Independent bounded recognizer with no recovery or CST dependencies.
    fn reference_type(tokens: &[&str]) -> bool {
        fn eat(tokens: &[&str], position: &mut usize, token: &str) -> bool {
            if tokens.get(*position) == Some(&token) {
                *position += 1;
                true
            } else {
                false
            }
        }
        fn atom(tokens: &[&str], position: &mut usize) -> bool {
            if eat(tokens, position, "\"s\"") {
                true
            } else if matches!(tokens.get(*position), Some(&("-" | "0" | "2" | "1.5"))) {
                eat(tokens, position, "-");
                eat(tokens, position, "1.5")
                    || (integer(tokens, position)
                        && (!eat(tokens, position, "/") || integer(tokens, position)))
            } else if eat(tokens, position, "A") {
                tokens.get(*position) != Some(&"(") || tuple(tokens, position)
            } else if eat(tokens, position, "type") {
                eat(tokens, position, "A")
                    && (tokens.get(*position) != Some(&"(") || tuple(tokens, position))
                    && (!eat(tokens, position, "=") || ty(tokens, position))
            } else if tokens.get(*position) == Some(&"{") {
                record(tokens, position)
            } else if tokens.get(*position) == Some(&"[") {
                type_list(tokens, position, "[", "]")
            } else {
                tuple(tokens, position) && (!eat(tokens, position, "->") || ty(tokens, position))
            }
        }
        fn integer(tokens: &[&str], position: &mut usize) -> bool {
            eat(tokens, position, "0") || eat(tokens, position, "2")
        }
        fn record(tokens: &[&str], position: &mut usize) -> bool {
            if !eat(tokens, position, "{") {
                return false;
            }
            if eat(tokens, position, "}") {
                return true;
            }
            loop {
                if !eat(tokens, position, "..")
                    && !(eat(tokens, position, "A")
                        && eat(tokens, position, ":")
                        && ty(tokens, position))
                {
                    return false;
                }
                if !eat(tokens, position, ",") || tokens.get(*position) == Some(&"}") {
                    break;
                }
            }
            eat(tokens, position, "}")
        }
        fn tuple(tokens: &[&str], position: &mut usize) -> bool {
            type_list(tokens, position, "(", ")")
        }
        fn type_list(tokens: &[&str], position: &mut usize, open: &str, close: &str) -> bool {
            if !eat(tokens, position, open) {
                return false;
            }
            if eat(tokens, position, close) {
                return true;
            }
            if !ty(tokens, position) {
                return false;
            }
            while eat(tokens, position, ",") {
                if tokens.get(*position) == Some(&close) {
                    break;
                }
                if !ty(tokens, position) {
                    return false;
                }
            }
            eat(tokens, position, close)
        }
        fn intersection(tokens: &[&str], position: &mut usize) -> bool {
            if !atom(tokens, position) {
                return false;
            }
            while eat(tokens, position, "&") {
                if !atom(tokens, position) {
                    return false;
                }
            }
            true
        }
        fn ty(tokens: &[&str], position: &mut usize) -> bool {
            if !intersection(tokens, position) {
                return false;
            }
            while eat(tokens, position, "|") {
                if !intersection(tokens, position) {
                    return false;
                }
            }
            true
        }
        let mut position = 0;
        ty(tokens, &mut position) && position == tokens.len()
    }

    #[test]
    fn short_type_sequences_match_an_independent_recognizer() {
        // Each extra token multiplies the case count by eight per alphabet.
        // Keep this exhaustive check small; the differential property below
        // covers longer sequences and combinations across these alphabets.
        for alphabet in [
            ["A", "|", "&", "type", "=", "(", ")", ","],
            ["A", "{", "}", ":", "..", ",", "type", "="],
            ["0", "\"s\"", "|", "&", "(", ")", ",", "="],
            ["A", "-", "1.5", "0", "2", "/", ",", "&"],
            ["A", "(", ")", "->", "|", "&", ",", "type"],
            ["A", "[", "]", ",", "type", "=", "|", "&"],
            ["A", "[", "]", "(", ")", "->", ",", "type"],
            ["A", "[", "]", "{", "}", ":", ",", ".."],
        ] {
            for length in 0..=4 {
                for mut code in 0..alphabet.len().pow(length) {
                    let tokens: Vec<_> = (0..length)
                        .map(|_| {
                            let token = alphabet[code % alphabet.len()];
                            code /= alphabet.len();
                            token
                        })
                        .collect();
                    let source = tokens.join(" ");
                    assert_eq!(
                        checked(&source).diagnostics().is_empty(),
                        reference_type(&tokens),
                        "{source:?}"
                    );
                }
            }
        }
    }

    /// Test recipes normalize singleton tuples away but retain multi-element
    /// tuples, all collections, and infix/declaration association. CST output lowers
    /// independently; this is a syntax model, not collection-type interpretation.
    #[derive(Clone, Debug, PartialEq, Eq)]
    enum Shape {
        /// Exact literal spelling, not its decoded string value.
        StringLiteral(String),
        NumericLiteral(NumericSingleton),
        Ref(Vec<Shape>),
        RefWithTuple(Vec<Shape>, Vec<Shape>),
        Union(Vec<Shape>),
        Intersection(Vec<Shape>),
        Declaration(Option<Box<Shape>>),
        DeclarationWithTuple(Vec<Shape>, Option<Box<Shape>>),
        Tuple(Vec<Shape>),
        Collection(Vec<Shape>),
        Function(Vec<Shape>, Box<Shape>),
        /// None is a `..` item; Some is a property's type, preserving item order.
        Record(Vec<Option<Shape>>),
    }

    /// Numeric singleton recipes model significant token kinds, not decoded values.
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct NumericSingleton {
        negative: bool,
        magnitude: Magnitude,
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    enum Magnitude {
        Integer(String),
        Decimal(String),
        Rational(String, String),
    }

    impl NumericSingleton {
        fn source(&self, trivia: &str) -> String {
            let sign = if self.negative {
                format!("-{trivia}")
            } else {
                String::new()
            };
            match &self.magnitude {
                Magnitude::Integer(text) | Magnitude::Decimal(text) => format!("{sign}{text}"),
                Magnitude::Rational(numerator, denominator) => {
                    // A separating space prevents `/` from merging with a comment opener.
                    let gap = if trivia.starts_with('/') { " " } else { "" };
                    format!("{sign}{numerator}{trivia}/{gap}{trivia}{denominator}")
                }
            }
        }

        fn from_node(cst: &Cst, id: crate::source::CstId) -> Self {
            let tokens: Vec<_> = cst
                .node(id)
                .unwrap()
                .children()
                .iter()
                .map(|id| {
                    cst.token(*id)
                        .expect("numeric singleton children must be tokens")
                })
                .filter(|token| !matches!(token, Token::Trivia(_)))
                .collect();
            let (negative, unsigned) = if let [Token::Minus, rest @ ..] = tokens.as_slice() {
                (true, rest)
            } else {
                (false, tokens.as_slice())
            };
            let magnitude = match unsigned {
                [Token::NumericLiteral(NumericLiteral::Integer(text))] => {
                    Magnitude::Integer(text.clone())
                }
                [Token::NumericLiteral(NumericLiteral::Decimal(text))] => {
                    Magnitude::Decimal(text.clone())
                }
                [
                    Token::NumericLiteral(NumericLiteral::Integer(numerator)),
                    Token::Slash,
                    Token::NumericLiteral(NumericLiteral::Integer(denominator)),
                ] => Magnitude::Rational(numerator.clone(), denominator.clone()),
                _ => panic!("unexpected complete numeric singleton: {tokens:?}"),
            };
            Self {
                negative,
                magnitude,
            }
        }
    }

    /// Keeps static fixtures compact; property generators construct components directly.
    fn numeric_shape(text: &str) -> Shape {
        let unsigned = text.strip_prefix('-').unwrap_or(text);
        let magnitude = if let Some((numerator, denominator)) = unsigned.split_once('/') {
            Magnitude::Rational(numerator.into(), denominator.into())
        } else if unsigned.contains('.') {
            Magnitude::Decimal(unsigned.into())
        } else {
            Magnitude::Integer(unsigned.into())
        };
        Shape::NumericLiteral(NumericSingleton {
            negative: unsigned != text,
            magnitude,
        })
    }

    impl Shape {
        fn source(&self) -> String {
            self.source_with_trailing_commas(false)
        }

        /// Formats independently generated syntax, optionally putting one comma
        /// at every nonempty list's end without introducing any empty elements.
        fn source_with_trailing_commas(&self, trailing: bool) -> String {
            let list = |members: &[Shape]| {
                let mut source = members
                    .iter()
                    .map(|member| member.source_with_trailing_commas(trailing))
                    .collect::<Vec<_>>()
                    .join(", ");
                if trailing && !members.is_empty() {
                    source.push_str(" /*trail*/ , /*é*/ ");
                }
                source
            };
            match self {
                Self::StringLiteral(spelling) => spelling.clone(),
                Self::NumericLiteral(number) => number.source(if trailing { "/*é*/" } else { "" }),
                Self::Ref(arguments) if arguments.is_empty() => "A".into(),
                Self::Ref(arguments) => format!("A<{}>", list(arguments)),
                Self::RefWithTuple(arguments, elements) => format!(
                    "{}{}",
                    Self::Ref(arguments.clone()).source_with_trailing_commas(trailing),
                    Self::Tuple(elements.clone()).source_with_trailing_commas(trailing)
                ),
                Self::Union(members) => members
                    .iter()
                    .map(|member| {
                        format!(
                            "({}{})",
                            member.source_with_trailing_commas(trailing),
                            if trailing { "," } else { "" }
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(" /*é*/ | "),
                Self::Intersection(members) => members
                    .iter()
                    .map(|member| {
                        format!(
                            "({}{})",
                            member.source_with_trailing_commas(trailing),
                            if trailing { "," } else { "" }
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(" /*é*/ & "),
                Self::Declaration(None) => "type tag".into(),
                Self::Declaration(Some(body)) => {
                    format!("type tag = {}", body.source_with_trailing_commas(trailing))
                }
                Self::DeclarationWithTuple(elements, body) => format!(
                    "type tag{}{}",
                    Self::Tuple(elements.clone()).source_with_trailing_commas(trailing),
                    body.as_ref()
                        .map(|body| format!(" = {}", body.source_with_trailing_commas(trailing)))
                        .unwrap_or_default()
                ),
                Self::Tuple(elements) => format!("({})", list(elements)),
                Self::Collection(elements) => format!("[{}]", list(elements)),
                Self::Function(parameters, returned) => format!(
                    "({}) -> {}",
                    list(parameters),
                    returned.source_with_trailing_commas(trailing)
                ),
                Self::Record(items) => {
                    let mut source = items
                        .iter()
                        .enumerate()
                        .map(|(index, value)| {
                            value
                                .as_ref()
                                .map(|value| {
                                    format!(
                                        "p{index}: {}",
                                        value.source_with_trailing_commas(trailing)
                                    )
                                })
                                .unwrap_or_else(|| "..".to_owned())
                        })
                        .collect::<Vec<_>>()
                        .join(", ");
                    if trailing && !items.is_empty() {
                        source.push_str(" /*trail*/ , /*é*/ ");
                    }
                    format!("{{ {source} }}")
                }
            }
        }

        fn normalized(&self) -> Self {
            match self {
                Self::StringLiteral(spelling) => Self::StringLiteral(spelling.clone()),
                Self::NumericLiteral(literal) => Self::NumericLiteral(literal.clone()),
                Self::Tuple(elements) if elements.len() == 1 => elements[0].normalized(),
                Self::Tuple(elements) => {
                    Self::Tuple(elements.iter().map(Self::normalized).collect())
                }
                Self::Collection(elements) => {
                    Self::Collection(elements.iter().map(Self::normalized).collect())
                }
                Self::Function(parameters, returned) => Self::Function(
                    parameters.iter().map(Self::normalized).collect(),
                    Box::new(returned.normalized()),
                ),
                Self::Record(items) => Self::Record(
                    items
                        .iter()
                        .map(|item| item.as_ref().map(Self::normalized))
                        .collect(),
                ),
                Self::Ref(args) => Self::Ref(args.iter().map(Self::normalized).collect()),
                Self::RefWithTuple(args, elements) => Self::RefWithTuple(
                    args.iter().map(Self::normalized).collect(),
                    elements.iter().map(Self::normalized).collect(),
                ),
                Self::Union(members) => Self::Union(members.iter().map(Self::normalized).collect()),
                Self::Intersection(members) => {
                    Self::Intersection(members.iter().map(Self::normalized).collect())
                }
                Self::Declaration(body) => {
                    Self::Declaration(body.as_ref().map(|body| Box::new(body.normalized())))
                }
                Self::DeclarationWithTuple(elements, body) => Self::DeclarationWithTuple(
                    elements.iter().map(Self::normalized).collect(),
                    body.as_ref().map(|body| Box::new(body.normalized())),
                ),
            }
        }
    }

    fn lowered(cst: &Cst, id: crate::source::CstId) -> Shape {
        let node = cst.node(id).unwrap();
        match node.kind() {
            CstKind::Collection => Shape::Collection(
                collection_elements(cst, id)
                    .into_iter()
                    .map(|id| lowered(cst, id))
                    .collect(),
            ),
            CstKind::FunctionType => Shape::Function(
                elements(cst, child(cst, id, CstKind::Tuple))
                    .into_iter()
                    .map(|id| lowered(cst, id))
                    .collect(),
                Box::new(lowered(cst, child(cst, id, CstKind::Type))),
            ),
            CstKind::NumericLiteralType => {
                Shape::NumericLiteral(NumericSingleton::from_node(cst, id))
            }
            CstKind::StringLiteralType => Shape::StringLiteral(
                node.children()
                    .iter()
                    .find_map(|id| match cst.token(*id) {
                        Some(Token::StringLiteral(spelling)) => Some(spelling.clone()),
                        _ => None,
                    })
                    .unwrap(),
            ),
            CstKind::Record => {
                let group = child(cst, id, CstKind::Group(Delimiter::Brace));
                Shape::Record(
                    cst.node(group)
                        .unwrap()
                        .children()
                        .iter()
                        .filter_map(|id| {
                            if cst.token(*id) == Some(&Token::DotDot) {
                                Some(None)
                            } else if cst
                                .node(*id)
                                .is_some_and(|node| node.kind() == CstKind::RecordProperty)
                            {
                                Some(Some(lowered(cst, child(cst, *id, CstKind::Type))))
                            } else {
                                None
                            }
                        })
                        .collect(),
                )
            }
            CstKind::Tuple => {
                let group = child(
                    cst,
                    id,
                    CstKind::Group(crate::token::Delimiter::Parenthesis),
                );
                let elements = operands(cst, group);
                if elements.len() == 1 {
                    lowered(cst, elements[0])
                } else {
                    Shape::Tuple(elements.into_iter().map(|id| lowered(cst, id)).collect())
                }
            }
            CstKind::Type | CstKind::Group(_) => lowered(
                cst,
                *node
                    .children()
                    .iter()
                    .find(|id| cst.node(**id).is_some())
                    .unwrap(),
            ),
            CstKind::Union => Shape::Union(
                operands(cst, id)
                    .into_iter()
                    .map(|id| lowered(cst, id))
                    .collect(),
            ),
            CstKind::Intersection => Shape::Intersection(
                operands(cst, id)
                    .into_iter()
                    .map(|id| lowered(cst, id))
                    .collect(),
            ),
            CstKind::TypeDefinition => {
                let body = node
                    .children()
                    .iter()
                    .find(|id| {
                        cst.node(**id)
                            .is_some_and(|node| node.kind() == CstKind::Type)
                    })
                    .map(|id| Box::new(lowered(cst, *id)));
                if let Some(tuple) = node.children().iter().find(|id| {
                    cst.node(**id)
                        .is_some_and(|node| node.kind() == CstKind::Tuple)
                }) {
                    Shape::DeclarationWithTuple(
                        elements(cst, *tuple)
                            .into_iter()
                            .map(|id| lowered(cst, id))
                            .collect(),
                        body,
                    )
                } else {
                    Shape::Declaration(body)
                }
            }
            CstKind::TypeRef => {
                let segment = child(cst, id, CstKind::TypeSegment);
                let arguments = cst.node(segment).unwrap().children().iter().find(|id| {
                    cst.node(**id)
                        .is_some_and(|node| node.kind() == CstKind::GenericArguments)
                });
                let arguments = arguments
                    .map(|id| {
                        operands(cst, *id)
                            .into_iter()
                            .map(|id| lowered(cst, id))
                            .collect()
                    })
                    .unwrap_or_default();
                if let Some(tuple) = node.children().iter().find(|id| {
                    cst.node(**id)
                        .is_some_and(|node| node.kind() == CstKind::Tuple)
                }) {
                    Shape::RefWithTuple(
                        arguments,
                        elements(cst, *tuple)
                            .into_iter()
                            .map(|id| lowered(cst, id))
                            .collect(),
                    )
                } else {
                    Shape::Ref(arguments)
                }
            }
            _ => panic!("unexpected valid recipe node: {:?}", node.kind()),
        }
    }

    fn numeric_singletons() -> impl Strategy<Value = NumericSingleton> {
        (
            any::<bool>(),
            prop_oneof![
                "[0-9]{1,40}".prop_map(Magnitude::Integer),
                ("[0-9]{1,40}", "[0-9]{1,40}").prop_map(|(whole, fraction)| Magnitude::Decimal(
                    format!("{whole}.{fraction}")
                )),
                ("[0-9]{1,40}", "[0-9]{1,40}").prop_map(|(numerator, denominator)| {
                    Magnitude::Rational(numerator, denominator)
                }),
            ],
        )
            .prop_map(|(negative, magnitude)| NumericSingleton {
                negative,
                magnitude,
            })
    }

    fn shapes() -> BoxedStrategy<Shape> {
        prop_oneof![
            Just(Shape::Ref(Vec::new())),
            Just(Shape::Declaration(None)),
            prop::sample::select(vec![
                r#""""#,
                r#""tag""#,
                r#""é🦀""#,
                r#""\"\\\n\t\0""#,
                r#""|&,:..{}[]()<>""#
            ])
            .prop_map(|spelling| Shape::StringLiteral(spelling.to_owned())),
            numeric_singletons().prop_map(Shape::NumericLiteral),
        ]
        .prop_recursive(4, 48, 6, |inner| {
            prop_oneof![
                prop::collection::vec(inner.clone(), 2..5).prop_map(Shape::Union),
                prop::collection::vec(inner.clone(), 2..5).prop_map(Shape::Intersection),
                prop::collection::vec(inner.clone(), 0..5).prop_map(Shape::Tuple),
                prop::collection::vec(inner.clone(), 0..5).prop_map(Shape::Collection),
                prop::collection::vec(prop::option::of(inner.clone()), 0..5)
                    .prop_map(Shape::Record),
                (prop::collection::vec(inner.clone(), 0..4), inner.clone()).prop_map(
                    |(parameters, returned)| Shape::Function(parameters, Box::new(returned))
                ),
                (
                    prop::collection::vec(inner.clone(), 0..4),
                    prop::collection::vec(inner.clone(), 0..4)
                )
                    .prop_map(|(args, elements)| Shape::RefWithTuple(args, elements)),
                (
                    prop::collection::vec(inner.clone(), 0..4),
                    prop::option::of(inner.clone())
                )
                    .prop_map(|(elements, body)| {
                        Shape::DeclarationWithTuple(elements, body.map(Box::new))
                    }),
                inner
                    .clone()
                    .prop_map(|inner| Shape::Declaration(Some(Box::new(inner)))),
                prop::collection::vec(inner, 1..4).prop_map(Shape::Ref),
            ]
        })
        .boxed()
    }

    proptest! {
        #[test]
        fn incomplete_singletons_leave_real_separators_and_later_type_arguments(
            digits in "[0-9]{1,40}",
            sign_only in any::<bool>(),
            later in numeric_singletons(),
            trivia in prop::sample::select(vec!["", " ", " /*é🦀*/ ", " //gap\r\n "]),
        ) {
            let (partial, error) = if sign_only {
                ("-".to_owned(), Expected::Item("number"))
            } else {
                (format!("-{trivia}{digits}{trivia}/"), Expected::Item("integer"))
            };
            let source = format!("Box<{partial}{trivia},{trivia}{}>", later.source(trivia));
            let cst = checked(&source);
            prop_assert_eq!(cst.diagnostics().len(), 1, "{:?}", source);
            let diagnostic = &cst.diagnostics()[0];
            prop_assert_eq!(diagnostic.kind, crate::diagnostic::DiagnosticKind::ExpectedSyntax { expected: error });
            prop_assert_eq!(&source[diagnostic.span.range()], ",");
            let ty = child(&cst, cst.root(), CstKind::Type);
            let reference = child(&cst, ty, CstKind::TypeRef);
            let segment = child(&cst, reference, CstKind::TypeSegment);
            let list = child(&cst, segment, CstKind::GenericArguments);
            let arguments = operands(&cst, list);
            prop_assert_eq!(arguments.len(), 2);
            let incomplete = child(&cst, arguments[0], CstKind::NumericLiteralType);
            prop_assert_eq!(cst.source().slice(incomplete), Some(partial.as_str()));
            prop_assert_eq!(lowered(&cst, arguments[1]), Shape::NumericLiteral(later));
            let list = cst.node(list).unwrap();
            prop_assert!(list.children().iter().any(|id| cst.token(*id) == Some(&Token::Comma)));
            prop_assert!(list.closing_delimiter().is_some());
        }

        #[test]
        fn generated_singletons_share_source_tokens_with_distinct_value_forms(
            number in numeric_singletons(),
            trivia in prop::sample::select(vec!["", " \t", "/*é🦀*/", "//gap\r\n"]),
        ) {
            let source = number.source(trivia);
            let ty = checked(&source);
            let value = assert_parse_with(&source, crate::parse_expression);
            prop_assert!(ty.diagnostics().is_empty(), "{:?}", source);
            prop_assert!(value.diagnostics().is_empty(), "{:?}", source);
            let type_node = child(&ty, ty.root(), CstKind::Type);
            let singleton = child(&ty, type_node, CstKind::NumericLiteralType);
            prop_assert_eq!(NumericSingleton::from_node(&ty, singleton), number.clone());

            let expression = child(&value, value.root(), CstKind::Expression);
            let mut operand = value.node(expression).unwrap().children()[0];
            let significant = |id| {
                value.node(id).unwrap().children().iter().copied()
                    .filter(|id| !matches!(value.token(*id), Some(Token::Trivia(_))))
                    .collect::<Vec<_>>()
            };
            if let Magnitude::Rational(_, denominator) = &number.magnitude {
                prop_assert_eq!(value.node(operand).unwrap().kind(), CstKind::BinaryExpression);
                let parts = significant(operand);
                prop_assert_eq!(parts.len(), 3);
                prop_assert_eq!(value.token(parts[1]), Some(&Token::Slash));
                prop_assert_eq!(value.node(parts[2]).unwrap().kind(), CstKind::NumericLiteralExpression);
                prop_assert_eq!(value.token(significant(parts[2])[0]),
                    Some(&Token::NumericLiteral(NumericLiteral::Integer(denominator.clone()))));
                operand = parts[0];
            }
            if number.negative {
                prop_assert_eq!(value.node(operand).unwrap().kind(), CstKind::UnaryExpression);
                let parts = significant(operand);
                prop_assert_eq!(parts.len(), 2);
                prop_assert_eq!(value.token(parts[0]), Some(&Token::Minus));
                operand = parts[1];
            }
            prop_assert_eq!(value.node(operand).unwrap().kind(), CstKind::NumericLiteralExpression);
            let expected = match number.magnitude {
                Magnitude::Integer(text) | Magnitude::Rational(text, _) => NumericLiteral::Integer(text),
                Magnitude::Decimal(text) => NumericLiteral::Decimal(text),
            };
            prop_assert_eq!(value.token(significant(operand)[0]), Some(&Token::NumericLiteral(expected)));
            prop_assert_eq!(ty.leaves(singleton).unwrap().collect::<Vec<_>>(),
                value.leaves(expression).unwrap().collect::<Vec<_>>());
        }

        #[test]
        fn generated_value_operators_do_not_extend_numeric_singleton_syntax(
            digits in "[0-9]{1,40}",
            denominator in "[0-9]{1,40}",
            trivia in prop::sample::select(vec![" ", " /*é*/ ", " //gap\r\n "]),
        ) {
            for source in [
                format!("-{trivia}-{digits}"),
                format!("{digits}{trivia}/{trivia}-{denominator}"),
                format!("{digits}{trivia}/{trivia}{denominator}.0"),
                format!("{digits}.0{trivia}/{trivia}{denominator}"),
                format!("{digits}/{denominator}{trivia}/{trivia}0"),
                format!("{digits}{trivia}+{trivia}{denominator}"),
            ] {
                prop_assert!(!checked(&source).diagnostics().is_empty(), "{:?}", source);
                prop_assert!(assert_parse_with(&source, crate::parse_expression).diagnostics().is_empty(),
                    "{:?}", source);
            }
        }

        #[test]
        fn generated_type_sequences_match_an_independent_recognizer(
            tokens in prop::collection::vec(prop::sample::select(vec![
                "A", "|", "&", "type", "=", "(", ")", ",", "{", "}", ":",
                "..", "\"s\"", "0", "2", "1.5", "-", "/", "->", "[", "]",
            ]), 0..=64),
        ) {
            let source = tokens.join(" ");
            prop_assert_eq!(
                checked(&source).diagnostics().is_empty(),
                reference_type(&tokens),
                "{:?}", source,
            );
        }

        #[test]
        fn unparenthesized_mixed_chains_follow_intersection_precedence(operators in prop::collection::vec(any::<bool>(), 0..100)) {
            let mut source = "A".to_owned();
            let mut groups = vec![1usize];
            for intersection in operators {
                source.push_str(if intersection { " & A" } else { " | A" });
                if intersection { *groups.last_mut().unwrap() += 1; }
                else { groups.push(1); }
            }
            let members: Vec<_> = groups.into_iter().map(|count| if count == 1 { Shape::Ref(vec![]) } else { Shape::Intersection(vec![Shape::Ref(vec![]); count]) }).collect();
            let expected = if members.len() == 1 { members.into_iter().next().unwrap() } else { Shape::Union(members) };
            let cst = checked(&source);
            prop_assert!(cst.diagnostics().is_empty());
            prop_assert_eq!(lowered(&cst, child(&cst, cst.root(), CstKind::Type)), expected);
        }

        #[test]
        fn generated_type_forms_preserve_association(shape in shapes()) {
            for source in [shape.source(), shape.source_with_trailing_commas(true)] {
                let cst = checked(&source);
                prop_assert!(cst.diagnostics().is_empty());
                prop_assert_eq!(lowered(&cst, child(&cst, cst.root(), CstKind::Type)), shape.normalized());
            }
        }

        #[test]
        fn generated_collections_preserve_every_element_and_optional_trailing_commas(
            members in prop::collection::vec(shapes(), 0..8),
        ) {
            let shape = Shape::Collection(members);
            for source in [shape.source(), shape.source_with_trailing_commas(true)] {
                let cst = checked(&source);
                prop_assert!(cst.diagnostics().is_empty());
                let ty = child(&cst, cst.root(), CstKind::Type);
                prop_assert_eq!(lowered(&cst, ty), shape.normalized());
            }
        }

        #[test]
        fn malformed_infix_streams_preserve_all_scopes(parts in prop::collection::vec(prop::sample::select(vec!["A", "type", "=", "->", "|", "&", "::", ":", "..", "<", ">", ",", "(", ")", "[", "]", "{", "}", "/*é*/", "@", "\"|&):..}\"", "42", "-001.0200", "-1/2", "1/0", "1e3", "- 1", "--1"]), 0..100)) {
            let source = parts.join(" ");
            checked(&source);
            checked(&format!("[{source}]"));
        }
    }

    /// Runs structure fixtures through production recovery, asserting that their
    /// successful recognition did not silently repair supposedly valid syntax.
    fn parse_type(cursor: &mut Cursor<'_>, events: &mut Vec<Event>) -> Result<(), ParseError> {
        let mut recovery = Recovery::default();
        let result = super::parse_type(cursor, events, &mut recovery);
        assert!(
            recovery.diagnostics.is_empty(),
            "{:?}",
            recovery.diagnostics
        );
        result
    }

    /// Validates successful output independently of the rule implementations and
    /// returns completed nodes in postorder with their nesting depths and ranges.
    fn nodes(events: &[Event], end: usize) -> Vec<(GrammarKind, usize, Range<usize>)> {
        let mut stack = Vec::new();
        let mut result = Vec::new();
        let mut previous = 0;
        for event in events {
            let position = match *event {
                Event::Placeholder => continue,
                Event::GroupStart { .. } | Event::GroupEnd | Event::Wrap { .. } => {
                    panic!("fixture uses one cursor scope")
                }
                Event::Start { kind, position } => {
                    stack.push((kind, stack.len(), position));
                    position
                }
                Event::Finish { position } => {
                    let (kind, depth, start) = stack.pop().expect("finish needs a start");
                    assert!(start < position, "grammar nodes consume input");
                    result.push((kind, depth, start..position));
                    position
                }
            };
            assert!(previous <= position && position <= end);
            previous = position;
        }
        assert!(stack.is_empty(), "successful output must be balanced");
        assert_eq!(previous, end);
        result
    }

    /// Looks up raw ranges through the cursor's scope, including retained trivia.
    fn text(tree: &Cst, cursor: &Cursor<'_>, range: Range<usize>) -> String {
        cursor.children[range]
            .iter()
            .map(|id| tree.source().slice(*id).unwrap())
            .collect()
    }

    #[test]
    fn a_bare_identifier_records_each_rule_without_allocating_source_ids() {
        let tree = group(lex("Name"));
        let spans = tree.source().span_count();
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let mut events = Vec::new();
        parse_type(&mut cursor, &mut events).unwrap();
        assert_eq!(
            events,
            [
                Event::Start {
                    kind: GrammarKind::Type,
                    position: 0
                },
                Event::Placeholder,
                Event::Placeholder,
                Event::Start {
                    kind: GrammarKind::TypeRef,
                    position: 0
                },
                Event::Start {
                    kind: GrammarKind::TypeSegment,
                    position: 0
                },
                Event::Finish { position: 1 },
                Event::Finish { position: 1 },
                Event::Finish { position: 1 },
            ]
        );
        assert_eq!(nodes(&events, cursor.position()).len(), 3);
        assert_eq!(cursor.peek(), None);
        assert_eq!(tree.source().span_count(), spans);
    }

    #[test]
    fn qualification_records_a_flat_sequence_of_segments() {
        let tree = group(lex("A::B::C::D"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let mut events = Vec::new();
        parse_type(&mut cursor, &mut events).unwrap();
        let parsed = nodes(&events, cursor.position());
        let segments: Vec<_> = parsed
            .iter()
            .filter_map(|(kind, depth, range)| {
                if *kind != GrammarKind::TypeSegment {
                    return None;
                }
                assert_eq!(*depth, 2);
                Some(text(&tree, &cursor, range.clone()))
            })
            .collect();
        assert_eq!(segments, ["A", "B", "C", "D"]);
        assert_eq!(
            parsed
                .iter()
                .filter(|(kind, _, _)| *kind == GrammarKind::TypeRef)
                .count(),
            1
        );
        assert_eq!(cursor.peek(), None);
    }

    #[test]
    fn every_path_segment_can_have_its_own_generic_arguments() {
        let tree = group(lex("A<B, C>::D<E>::F"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let mut events = Vec::new();
        parse_type(&mut cursor, &mut events).unwrap();
        let parsed = nodes(&events, cursor.position());
        let outer_segments: Vec<_> = parsed
            .iter()
            .filter(|(kind, depth, _)| *kind == GrammarKind::TypeSegment && *depth == 2)
            .map(|(_, _, range)| text(&tree, &cursor, range.clone()))
            .collect();
        assert_eq!(outer_segments, ["A<B, C>", "D<E>", "F"]);
        let arguments: Vec<_> = parsed
            .iter()
            .filter(|(kind, _, _)| *kind == GrammarKind::GenericArguments)
            .map(|(_, _, range)| text(&tree, &cursor, range.clone()))
            .collect();
        assert_eq!(arguments, ["<B, C>", "<E>"]);
        let types: Vec<_> = parsed
            .iter()
            .filter(|(kind, depth, _)| *kind == GrammarKind::Type && *depth == 4)
            .map(|(_, _, range)| text(&tree, &cursor, range.clone()))
            .collect();
        assert_eq!(types, ["B", " C", "E"]);
    }

    #[test]
    fn generic_arguments_recurse_into_qualified_types_and_consume_their_own_closers() {
        let source = "Outer<module::Inner<A<B>>, Pair<C, D>>::Tail<E>> next";
        let tree = group(lex(source));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let mut events = Vec::new();
        parse_type(&mut cursor, &mut events).unwrap();
        let parsed = nodes(&events, cursor.position());
        let arguments: Vec<_> = parsed
            .iter()
            .filter(|(kind, _, _)| *kind == GrammarKind::GenericArguments)
            .map(|(_, _, range)| text(&tree, &cursor, range.clone()))
            .collect();
        assert_eq!(
            arguments,
            [
                "<B>",
                "<A<B>>",
                "<C, D>",
                "<module::Inner<A<B>>, Pair<C, D>>",
                "<E>"
            ]
        );
        assert_eq!(
            text(&tree, &cursor, cursor.position()..cursor.children.len()),
            "> next"
        );
    }

    #[test]
    fn raw_ranges_keep_utf8_comments_and_all_internal_punctuation() {
        let source = " /*é*/ A /*a*/ < /*b*/ B /*c*/ :: /*d*/ C /*e*/, /*f*/ D /*g*/ > /*h*/ :: /*i*/ E /*tail*/ ";
        let tree = group(lex(source));
        let original_ids = tree.node(tree.root()).unwrap().children().to_vec();
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let mut events = Vec::new();
        parse_type(&mut cursor, &mut events).unwrap();
        let parsed = nodes(&events, cursor.position());
        let (_, _, root_range) = parsed.last().unwrap();
        let consumed = text(&tree, &cursor, root_range.clone());
        let remaining = text(&tree, &cursor, cursor.position()..cursor.children.len());
        assert_eq!(remaining, " /*tail*/ ");
        assert_eq!(consumed + &remaining, source);
        assert_eq!(tree.node(tree.root()).unwrap().children(), original_ids);
        assert_eq!(cursor.peek(), None);
        let arguments: Vec<_> = parsed
            .iter()
            .filter(|(kind, _, _)| *kind == GrammarKind::GenericArguments)
            .map(|(_, _, range)| text(&tree, &cursor, range.clone()))
            .collect();
        assert_eq!(
            arguments,
            ["< /*b*/ B /*c*/ :: /*d*/ C /*e*/, /*f*/ D /*g*/ >"]
        );
    }

    #[test]
    fn a_type_parser_leaves_enclosing_syntax_and_trailing_trivia_to_its_caller() {
        for suffix in [", B", ">", " = B", " B", " [B]", " /*tail*/ ", " /*é*/"] {
            let source = format!("A<B>::C{suffix}");
            let tree = group(lex(source));
            let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
            let mut events = Vec::new();
            parse_type(&mut cursor, &mut events).unwrap();
            nodes(&events, cursor.position());
            assert_eq!(text(&tree, &cursor, 0..cursor.position()), "A<B>::C");
            assert_eq!(
                text(&tree, &cursor, cursor.position()..cursor.children.len()),
                suffix
            );
        }
    }

    #[test]
    fn invalid_type_starts_fail_without_consuming_or_recording_a_node() {
        for source in ["", " /*é*/ ", "/", "::A", "<A>", "let", "@", "é"] {
            let tree = group(lex(source));
            let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
            let expected = cursor.error(Expected::Item("type"));
            let mut events = Vec::new();
            assert_eq!(
                parse_type(&mut cursor, &mut events),
                Err(expected),
                "{source:?}"
            );
            assert_eq!(cursor.position(), 0);
            assert!(events.is_empty());
        }
    }

    #[test]
    fn committed_path_and_argument_failures_report_the_first_local_error() {
        for (source, expected, focus) in [
            ("A::", Expected::Item("identifier"), ""),
            ("A::type", Expected::Item("identifier"), "type"),
            ("A::::B", Expected::Item("identifier"), "::"),
            ("A<>", Expected::Item("type"), ">"),
            ("A<B,,>", Expected::Item("type"), ","),
            ("A<B,,C>", Expected::Item("type"), ","),
            ("A<B C>", Expected::Token(&Token::Comma), "C"),
            ("A<", Expected::Item("type"), ""),
            ("A<B", Expected::Token(&Token::GreaterThan), ""),
            ("A<B,", Expected::Token(&Token::GreaterThan), ""),
            ("A<B::>", Expected::Item("identifier"), ">"),
            ("A<B<C,,>, D>", Expected::Item("type"), ","),
            ("A<@>", Expected::Item("type"), "@"),
            ("A<é>", Expected::Item("type"), "é"),
            ("A<B> :: /*é*/", Expected::Item("identifier"), ""),
        ] {
            let tree = group(lex(source));
            let diagnostics = tree.diagnostics().to_vec();
            let spans = tree.source().span_count();
            let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
            let mut events = Vec::new();
            let mut recovery = Recovery::default();
            super::parse_type(&mut cursor, &mut events, &mut recovery).unwrap();
            nodes(&events, cursor.position());
            let error = recovery.diagnostics[0];
            assert_eq!(
                error.kind,
                crate::diagnostic::DiagnosticKind::ExpectedSyntax { expected },
                "{source:?}"
            );
            assert_eq!(&source[error.span.range()], focus, "{source:?}");
            if focus.is_empty() {
                assert_eq!(
                    error.span,
                    Span {
                        start: source.len(),
                        end: source.len()
                    }
                );
            }
            assert_eq!(tree.diagnostics(), diagnostics);
            assert_eq!(tree.source().span_count(), spans);
        }
    }

    #[test]
    fn collection_arguments_keep_their_bracket_group_and_local_commas() {
        for (source, count) in [
            ("A<[]>", 0),
            ("A<[B]>", 1),
            ("A<[B,C,]>", 2),
            (
                "A<[[B], C | D, () -> E, type F = G | H, {x: \"tag\"}, -1/2]>",
                6,
            ),
        ] {
            let cst = checked(source);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            let ty = child(&cst, cst.root(), CstKind::Type);
            let reference = child(&cst, ty, CstKind::TypeRef);
            let segment = child(&cst, reference, CstKind::TypeSegment);
            let arguments = child(&cst, segment, CstKind::GenericArguments);
            let arguments = operands(&cst, arguments);
            assert_eq!(arguments.len(), 1);
            let collection = child(&cst, arguments[0], CstKind::Collection);
            let group = child(&cst, collection, CstKind::Group(Delimiter::Bracket));
            assert_eq!(operands(&cst, group).len(), count);
            assert_eq!(cst.node(collection).unwrap().children(), &[group]);
            assert_eq!(cst.source().span(group), cst.source().span(collection));
        }
    }

    #[test]
    fn parsing_a_group_interior_stops_at_its_real_or_recovered_boundary() {
        for source in ["(A<B>) next", "(A<B>"] {
            let tree = group(lex(source));
            let parent = tree.node(tree.root()).unwrap().children()[0];
            let mut cursor = Cursor::new(&tree, parent).unwrap();
            let mut events = Vec::new();
            parse_type(&mut cursor, &mut events).unwrap();
            nodes(&events, cursor.position());
            assert_eq!(text(&tree, &cursor, 0..cursor.position()), "A<B>");
            assert_eq!(cursor.peek(), None);
        }
        for source in ["(A<B) next", "(A<B"] {
            let tree = group(lex(source));
            let parent = tree.node(tree.root()).unwrap().children()[0];
            let mut cursor = Cursor::new(&tree, parent).unwrap();
            let mut events = Vec::new();
            let mut recovery = Recovery::default();
            super::parse_type(&mut cursor, &mut events, &mut recovery).unwrap();
            assert_eq!(
                recovery.diagnostics,
                [ParseError {
                    expected: Expected::Token(&Token::GreaterThan),
                    span: Span { start: 4, end: 4 },
                }
                .into()]
            );
            nodes(&events, cursor.position());
            assert_eq!(cursor.peek(), None);
        }
    }

    #[test]
    fn repeated_prefix_parses_append_independent_balanced_output() {
        let tree = group(lex("A<B>, C::D"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let mut events = Vec::new();
        parse_type(&mut cursor, &mut events).unwrap();
        nodes(&events, cursor.position());
        let split = events.len();
        cursor.expect(&Token::Comma).unwrap();
        let start = cursor.position();
        parse_type(&mut cursor, &mut events).unwrap();
        nodes(&events[split..], cursor.position());
        assert_eq!(
            events[split],
            Event::Start {
                kind: GrammarKind::Type,
                position: start
            }
        );
        assert_eq!(cursor.peek(), None);
    }

    #[test]
    fn recovery_keeps_prior_output_and_completes_its_own_events() {
        let tree = group(lex("A, B<C,,>"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let mut events = Vec::new();
        parse_type(&mut cursor, &mut events).unwrap();
        let completed = events.clone();
        cursor.expect(&Token::Comma).unwrap();
        let mut recovery = Recovery::default();
        super::parse_type(&mut cursor, &mut events, &mut recovery).unwrap();
        assert_eq!(
            recovery.diagnostics[0].kind,
            crate::diagnostic::DiagnosticKind::ExpectedSyntax {
                expected: Expected::Item("type")
            }
        );
        assert_eq!(events[..completed.len()], completed);
        let appended = &events[completed.len()..];
        let starts = appended
            .iter()
            .filter(|event| matches!(event, Event::Start { .. }))
            .count();
        let finishes = appended
            .iter()
            .filter(|event| matches!(event, Event::Finish { .. }))
            .count();
        assert_eq!(starts, finishes);
        nodes(appended, cursor.position());
        assert_eq!(cursor.peek(), None);
    }

    #[test]
    fn nested_arguments_record_balanced_ranges_at_each_recursive_level() {
        let nesting = 32;
        let source = format!("{}Leaf{}", "A<".repeat(nesting), ">".repeat(nesting));
        let tree = group(lex(source));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let mut events = Vec::new();
        parse_type(&mut cursor, &mut events).unwrap();
        let parsed = nodes(&events, cursor.position());
        assert_eq!(parsed.len(), 4 * nesting + 3);
        assert_eq!(
            parsed.iter().map(|(_, depth, _)| *depth).max(),
            Some(4 * nesting + 2)
        );
        assert_eq!(cursor.peek(), None);
    }

    #[test]
    fn long_paths_iterate_without_turning_segments_into_recursive_calls() {
        let source = std::iter::repeat_n("A", 4096)
            .collect::<Vec<_>>()
            .join("::");
        let tree = group(lex(source));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let mut events = Vec::new();
        parse_type(&mut cursor, &mut events).unwrap();
        let parsed = nodes(&events, cursor.position());
        assert_eq!(parsed.len(), 4098);
        assert_eq!(parsed.iter().map(|(_, depth, _)| *depth).max(), Some(2));
        assert_eq!(cursor.peek(), None);
    }
}
