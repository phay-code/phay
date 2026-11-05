//! Recursive-descent recognition of type references.
//!
//! Each grammar rule has its own parser. Type references keep path segments as
//! siblings; only generic arguments recurse back into the type parser. Parsers
//! consume a prefix of one cursor scope, leaving enclosing punctuation to callers.
//!
//! Output records nested grammar boundaries at raw cursor positions, not owned
//! syntax nodes. This leaves source IDs and the grouped CST untouched and avoids
//! recursively owned parser output. Recovery completes balanced events, retaining
//! skipped ranges as error nodes and leaving enclosing punctuation to its owner.

use super::{Cursor, Expected, MAX_TYPE_NESTING, ParseError};
use crate::diagnostic::{Diagnostic, DiagnosticKind};
use crate::token::Token;

/// Grammar categories emitted by recognition and mapped to CST kinds by the
/// sink. A reference's segments are siblings, not a binary path tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum GrammarKind {
    /// A type expression, currently containing exactly one type reference.
    Type,
    /// A nonempty flat sequence of qualified segments.
    TypeRef,
    /// An identifier with optional generic arguments.
    TypeSegment,
    /// An angle-bracketed type list, possibly missing required items after recovery.
    GenericArguments,
    /// Nonempty input skipped during recovery, including intact delimiter groups.
    Error,
}

/// Per-parse grammar diagnostics and the active generic-list depth. Recognition
/// borrows the CST; diagnostics do not allocate syntax IDs or mutate that tree.
#[derive(Default)]
pub(super) struct Recovery {
    /// Emission-ordered errors; monotone cursor movement keeps primary positions
    /// nondecreasing, including innermost-first missing closers at a shared EOF.
    pub(super) diagnostics: Vec<Diagnostic>,
    /// Simultaneously active supported lists; checked before another recursion.
    depth: usize,
}

impl Recovery {
    /// Records a focused expectation at the current monotonically advancing cursor.
    pub(super) fn report(&mut self, error: ParseError) {
        self.diagnostics.push(error.into());
    }
}

/// One boundary in a flat grammar description. Positions are raw child indices
/// in the supplied cursor, never token indices or source IDs. Between boundaries,
/// the original child range supplies punctuation and trivia without copying it.
/// Successful output is balanced, nested, and nondecreasing in position. A
/// finished node covers the half-open range from its start to its finish.
/// Keep events with their cursor scope: equal positions from different scopes
/// do not identify the same children.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Event {
    /// Begins a grammar node before any of its children are consumed.
    Start { kind: GrammarKind, position: usize },
    /// Ends the most recently started node after its last consumed child.
    Finish { position: usize },
}

/// Parses one `Type`, currently a type reference. Other significant input fails
/// with one "type" expectation without consumption. Valid recognition leaves
/// trailing trivia and enclosing punctuation unconsumed; recovery can consume
/// trailing trivia at a scope boundary. This rule is not an EOF check.
/// Appends events without replacing earlier output from the same cursor scope.
/// Initial recognition failure changes neither input nor events. Once an
/// identifier commits to a type, local recovery always completes its events.
pub(super) fn parse_type(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
        return Err(cursor.error(Expected::Item("type")));
    }
    parse_node(GrammarKind::Type, cursor, events, |cursor, events| {
        parse_type_ref(cursor, events, recovery)
    })
}

/// Parses one or more flat path segments. Consuming `::` commits to another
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
                skip_unexpected(cursor, events, |token| {
                    matches!(
                        token,
                        Some(
                            Token::Identifier(_)
                                | Token::ColonColon
                                | Token::Comma
                                | Token::GreaterThan
                        )
                    )
                });
                if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
                    parse_type_segment(cursor, events, recovery)?;
                }
            }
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
    if recovery.depth == MAX_TYPE_NESTING {
        recovery.diagnostics.push(Diagnostic {
            kind: DiagnosticKind::TypeNestingLimitExceeded {
                limit: MAX_TYPE_NESTING,
            },
            span: cursor.error(Expected::Token(&Token::LessThan)).span,
        });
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
                skip_unexpected(cursor, events, argument_boundary);
                reported = true;
            } else {
                need_item = false;
                reported = false;
            }
        } else if cursor.eat(&Token::Comma).is_some() {
            need_item = true;
            reported = false;
        } else {
            if !reported {
                recovery.report(cursor.error(Expected::Token(&Token::Comma)));
            }
            skip_unexpected(cursor, events, argument_boundary);
            // An identifier can start the next item even when its comma is
            // missing. Other synchronization points are handled by the loop.
            need_item = matches!(cursor.peek_token(), Some(Token::Identifier(_)));
            reported = true;
        }
    }
}

/// Local list synchronization points; fixed groups remain indivisible items.
fn argument_boundary(token: Option<&Token>) -> bool {
    matches!(
        token,
        Some(Token::Identifier(_) | Token::Comma | Token::GreaterThan)
    )
}

/// Skips a nonempty malformed range to a caller-selected significant token.
/// Nested angle lists are skipped as units with an iterative depth counter;
/// fixed groups are already atomic CST children. A stop at the current item
/// consumes nothing and emits no empty error node. EOF absorbs trailing trivia
/// only when some unexpected significant input was consumed.
pub(super) fn skip_unexpected(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    mut stop: impl FnMut(Option<&Token>) -> bool,
) {
    let start = cursor.position();
    let mut depth = 0;
    let mut consumed = false;
    while cursor.peek().is_some() {
        let token = cursor.peek_token();
        if depth == 0 && stop(token) {
            break;
        }
        match token {
            Some(Token::LessThan) => depth += 1,
            Some(Token::GreaterThan) if depth > 0 => depth -= 1,
            _ => {}
        }
        cursor.bump();
        consumed = true;
    }
    if consumed {
        if cursor.peek().is_none() {
            cursor.position += cursor.remaining().len();
        }
        record_error(cursor, events, start);
    }
}

/// Records only real consumed children; missing syntax never gets an identity.
fn record_error(cursor: &Cursor<'_>, events: &mut Vec<Event>, start: usize) {
    assert!(!cursor.consumed_from(start).is_empty());
    events.push(Event::Start {
        kind: GrammarKind::Error,
        position: start,
    });
    events.push(Event::Finish {
        position: cursor.position(),
    });
}

/// Records one rule's raw input range around its nested rule calls. Leading
/// trivia consumed by the first child belongs inside this range; trailing trivia
/// stays outside unless punctuation or recovery consumes it. A generic list
/// starts at its real opener, leaving any preceding trivia with the segment.
/// Callers check recognition before starting a node and recover committed errors
/// internally, so propagated recognition errors never leave partial events.
fn parse_node(
    kind: GrammarKind,
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    parse: impl FnOnce(&mut Cursor<'_>, &mut Vec<Event>) -> Result<(), ParseError>,
) -> Result<(), ParseError> {
    events.push(Event::Start {
        kind,
        position: if kind == GrammarKind::GenericArguments {
            cursor.significant_index().unwrap()
        } else {
            cursor.position()
        },
    });
    parse(cursor, events)?;
    events.push(Event::Finish {
        position: cursor.position(),
    });
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::ops::Range;

    use super::{Event, GrammarKind, Recovery};
    use crate::parser::{Cursor, Expected, ParseError};
    use crate::source::Span;
    use crate::token::Token;
    use crate::{Cst, group, lex};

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
        for suffix in [
            ", B",
            ">",
            " = B",
            " | B",
            " B",
            " (B)",
            " /*tail*/ ",
            " /*é*/",
        ] {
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
        for source in [
            "", " /*é*/ ", "type", "12", "\"A\"", "::A", "<A>", "(A)", "[A]", "{A}", "@", "é",
        ] {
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
            ("A<B,>", Expected::Item("type"), ">"),
            ("A<B,,C>", Expected::Item("type"), ","),
            ("A<B C>", Expected::Token(&Token::Comma), "C"),
            ("A<", Expected::Item("type"), ""),
            ("A<B", Expected::Token(&Token::GreaterThan), ""),
            ("A<B,", Expected::Item("type"), ""),
            ("A<B::>", Expected::Item("identifier"), ">"),
            ("A<B<C,>, D>", Expected::Item("type"), ">"),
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
    fn fixed_groups_are_not_type_forms_and_cannot_supply_list_punctuation() {
        for (source, opening, offset) in [
            ("A<(B, C)>", "(", 2),
            ("A<[B]>", "[", 2),
            ("A<{B}>", "{", 2),
        ] {
            let tree = group(lex(source));
            let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
            let mut events = Vec::new();
            let mut recovery = Recovery::default();
            super::parse_type(&mut cursor, &mut events, &mut recovery).unwrap();
            let error = recovery.diagnostics[0];
            assert_eq!(
                error,
                ParseError {
                    expected: Expected::Item("type"),
                    span: Span {
                        start: offset,
                        end: offset + 1
                    },
                }
                .into()
            );
            assert_eq!(&source[error.span.range()], opening);
            nodes(&events, cursor.position());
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
        let tree = group(lex("A, B<C,>"));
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
