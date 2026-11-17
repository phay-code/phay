//! Primary and postfix expression recognition within one cursor scope.
//!
//! Literals and identifiers retain original tokens. Grouping, tuples,
//! collections, calls, and indices enter groups under one expression-only depth
//! budget. Postfix suffixes form a flat, left-to-right chain without recursive
//! descent per suffix or shifting already-emitted events.

use super::grammar::{
    Event, GrammarKind, Recovery, at_group, at_parentheses, parse_group, parse_group_items,
    parse_node, skip_to,
};
use super::{Cursor, Expected, ParseError};
use crate::token::{Delimiter, Token};

/// Parses one expression, including its leading but not trailing trivia.
/// Initial failure changes neither cursor nor events. Malformed string tokens
/// remain recognizable without repeating lexical checks. Group interiors recurse
/// under the expression budget without consuming recursive type depth.
pub(super) fn parse_expression(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !starts_expression(cursor) {
        return Err(cursor.error(Expected::Item("expression")));
    }
    parse_node(GrammarKind::Expression, cursor, events, |cursor, events| {
        let marker = events.len();
        let position = cursor.position();
        events.push(Event::Placeholder);
        parse_primary(cursor, events, recovery)?;
        let mut postfix = false;
        while starts_suffix(cursor) {
            if !postfix {
                events[marker] = Event::Start {
                    kind: GrammarKind::PostfixExpression,
                    position,
                };
                postfix = true;
            }
            if cursor.at(&Token::Dot) {
                parse_projection(cursor, events, recovery)?;
            } else {
                let kind = if at_parentheses(cursor) {
                    GrammarKind::CallSuffix
                } else {
                    GrammarKind::IndexSuffix
                };
                parse_group(
                    kind,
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
    })
}

/// Recognizes one already-selected primary, preserving original group structure.
fn parse_primary(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if at_parentheses(cursor) {
        return parse_parentheses(cursor, events, recovery);
    }
    if at_group(cursor, Delimiter::Bracket) {
        return parse_group(
            GrammarKind::CollectionExpression,
            cursor,
            events,
            recovery,
            parse_elements,
            starts_expression,
        );
    }
    let kind = match cursor.peek_token() {
        Some(Token::StringLiteral(_)) => GrammarKind::StringLiteralExpression,
        Some(Token::NumericLiteral(_)) => GrammarKind::NumericLiteralExpression,
        Some(Token::Identifier(_)) => GrammarKind::IdentifierExpression,
        _ => unreachable!("expression start must identify a supported primary"),
    };
    parse_node(kind, cursor, events, |cursor, _| {
        cursor.bump();
        Ok(())
    })
}

/// Suffix lookahead ignores trivia, including newlines. After a primary,
/// parentheses and brackets are operations rather than new primary expressions.
fn starts_suffix(cursor: &Cursor<'_>) -> bool {
    cursor.at(&Token::Dot) || at_parentheses(cursor) || at_group(cursor, Delimiter::Bracket)
}

/// A dot commits to projection. Missing names recover at identifiers or later
/// suffixes, leaving list separators and scope boundaries for their owners.
/// Names remain plain tokens rather than independently evaluated expressions.
fn parse_projection(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_node(
        GrammarKind::ProjectionSuffix,
        cursor,
        events,
        |cursor, events| {
            cursor.expect(&Token::Dot)?;
            if !matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
                recovery.report_once(cursor.error(Expected::Item("identifier")));
                skip_to(
                    cursor,
                    events,
                    |cursor| {
                        matches!(cursor.peek_token(), Some(Token::Identifier(_)))
                            || starts_suffix(cursor)
                            || matches!(
                                cursor.peek_token(),
                                Some(Token::Comma | Token::GreaterThan)
                            )
                    },
                    |_| false,
                );
            }
            if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
                cursor.bump();
            }
            Ok(())
        },
    )
}

/// Literals, identifiers, and parenthesis/bracket groups start primary expressions.
pub(super) fn starts_expression(cursor: &Cursor<'_>) -> bool {
    matches!(
        cursor.peek_token(),
        Some(Token::StringLiteral(_) | Token::NumericLiteral(_) | Token::Identifier(_))
    ) || at_parentheses(cursor)
        || at_group(cursor, Delimiter::Bracket)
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
    if recovery.expression_depth >= super::MAX_EXPRESSION_NESTING {
        return parse_group(
            GrammarKind::ParenthesizedExpression,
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
mod tests {
    use super::*;
    use crate::cst::{Cst, CstKind};
    use crate::diagnostic::DiagnosticKind;
    use crate::parser::tests::assert_parse_with;
    use crate::source::{CstId, Span};
    use crate::token::{Delimiter, NumericLiteral, Token};
    use crate::{group, lex};
    use proptest::prelude::*;

    /// Checks losslessness, independent expression recognition, and group metadata.
    fn checked(source: &str) -> Cst {
        let cst = assert_parse_with(source, crate::parse_expression);
        let grouped = group(lex(source));
        assert_eq!(cst.root(), grouped.root());
        let significant: Vec<_> = grouped
            .tokens()
            .iter()
            .filter(|token| !matches!(token, Token::Trivia(_)))
            .collect();
        let mut position = 0;
        let accepted = reference_expression(&significant, &mut position, 0)
            && position == significant.len()
            && grouped.diagnostics().is_empty();
        assert_eq!(cst.diagnostics().is_empty(), accepted, "{source:?}");
        for index in grouped.tokens().len()..grouped.source().span_count() {
            let id = grouped.source().id(index).unwrap();
            let original = grouped.node(id).unwrap();
            if matches!(original.kind(), CstKind::Group(_)) {
                let retained = cst.node(id).unwrap();
                assert_eq!(retained.opening_delimiter(), original.opening_delimiter());
                assert_eq!(retained.closing_delimiter(), original.closing_delimiter());
            }
        }
        cst
    }

    /// Independent bounded recognizer over flat tokens, without CST or recovery.
    /// Parentheses and brackets have the same acceptance rule at this layer;
    /// CST-shape tests separately distinguish grouping and tuples.
    fn reference_expression(tokens: &[&Token], position: &mut usize, depth: usize) -> bool {
        match tokens.get(*position) {
            Some(Token::StringLiteral(_) | Token::NumericLiteral(_) | Token::Identifier(_)) => {
                *position += 1;
            }
            Some(Token::OpenParen | Token::OpenBracket) => {
                if !reference_list(tokens, position, depth) {
                    return false;
                }
            }
            _ => return false,
        }
        loop {
            match tokens.get(*position) {
                Some(Token::Dot) => {
                    *position += 1;
                    if !matches!(tokens.get(*position), Some(Token::Identifier(_))) {
                        return false;
                    }
                    *position += 1;
                }
                Some(Token::OpenParen | Token::OpenBracket) => {
                    if !reference_list(tokens, position, depth) {
                        return false;
                    }
                }
                _ => return true,
            }
        }
    }

    fn reference_list(tokens: &[&Token], position: &mut usize, depth: usize) -> bool {
        let close = match tokens.get(*position) {
            Some(Token::OpenParen) => &Token::CloseParen,
            Some(Token::OpenBracket) => &Token::CloseBracket,
            _ => return false,
        };
        if depth == crate::MAX_EXPRESSION_NESTING {
            return false;
        }
        *position += 1;
        if tokens.get(*position) != Some(&close) {
            loop {
                if !reference_expression(tokens, position, depth + 1) {
                    return false;
                }
                if tokens.get(*position) != Some(&&Token::Comma) {
                    break;
                }
                *position += 1;
                if tokens.get(*position) == Some(&close) {
                    break;
                }
            }
        }
        if tokens.get(*position) != Some(&close) {
            return false;
        }
        *position += 1;
        true
    }

    fn child(cst: &Cst, parent: CstId, kind: CstKind) -> Option<CstId> {
        cst.node(parent)?
            .children()
            .iter()
            .copied()
            .find(|id| cst.node(*id).is_some_and(|node| node.kind() == kind))
    }

    /// Returns the expression, literal node, and original literal token.
    fn literal_ids(cst: &Cst) -> (CstId, CstId, CstId) {
        let expression = child(cst, cst.root(), CstKind::Expression).unwrap();
        let form = cst.node(expression).unwrap().children()[0];
        let literal = if cst.node(form).unwrap().kind() == CstKind::PostfixExpression {
            cst.node(form).unwrap().children()[0]
        } else {
            form
        };
        let token = *cst.node(literal).unwrap().children().last().unwrap();
        (expression, literal, token)
    }

    /// Spelling supplied by test recipes, not recovered from lexer output.
    fn spelling(token: &Token) -> &str {
        match token {
            Token::StringLiteral(text)
            | Token::NumericLiteral(
                NumericLiteral::Integer(text)
                | NumericLiteral::Decimal(text)
                | NumericLiteral::Rational(text),
            ) => text,
            _ => unreachable!("literal recipes only"),
        }
    }

    fn grammar_errors(cst: &Cst) -> Vec<(Expected, Span)> {
        cst.diagnostics()
            .iter()
            .filter_map(|error| match error.kind {
                DiagnosticKind::ExpectedSyntax { expected } => Some((expected, error.span)),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn postfix_chains_keep_a_flat_primary_and_source_ordered_suffixes() {
        let source = " /*lead*/ [foo, bar][0] /*call*/ (x).field[a, b,]()[] //tail\n";
        let cst = checked(source);
        assert!(cst.diagnostics().is_empty());
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
        assert_eq!(cst.source().span(chain), cst.source().span(expression));
        assert_eq!(cst.source().slice(chain), source.strip_suffix(" //tail\n"));
        let forms: Vec<_> = cst
            .node(chain)
            .unwrap()
            .children()
            .iter()
            .copied()
            .filter(|id| cst.node(*id).is_some())
            .collect();
        assert_eq!(
            forms
                .iter()
                .map(|id| cst.node(*id).unwrap().kind())
                .collect::<Vec<_>>(),
            [
                CstKind::CollectionExpression,
                CstKind::IndexSuffix,
                CstKind::CallSuffix,
                CstKind::ProjectionSuffix,
                CstKind::IndexSuffix,
                CstKind::CallSuffix,
                CstKind::IndexSuffix,
            ]
        );
        for (id, count, text) in [
            (forms[0], 2, "[foo, bar]"),
            (forms[1], 1, "[0]"),
            (forms[2], 1, "(x)"),
            (forms[4], 2, "[a, b,]"),
            (forms[5], 0, "()"),
            (forms[6], 0, "[]"),
        ] {
            assert_eq!(cst.source().slice(id), Some(text));
            let group = cst.node(id).unwrap().children()[0];
            assert_eq!(
                cst.node(group)
                    .unwrap()
                    .children()
                    .iter()
                    .filter(|id| cst
                        .node(**id)
                        .is_some_and(|node| node.kind() == CstKind::Expression))
                    .count(),
                count
            );
        }
        let projection = cst.node(forms[3]).unwrap();
        assert_eq!(projection.children().len(), 2);
        assert_eq!(cst.token(projection.children()[0]), Some(&Token::Dot));
        assert_eq!(
            cst.token(projection.children()[1]),
            Some(&Token::Identifier("field".into()))
        );
    }

    #[test]
    fn every_primary_can_receive_calls_indices_and_identifier_projections() {
        for primary in [
            "name", "42", "\"text\"", "()", "(name)", "(name,)", "[name]",
        ] {
            for suffix in [
                ".field",
                "(x, y,)",
                "[]",
                "[x, (y,z), [a,b],]",
                "().next[][i](a)[[b,c]]",
            ] {
                let source = format!("{primary}{suffix}");
                assert!(checked(&source).diagnostics().is_empty(), "{source:?}");
            }
        }
        for source in [
            "foo[a,b]",
            "foo[(a,b)]",
            "foo[[a,b]]",
            "foo[a][b]",
            "foo()",
            "foo(())",
            "foo((a,b))",
            "foo[]",
            "[1, \"blah\", foo()]",
            "foo\n/*gap*/.bar\n(x)\n[y]",
        ] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
        for source in ["foo.0", "foo.def", "foo[,]"] {
            assert!(!checked(source).diagnostics().is_empty(), "{source:?}");
        }
    }

    #[test]
    fn postfix_recovery_keeps_later_suffixes_elements_and_enclosing_delimiters() {
        for (source, focus) in [
            ("foo.", ""),
            ("foo.[a](b).next", "["),
            ("foo.0.bar", "0"),
            ("foo.def.bar", "def"),
        ] {
            let cst = checked(source);
            let errors = grammar_errors(&cst);
            assert_eq!(errors.len(), 1, "{source:?}");
            assert_eq!(errors[0].0, Expected::Item("identifier"));
            assert_eq!(&source[errors[0].1.range()], focus);
            let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
            child(&cst, expression, CstKind::PostfixExpression).unwrap();
        }
        let cst = checked("foo(, a,, b,)[, c,, d,].tail");
        assert_eq!(
            grammar_errors(&cst)
                .iter()
                .map(|(expected, _)| *expected)
                .collect::<Vec<_>>(),
            [Expected::Item("expression"); 4]
        );
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
        for kind in [CstKind::CallSuffix, CstKind::IndexSuffix] {
            let suffix = child(&cst, chain, kind).unwrap();
            let group = cst.node(suffix).unwrap().children()[0];
            assert_eq!(
                cst.node(group)
                    .unwrap()
                    .children()
                    .iter()
                    .filter(|id| cst
                        .node(**id)
                        .is_some_and(|node| node.kind() == CstKind::Expression))
                    .count(),
                2
            );
            assert!(cst.node(group).unwrap().closing_delimiter().is_some());
        }
        child(&cst, chain, CstKind::ProjectionSuffix).unwrap();
        let cst = checked("foo([a).next");
        assert_eq!(cst.diagnostics().len(), 1);
        assert!(matches!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::MissingClosingDelimiter {
                delimiter: Delimiter::Bracket,
                ..
            }
        ));
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
        assert_eq!(
            cst.source()
                .slice(child(&cst, chain, CstKind::ProjectionSuffix).unwrap()),
            Some(".next")
        );
        let cst = checked("[foo., next]");
        assert_eq!(grammar_errors(&cst).len(), 1);
        assert_eq!(grammar_errors(&cst)[0].0, Expected::Item("identifier"));
    }

    #[test]
    fn postfix_groups_share_expression_depth_but_flat_chains_do_not_accumulate_it() {
        let limit = crate::MAX_EXPRESSION_NESTING;
        for (open, close) in [("f(", ")"), ("f[", "]")] {
            for depth in [limit, limit + 1] {
                let source = format!("{}x{}", open.repeat(depth), close.repeat(depth));
                let cst = checked(&source);
                assert_eq!(cst.diagnostics().len(), usize::from(depth > limit));
                if depth > limit {
                    assert_eq!(
                        cst.diagnostics()[0].kind,
                        DiagnosticKind::ExpressionNestingLimitExceeded { limit }
                    );
                    assert_eq!(
                        cst.diagnostics()[0].span,
                        Span {
                            start: limit * open.len() + 1,
                            end: limit * open.len() + 2
                        }
                    );
                }
            }
        }
        let source = format!("f{}", "()[].field".repeat(4096));
        let cst = checked(&source);
        assert!(cst.diagnostics().is_empty());
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
        assert_eq!(cst.node(chain).unwrap().children().len(), 1 + 3 * 4096);
    }

    #[test]
    fn primary_forms_preserve_identifiers_grouping_tuples_and_collections() {
        for (text, kind, elements) in [
            ("unknown", CstKind::IdentifierExpression, 0),
            ("_name42", CstKind::IdentifierExpression, 0),
            ("(x)", CstKind::ParenthesizedExpression, 1),
            ("((x))", CstKind::ParenthesizedExpression, 1),
            ("()", CstKind::TupleExpression, 0),
            ("( /*empty*/ )", CstKind::TupleExpression, 0),
            ("(x,)", CstKind::TupleExpression, 1),
            ("(1, \"foo\", [bar, baz],)", CstKind::TupleExpression, 3),
            ("((x,),)", CstKind::TupleExpression, 1),
            ("((x,))", CstKind::ParenthesizedExpression, 1),
            ("[]", CstKind::CollectionExpression, 0),
            ("[x]", CstKind::CollectionExpression, 1),
            ("[x,]", CstKind::CollectionExpression, 1),
            ("[x, (), [y, y],]", CstKind::CollectionExpression, 3),
        ] {
            let source = format!(" /*lead*/ {text} //tail\n");
            let cst = checked(&source);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
            let form = child(&cst, expression, kind).unwrap();
            assert_eq!(
                cst.source().slice(expression),
                Some(format!(" /*lead*/ {text}").as_str())
            );
            if kind == CstKind::IdentifierExpression {
                assert_eq!(cst.source().slice(form), cst.source().slice(expression));
                assert_eq!(cst.node(form).unwrap().children().len(), 4);
            } else {
                let group = cst.node(form).unwrap().children()[0];
                assert_eq!(cst.source().slice(form), Some(text));
                assert_eq!(cst.source().span(form), cst.source().span(group));
                let items = cst
                    .node(group)
                    .unwrap()
                    .children()
                    .iter()
                    .filter(|id| {
                        cst.node(**id)
                            .is_some_and(|node| node.kind() == CstKind::Expression)
                    })
                    .count();
                assert_eq!(items, elements, "{text:?}");
            }
        }
    }

    #[test]
    fn primary_group_recovery_keeps_local_commas_closers_and_later_elements() {
        for (text, kind, count, expected) in [
            (
                "[,]",
                CstKind::CollectionExpression,
                0,
                Expected::Item("expression"),
            ),
            (
                "[x,,y]",
                CstKind::CollectionExpression,
                2,
                Expected::Item("expression"),
            ),
            (
                "[x y,z]",
                CstKind::CollectionExpression,
                3,
                Expected::Token(&Token::Comma),
            ),
            (
                "(,)",
                CstKind::TupleExpression,
                0,
                Expected::Item("expression"),
            ),
            (
                "(x,,y)",
                CstKind::TupleExpression,
                2,
                Expected::Item("expression"),
            ),
            (
                "(x y)",
                CstKind::ParenthesizedExpression,
                1,
                Expected::EndOfInput,
            ),
            (
                "[x, {value: 1}, y]",
                CstKind::CollectionExpression,
                2,
                Expected::Item("expression"),
            ),
        ] {
            let cst = checked(text);
            let errors = grammar_errors(&cst);
            assert_eq!(errors.len(), 1, "{text:?}");
            assert_eq!(errors[0].0, expected, "{text:?}");
            let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
            let form = child(&cst, expression, kind).unwrap();
            let group = cst.node(form).unwrap().children()[0];
            assert!(cst.node(group).unwrap().closing_delimiter().is_some());
            assert_eq!(
                cst.node(group)
                    .unwrap()
                    .children()
                    .iter()
                    .filter(|id| cst
                        .node(**id)
                        .is_some_and(|node| node.kind() == CstKind::Expression))
                    .count(),
                count
            );
        }
        for text in ["(", "[", "(x", "[x,", "([x)"] {
            let cst = checked(text);
            assert!(grammar_errors(&cst).is_empty(), "{text:?}");
            assert!(
                cst.diagnostics().iter().any(|error| matches!(
                    error.kind,
                    DiagnosticKind::MissingClosingDelimiter { .. }
                ))
            );
        }
    }

    #[test]
    fn expression_groups_have_an_independent_restored_nesting_budget() {
        let limit = crate::MAX_EXPRESSION_NESTING;
        for (open, close) in [("(", ")"), ("[", "]")] {
            for depth in [limit, limit + 1, 4096] {
                let source = format!("{}x{}", open.repeat(depth), close.repeat(depth));
                let cst = checked(&source);
                assert_eq!(cst.diagnostics().len(), usize::from(depth > limit));
                if depth > limit {
                    assert_eq!(
                        cst.diagnostics()[0].kind,
                        DiagnosticKind::ExpressionNestingLimitExceeded { limit }
                    );
                    assert_eq!(
                        cst.diagnostics()[0].span,
                        Span {
                            start: limit,
                            end: limit + 1
                        }
                    );
                }
            }
        }
        let nested = format!("{}x{}", "[".repeat(limit - 1), "]".repeat(limit - 1));
        let cst = checked(&format!("[{nested}, {nested}, y]"));
        assert!(cst.diagnostics().is_empty());
        let source = format!("[{}x{}, y]", "[".repeat(limit), "]".repeat(limit));
        let cst = checked(&source);
        assert_eq!(cst.diagnostics().len(), 1);
        assert!(
            cst.tree(cst.root())
                .unwrap()
                .to_string()
                .contains("Identifier \"y\"")
        );

        let cst = group(lex("(x)"));
        let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
        let mut events = Vec::new();
        let mut recovery = Recovery {
            depth: crate::MAX_TYPE_NESTING,
            ..Recovery::default()
        };
        parse_expression(&mut cursor, &mut events, &mut recovery).unwrap();
        assert!(recovery.diagnostics.is_empty());
        assert_eq!(recovery.depth, crate::MAX_TYPE_NESTING);
        assert_eq!(recovery.expression_depth, 0);
    }

    /// Checks exact payloads and byte spans independently of numeric conversion.
    fn assert_literal(cst: &Cst, expected: &Token, leading: &str, trailing: &str) {
        let (expression, literal, token) = literal_ids(cst);
        let text = spelling(expected);
        assert_eq!(cst.token(token), Some(expected));
        assert_eq!(
            cst.node(literal).unwrap().kind(),
            if matches!(expected, Token::StringLiteral(_)) {
                CstKind::StringLiteralExpression
            } else {
                CstKind::NumericLiteralExpression
            }
        );
        assert_eq!(
            cst.source().span(token),
            Some(Span {
                start: leading.len(),
                end: leading.len() + text.len(),
            })
        );
        assert_eq!(cst.source().slice(token), Some(text));
        assert_eq!(
            cst.source().slice(expression),
            Some(format!("{leading}{text}").as_str())
        );
        assert_eq!(cst.source().span(expression), cst.source().span(literal));
        let root = cst.node(cst.root()).unwrap();
        assert_eq!(root.children()[0], expression);
        let suffix: String = root.children()[1..]
            .iter()
            .map(|id| {
                assert!(matches!(cst.token(*id), Some(Token::Trivia(_))));
                cst.source().slice(*id).unwrap()
            })
            .collect();
        assert_eq!(suffix, trailing);
    }

    #[test]
    fn numeric_expression_variants_preserve_zeros_signs_and_unbounded_spellings() {
        for (texts, make) in [
            (
                &["0", "-0", "000", "-0042", "123456789012345678901234567890"][..],
                NumericLiteral::Integer as fn(String) -> NumericLiteral,
            ),
            (
                &[
                    "0.0",
                    "-0.0",
                    "001.0200",
                    "-000.000",
                    "12345678901234567890.0000000001",
                ],
                NumericLiteral::Decimal,
            ),
            (
                &[
                    "0/0",
                    "1/0",
                    "-0/00",
                    "002/004",
                    "-123/456",
                    "99999999999999999999/000",
                ],
                NumericLiteral::Rational,
            ),
        ] {
            for text in texts {
                let expected = Token::NumericLiteral(make((*text).into()));
                let source = format!(" /*é🦀*/ {text} //tail\r\n");
                let cst = checked(&source);
                assert!(cst.diagnostics().is_empty(), "{source:?}");
                assert_literal(&cst, &expected, " /*é🦀*/ ", " //tail\r\n");
            }
        }
        let digits = "9".repeat(4096);
        for expected in [
            Token::NumericLiteral(NumericLiteral::Integer(digits.clone())),
            Token::NumericLiteral(NumericLiteral::Decimal(format!("-{digits}.{digits}"))),
            Token::NumericLiteral(NumericLiteral::Rational(format!("{digits}/0"))),
        ] {
            let cst = checked(spelling(&expected));
            assert!(cst.diagnostics().is_empty());
            assert_literal(&cst, &expected, "", "");
        }
    }

    #[test]
    fn string_expression_spelling_is_not_decoded_or_parsed_as_delimiters() {
        for text in [
            r#""""#,
            r#""\"\\\n\r\t\0""#,
            "\"é🦀\0\t[]{}()<>\"",
            r#""// /*nested*/ [ { ( -> | & 1/0""#,
        ] {
            for (leading, trailing) in [
                ("", ""),
                ("/*outer /*inner*/ */\r\n", "/*tail*/"),
                ("//lead\r\n \t", " //tail\n"),
            ] {
                let cst = checked(&format!("{leading}{text}{trailing}"));
                assert!(cst.diagnostics().is_empty());
                assert_literal(&cst, &Token::StringLiteral(text.into()), leading, trailing);
                assert!(!cst.tree(cst.root()).unwrap().to_string().contains("Group("));
            }
        }
    }

    #[test]
    fn unsupported_numeric_spellings_diagnose_the_first_unconsumed_or_invalid_token() {
        for (source, expected, focus, retained) in [
            ("1e3", Expected::EndOfInput, "e3", "1"),
            ("0x10", Expected::EndOfInput, "x10", "0"),
            ("1_000", Expected::EndOfInput, "_000", "1"),
            ("1.", Expected::Item("identifier"), "", "1"),
            ("1/", Expected::EndOfInput, "/", "1"),
            ("1 / 2", Expected::EndOfInput, "/", "1"),
            ("1/-2", Expected::EndOfInput, "/", "1"),
            ("1.0/2", Expected::EndOfInput, "/", "1.0"),
            ("1/2.0", Expected::Item("identifier"), "0", "1/2"),
            ("- 1", Expected::Item("expression"), "-", "1"),
            ("-/*gap*/1", Expected::Item("expression"), "-", "1"),
            ("--1", Expected::Item("expression"), "-", "-1"),
            ("+1", Expected::Item("expression"), "+", "1"),
            (".5", Expected::Item("expression"), ".", "5"),
        ] {
            let cst = checked(source);
            let errors = grammar_errors(&cst);
            assert_eq!(errors.len(), 1, "{source:?}");
            assert_eq!(errors[0].0, expected, "{source:?}");
            assert_eq!(&source[errors[0].1.range()], focus, "{source:?}");
            let (_, _, token) = literal_ids(&cst);
            assert_eq!(cst.source().slice(token), Some(retained), "{source:?}");
        }
        for source in [
            "1//comment",
            "1/*comment*/",
            "-1/2//comment",
            "1/**///comment",
        ] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
    }

    #[test]
    fn extra_input_is_one_error_region_and_does_not_create_a_second_expression() {
        for (first, suffix, focus) in [
            ("42", "43", "43"),
            ("\"a\"", "\"b\"", "\"b\""),
            ("1.0", "\nlet next = 2", "let"),
            ("42", "{x: 3}", "{"),
            ("42", "-> 3", "->"),
            ("42", "::<3>", "::"),
        ] {
            let source = format!("{first} /*gap*/ {suffix} //tail\n");
            let cst = checked(&source);
            let errors = grammar_errors(&cst);
            assert_eq!(errors.len(), 1, "{source:?}");
            assert_eq!(errors[0].0, Expected::EndOfInput);
            assert_eq!(&source[errors[0].1.range()], focus);
            let (expression, _, token) = literal_ids(&cst);
            assert_eq!(cst.source().slice(token), Some(first));
            let error = child(&cst, cst.root(), CstKind::Error).unwrap();
            assert_eq!(
                cst.source().slice(error),
                Some(format!(" /*gap*/ {suffix} //tail\n").as_str())
            );
            assert_eq!(
                cst.node(cst.root()).unwrap().children(),
                &[expression, error]
            );
        }
    }

    #[test]
    fn initial_recovery_skips_group_interiors_and_nested_angle_text() {
        for (source, skipped, retained) in [
            (
                "{name: (1, 2), value: [3]} 5",
                "{name: (1, 2), value: [3]}",
                Some("5"),
            ),
            ("<1, <2>> -3.0", "<1, <2>>", Some("-3.0")),
            ("{x: <1} \"ok\"", "{x: <1}", Some("\"ok\"")),
            ("def = \"value\"", "def =", Some("\"value\"")),
            ("{x: (1, 2)}", "{x: (1, 2)}", None),
            ("<1, 2 3", "<1, 2 3", None),
        ] {
            let cst = checked(source);
            let errors = grammar_errors(&cst);
            assert_eq!(errors.len(), 1, "{source:?}");
            assert_eq!(errors[0].0, Expected::Item("expression"));
            assert_eq!(errors[0].1.start, 0);
            let error = child(&cst, cst.root(), CstKind::Error).unwrap();
            assert_eq!(cst.source().slice(error), Some(skipped));
            if let Some(retained) = retained {
                let (_, _, token) = literal_ids(&cst);
                assert_eq!(cst.source().slice(token), Some(retained));
            } else {
                assert!(child(&cst, cst.root(), CstKind::Expression).is_none());
            }
        }
    }

    #[test]
    fn physical_line_endings_end_malformed_strings_without_consuming_following_literals() {
        for ending in ["\n", "\r", "\r\n"] {
            for text in ["\"é", "\"é\\"] {
                let source = format!("{text}{ending}42");
                let cst = checked(&source);
                let errors = cst.diagnostics();
                assert_eq!(errors.len(), 2);
                assert_eq!(
                    errors[0].kind,
                    DiagnosticKind::UnterminatedString {
                        opening: Span { start: 0, end: 1 }
                    }
                );
                assert_eq!(
                    errors[0].span,
                    Span {
                        start: text.len(),
                        end: text.len()
                    }
                );
                assert_eq!(
                    errors[1].kind,
                    DiagnosticKind::ExpectedSyntax {
                        expected: Expected::EndOfInput
                    }
                );
                assert_eq!(
                    errors[1].span,
                    Span {
                        start: text.len() + ending.len(),
                        end: source.len()
                    }
                );
                let (_, _, token) = literal_ids(&cst);
                assert_eq!(cst.token(token), Some(&Token::StringLiteral(text.into())));
                let error = child(&cst, cst.root(), CstKind::Error).unwrap();
                assert_eq!(
                    cst.source().slice(error),
                    Some(format!("{ending}42").as_str())
                );
            }
        }
        let source = r#""é\🦀\q""#;
        let cst = checked(source);
        assert_eq!(cst.diagnostics().len(), 2);
        for (error, character, escape) in [
            (cst.diagnostics()[0], '🦀', "\\🦀"),
            (cst.diagnostics()[1], 'q', "\\q"),
        ] {
            assert_eq!(error.kind, DiagnosticKind::UnsupportedEscape { character });
            assert_eq!(&source[error.span.range()], escape);
        }
        assert!(grammar_errors(&cst).is_empty());
    }

    #[test]
    fn expression_diagnostics_merge_lexical_grouping_and_grammar_ties_in_stage_order() {
        let source = "@ 1 )";
        let cst = checked(source);
        let errors = cst.diagnostics();
        assert_eq!(errors.len(), 4);
        assert_eq!(
            errors[0].kind,
            DiagnosticKind::UnrecognizedCharacter { character: '@' }
        );
        assert_eq!(
            errors[1].kind,
            DiagnosticKind::ExpectedSyntax {
                expected: Expected::Item("expression")
            }
        );
        assert_eq!(errors[0].span, errors[1].span);
        assert_eq!(
            errors[2].kind,
            DiagnosticKind::UnexpectedClosingDelimiter {
                delimiter: Delimiter::Parenthesis
            }
        );
        assert_eq!(
            errors[3].kind,
            DiagnosticKind::ExpectedSyntax {
                expected: Expected::EndOfInput
            }
        );
        assert_eq!(errors[2].span, errors[3].span);
        assert_eq!(&source[errors[3].span.range()], ")");

        let cst = checked("/*");
        assert_eq!(cst.diagnostics().len(), 2);
        assert!(matches!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::UnterminatedBlockComment { .. }
        ));
        assert_eq!(
            cst.diagnostics()[1].kind,
            DiagnosticKind::ExpectedSyntax {
                expected: Expected::Item("expression")
            }
        );
        assert_eq!(cst.diagnostics()[0].span, cst.diagnostics()[1].span);
    }

    #[test]
    fn literal_recognition_leaves_punctuation_and_existing_recovery_state_untouched() {
        for text in ["\"é\"", "-42", "001.0200", "-1/0", "\"bad\\q\""] {
            for suffix in [", next", "> next", "| next", "& next", "-> next", "= next"] {
                let source = format!(" /*lead*/ {text} /*gap*/ {suffix}");
                let cst = group(lex(&source));
                let before = cst.tree(cst.root()).unwrap().to_string();
                let spans = cst.source().span_count();
                let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
                let mut events = vec![Event::Placeholder];
                let mut recovery = Recovery {
                    depth: crate::MAX_TYPE_NESTING,
                    ..Recovery::default()
                };
                let seed = cursor.error(Expected::Item("earlier error"));
                recovery.report(seed);
                let diagnostics = recovery.diagnostics.clone();
                assert!(starts_expression(&cursor));
                parse_expression(&mut cursor, &mut events, &mut recovery).unwrap();
                assert_eq!(events[0], Event::Placeholder);
                assert_eq!(events.len(), 6);
                assert_eq!(recovery.depth, crate::MAX_TYPE_NESTING);
                assert_eq!(recovery.diagnostics, diagnostics);
                let consumed: String = cursor
                    .consumed_from(0)
                    .iter()
                    .map(|id| cst.source().slice(*id).unwrap())
                    .collect();
                assert_eq!(consumed, format!(" /*lead*/ {text}"));
                let remaining: String = cursor
                    .remaining()
                    .iter()
                    .map(|id| cst.source().slice(*id).unwrap())
                    .collect();
                assert_eq!(remaining, format!(" /*gap*/ {suffix}"));
                assert_eq!(cst.source().span_count(), spans);
                assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);
            }
        }
    }

    #[test]
    fn scalar_literals_get_expression_and_literal_nodes_with_leading_trivia() {
        for (literal, kind) in [
            ("\"ok\"", CstKind::StringLiteralExpression),
            ("42", CstKind::NumericLiteralExpression),
            ("-001.0200", CstKind::NumericLiteralExpression),
            ("-123/000", CstKind::NumericLiteralExpression),
        ] {
            let source = format!(" /*lead*/ {literal} //tail\n");
            let cst = checked(&source);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            let expression = cst.node(cst.root()).unwrap().children()[0];
            let node = cst.node(expression).unwrap();
            assert_eq!(node.kind(), CstKind::Expression);
            assert_eq!(node.children().len(), 1);
            let value = node.children()[0];
            assert_eq!(cst.node(value).unwrap().kind(), kind);
            assert_eq!(
                cst.source().slice(expression),
                Some(format!(" /*lead*/ {literal}").as_str())
            );
            assert_eq!(cst.source().span(expression), cst.source().span(value));
        }
        let cst = checked(" /*lead*/ 42 //tail\n");
        let rendered = cst.tree(cst.root()).unwrap().to_string();
        assert!(rendered.starts_with("Root\n  Expression\n    NumericLiteralExpression\n"));
    }

    #[test]
    fn empty_or_trivia_only_input_reports_missing_expression_without_a_node() {
        for source in [
            "",
            " \t\r\n",
            "// comment",
            "/*é🦀*/",
            " /*outer /*inner*/ */ \n",
            "/* unterminated",
            " \n /* outer /* inner",
        ] {
            let cst = checked(source);
            assert_eq!(
                cst.diagnostics().last().unwrap().to_string(),
                "expected expression"
            );
            assert_eq!(
                cst.diagnostics().last().unwrap().span,
                Span {
                    start: source.len(),
                    end: source.len()
                }
            );
            assert!(!cst.node(cst.root()).unwrap().children().iter().any(|id| {
                cst.node(*id)
                    .is_some_and(|node| node.kind() == CstKind::Expression)
            }));
        }
    }

    #[test]
    fn malformed_strings_keep_their_literal_shape_and_lexical_diagnostics() {
        for source in ["\"bad\\q\"", "\"unterminated", "\"dangling\\"] {
            let cst = checked(source);
            assert!(!cst.diagnostics().is_empty(), "{source:?}");
            assert!(!cst.diagnostics().iter().any(|diagnostic| matches!(
                diagnostic.kind,
                DiagnosticKind::ExpectedSyntax { .. }
                    | DiagnosticKind::TypeNestingLimitExceeded { .. }
                    | DiagnosticKind::ExpressionNestingLimitExceeded { .. }
            )));
            let expression = cst.node(cst.root()).unwrap().children()[0];
            let literal = cst.node(expression).unwrap().children()[0];
            assert_eq!(
                cst.node(literal).unwrap().kind(),
                CstKind::StringLiteralExpression
            );
        }
    }

    #[test]
    fn unsupported_or_extra_input_is_diagnosed_not_wrapped_as_opaque_expressions() {
        for source in [
            "foo.0",
            "(,)",
            "[,]",
            "{x: 42}",
            "| = ->",
            "@",
            "([)]",
            "42 43",
            "1 / 2",
            "def first = x\nlet second = y",
            "x\n\ntype Alias = A",
            "let =\ndef :\nlet third =",
        ] {
            assert!(!checked(source).diagnostics().is_empty(), "{source:?}");
        }
    }

    #[test]
    fn recognition_from_a_header_position_consumes_one_literal_only() {
        let cst = group(lex("name = /*lead*/ 42 //tail\n"));
        let before = cst.tree(cst.root()).unwrap().to_string();
        let spans = cst.source().span_count();
        let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
        cursor.bump();
        cursor.expect(&Token::Equals).unwrap();
        let start = cursor.position();
        let mut events = Vec::new();
        let mut recovery = Recovery::default();
        parse_expression(&mut cursor, &mut events, &mut recovery).unwrap();
        assert_eq!(cursor.remaining().len(), 3);
        assert!(matches!(events.as_slice(), [
            Event::Start { kind: GrammarKind::Expression, position },
            Event::Placeholder,
            Event::Start { kind: GrammarKind::NumericLiteralExpression, position: literal },
            Event::Finish { position: literal_end },
            Event::Finish { position: end },
        ] if *position == start && *literal == start
            && *literal_end == cursor.position() && *end == cursor.position()));
        assert!(recovery.diagnostics.is_empty());
        assert_eq!(recovery.depth, 0);
        assert_eq!(cst.source().span_count(), spans);
        assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);

        let cst = group(lex("( /*lead*/ \"ok\", 42 /*tail*/ ) = outside"));
        let group = cst.node(cst.root()).unwrap().children()[0];
        let mut cursor = Cursor::new(&cst, group).unwrap();
        let mut events = Vec::new();
        parse_expression(&mut cursor, &mut events, &mut recovery).unwrap();
        assert!(cursor.at(&Token::Comma));
        let text: String = cursor
            .consumed_from(0)
            .iter()
            .map(|id| cst.source().slice(*id).unwrap())
            .collect();
        assert_eq!(text, " /*lead*/ \"ok\"");
        assert_eq!(
            cst.token(cst.node(group).unwrap().closing_delimiter().unwrap()),
            Some(&Token::CloseParen)
        );
        assert!(recovery.diagnostics.is_empty());
        assert_eq!(recovery.depth, 0);
    }

    #[test]
    fn initial_failure_leaves_cursor_events_and_recovery_unchanged() {
        for source in [
            "",
            " /*only trivia*/ ",
            "name = //missing",
            "def",
            "{value: 42}",
            "@",
        ] {
            let cst = group(lex(source));
            let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
            if source.starts_with("name") {
                cursor.bump();
                cursor.expect(&Token::Equals).unwrap();
            }
            let start = cursor.position();
            let error = cursor.error(Expected::Item("expression"));
            let mut events = vec![Event::Placeholder];
            let mut recovery = Recovery::default();
            assert!(!starts_expression(&cursor));
            assert_eq!(
                parse_expression(&mut cursor, &mut events, &mut recovery),
                Err(error)
            );
            assert_eq!(cursor.position(), start);
            assert_eq!(events, [Event::Placeholder]);
            assert!(recovery.diagnostics.is_empty());
            assert_eq!(recovery.depth, 0);
        }
    }

    #[test]
    fn unsupported_wide_and_deep_input_is_retained_without_type_recursion() {
        checked(&"x ".repeat(4096));
        for source in [
            format!("{}x{}", "([".repeat(4096), "])".repeat(4096)),
            format!("{}1{} 42", "([".repeat(4096), "])".repeat(4096)),
            format!("{}x", "([".repeat(4096)),
            format!("{}A{}", "Box<".repeat(4096), ">".repeat(4096)),
        ] {
            checked(&source);
        }
    }

    #[test]
    fn all_utf8_truncations_preserve_expression_input() {
        for source in [
            " /*é🦀*/ \"é\\\"🦀\\\\\\n\\0\" //tail\r\n",
            " /*é*/ -000123.004500 //tail\n",
            " /*é*/ -000123/000 //tail\n",
            "\"é\\🦀\\q\"\r\n42",
            " /*é🦀*/ f([x], {value: \"é\\q\"}) //tail\n",
            "x /*outer /*inner*/ tail*/\nlet next = -1/0",
        ] {
            for end in 0..=source.len() {
                if source.is_char_boundary(end) {
                    checked(&source[..end]);
                }
            }
        }
    }

    /// Generates expected tokens directly from spelling recipes, not the lexer.
    fn scalar_literals() -> impl Strategy<Value = Token> {
        prop_oneof![
            "-?[0-9]{1,40}".prop_map(|text| Token::NumericLiteral(NumericLiteral::Integer(text))),
            ("-?[0-9]{1,40}", "[0-9]{1,40}").prop_map(|(whole, fraction)| Token::NumericLiteral(
                NumericLiteral::Decimal(format!("{whole}.{fraction}"))
            )),
            ("-?[0-9]{1,40}", "[0-9]{1,40}").prop_map(|(numerator, denominator)| {
                Token::NumericLiteral(NumericLiteral::Rational(format!(
                    "{numerator}/{denominator}"
                )))
            }),
            prop::collection::vec(
                prop::sample::select(vec![
                    "a",
                    " ",
                    "é",
                    "🦀",
                    "\\\"",
                    "\\\\",
                    "\\n",
                    "\\r",
                    "\\t",
                    "\\0",
                    "[{()}]",
                    "//",
                    "/*",
                    "*/",
                    "| & -> 1/0",
                ]),
                0..30
            )
            .prop_map(|parts| Token::StringLiteral(format!("\"{}\"", parts.concat()))),
        ]
    }

    proptest! {
        #[test]
        fn generated_scalar_recipes_preserve_expected_tokens_and_trivia(
            expected in scalar_literals(),
            leading in prop::sample::select(vec!["", " /*é🦀*/ ", "//lead\r\n", "/*outer /*inner*/ */"]),
            trailing in prop::sample::select(vec!["", " //tail\r\n", "/*tail*/", "\t\n"]),
        ) {
            let source = format!("{leading}{}{trailing}", spelling(&expected));
            let cst = checked(&source);
            prop_assert!(cst.diagnostics().is_empty());
            assert_literal(&cst, &expected, leading, trailing);
        }

        #[test]
        fn generated_literal_pairs_retain_only_the_first_expression(
            first in scalar_literals(),
            second in scalar_literals(),
        ) {
            let first_text = spelling(&first);
            let second_text = spelling(&second);
            let source = format!("{first_text} /*gap*/ {second_text} //tail\n");
            let cst = checked(&source);
            let errors = grammar_errors(&cst);
            prop_assert_eq!(errors, vec![(Expected::EndOfInput, Span {
                start: first_text.len() + " /*gap*/ ".len(),
                end: first_text.len() + " /*gap*/ ".len() + second_text.len(),
            })]);
            let (_, _, token) = literal_ids(&cst);
            prop_assert_eq!(cst.token(token), Some(&first));
            let error = child(&cst, cst.root(), CstKind::Error).unwrap();
            let expected = format!(" /*gap*/ {second_text} //tail\n");
            prop_assert_eq!(cst.source().slice(error), Some(expected.as_str()));
        }

        #[test]
        fn arbitrary_utf8_input_retains_source_and_grouping(
            characters in prop::collection::vec(any::<char>(), 0..100),
        ) {
            checked(&characters.into_iter().collect::<String>());
        }

        #[test]
        fn generated_token_streams_retain_all_source(
            parts in prop::collection::vec(prop::sample::select(vec![
                "A", "T", "<", ">", ",", "type", "def", "let", "=", "->", "|", "&",
                "::", ":", "..", "(", ")", "[", "]", "{", "}", "/*é*/", "//tail\n",
                "/*unterminated", "@", "\"ok\"", "\"bad\\q\"", "-1/0",
                "0", "-42", "001.0200", "-0/0", "1e3", "1 / 2", "\"unterminated\n",
                ".",
            ]), 0..100),
        ) {
            checked(&parts.join(" "));
        }
    }
}
