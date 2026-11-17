//! Scalar-literal expression recognition within one cursor scope.
//!
//! String and numeric atoms retain their original tokens beneath expression
//! wrappers. Rules consume one prefix without entering groups; enclosing callers
//! diagnose unsupported or extra input and retain it through shared recovery.

use super::grammar::{Event, GrammarKind, Recovery, parse_node};
use super::{Cursor, Expected, ParseError};
use crate::token::Token;

/// Parses one literal expression, including its leading but not trailing trivia.
/// Initial failure changes neither cursor nor events. Malformed string tokens
/// remain recognizable without repeating lexical checks. No decoding, numeric
/// conversion, nested scopes, or recursive type depth belongs to this rule.
pub(super) fn parse_expression(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    _recovery: &mut Recovery,
) -> Result<(), ParseError> {
    let kind = match cursor.peek_token() {
        Some(Token::StringLiteral(_)) => GrammarKind::StringLiteralExpression,
        Some(Token::NumericLiteral(_)) => GrammarKind::NumericLiteralExpression,
        _ => return Err(cursor.error(Expected::Item("expression"))),
    };
    parse_node(GrammarKind::Expression, cursor, events, |cursor, events| {
        parse_node(kind, cursor, events, |cursor, _| {
            cursor.bump();
            Ok(())
        })
    })
}

/// Only string and numeric tokens start the supported expression grammar.
pub(super) fn starts_expression(cursor: &Cursor<'_>) -> bool {
    matches!(
        cursor.peek_token(),
        Some(Token::StringLiteral(_) | Token::NumericLiteral(_))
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

    /// Checks losslessness, single-literal acceptance, and unchanged fixed groups.
    fn checked(source: &str) -> Cst {
        let cst = assert_parse_with(source, crate::parse_expression);
        let grouped = group(lex(source));
        assert_eq!(cst.root(), grouped.root());
        // Independent acceptance oracle: the entire significant token stream
        // must consist of exactly one literal, with no lexical/grouping errors.
        let mut significant = grouped
            .tokens()
            .iter()
            .filter(|token| !matches!(token, Token::Trivia(_)));
        let accepted = matches!(
            significant.next(),
            Some(Token::StringLiteral(_) | Token::NumericLiteral(_))
        ) && significant.next().is_none()
            && grouped.diagnostics().is_empty();
        assert_eq!(cst.diagnostics().is_empty(), accepted, "{source:?}");
        for index in grouped.tokens().len()..grouped.source().span_count() {
            let id = grouped.source().id(index).unwrap();
            let original = grouped.node(id).unwrap();
            if matches!(original.kind(), CstKind::Group(_)) {
                let retained = cst.node(id).unwrap();
                assert_eq!(retained.children(), original.children());
                assert_eq!(retained.opening_delimiter(), original.opening_delimiter());
                assert_eq!(retained.closing_delimiter(), original.closing_delimiter());
            }
        }
        cst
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
        let literal = cst.node(expression).unwrap().children()[0];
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
            ("1.", Expected::EndOfInput, ".", "1"),
            ("1/", Expected::EndOfInput, "/", "1"),
            ("1 / 2", Expected::EndOfInput, "/", "1"),
            ("1/-2", Expected::EndOfInput, "/", "1"),
            ("1.0/2", Expected::EndOfInput, "/", "1.0"),
            ("1/2.0", Expected::EndOfInput, ".", "1/2"),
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
            ("1/2", "[3, 4]", "["),
            ("42", "(3)", "("),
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
                "name (1, 2) [3] {x: 4} 5",
                "name (1, 2) [3] {x: 4}",
                Some("5"),
            ),
            ("<1, <2>> -3.0", "<1, <2>>", Some("-3.0")),
            ("(<1) \"ok\"", "(<1)", Some("\"ok\"")),
            ("type Tag = \"value\"", "type Tag =", Some("\"value\"")),
            ("[(1, 2)]", "[(1, 2)]", None),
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
            for suffix in [
                ", next", "> next", "| next", "& next", "-> next", "= next", "[42]",
            ] {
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
                assert_eq!(events.len(), 5);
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
            "value",
            "f(x)",
            "(42)",
            "[]",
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
            "value",
            "(42)",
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
            ]), 0..100),
        ) {
            checked(&parts.join(" "));
        }
    }
}
