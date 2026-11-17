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
    use crate::source::Span;
    use crate::token::Token;
    use crate::{group, lex};
    use proptest::prelude::*;

    /// Checks losslessness and that expression parsing never enters fixed groups.
    fn checked(source: &str) -> Cst {
        let cst = assert_parse_with(source, crate::parse_expression);
        let grouped = group(lex(source));
        assert_eq!(cst.root(), grouped.root());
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
            format!("{}x", "([".repeat(4096)),
            format!("{}A{}", "Box<".repeat(4096), ">".repeat(4096)),
        ] {
            checked(&source);
        }
    }

    #[test]
    fn all_utf8_truncations_preserve_expression_input() {
        for source in [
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

    proptest! {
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
            ]), 0..100),
        ) {
            checked(&parts.join(" "));
        }
    }
}
