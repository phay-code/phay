//! Opaque expression stub over the remainder of one cursor scope.
//!
//! This rule checks only for significant input. It neither validates expression
//! grammar nor separates declarations; existing delimiter groups stay untouched.

use super::grammar::{Event, GrammarKind, Recovery, parse_node};
use super::{Cursor, Expected, ParseError};

/// Wraps all remaining raw children, including leading and trailing trivia.
/// Empty/trivia-only input fails without consumption or events. Any other token
/// or fixed group commits, including invalid tokens and incomplete groups.
/// No nested scopes are entered, diagnostics emitted, or type depth consumed.
pub(super) fn parse_expression(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    _recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !starts_expression(cursor) {
        return Err(cursor.error(Expected::Item("expression")));
    }
    parse_node(
        GrammarKind::Expression,
        cursor,
        events,
        |cursor, _events| {
            cursor.position += cursor.remaining().len();
            Ok(())
        },
    )
}

/// Any non-trivia token or fixed group suffices for the opaque stub.
pub(super) fn starts_expression(cursor: &Cursor<'_>) -> bool {
    cursor.peek().is_some()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cst::{Cst, CstKind};
    use crate::diagnostic::{Diagnostic, DiagnosticKind};
    use crate::parser::tests::assert_parse_with;
    use crate::source::Span;
    use crate::token::Token;
    use crate::{group, lex};
    use proptest::prelude::*;

    /// Checks losslessness and the exact opaque wrapper against grouping alone.
    fn checked(source: &str) -> Cst {
        let cst = assert_parse_with(source, crate::parse_expression);
        let grouped = group(lex(source));
        let significant = grouped
            .tokens()
            .iter()
            .any(|token| !matches!(token, Token::Trivia(_)));
        assert_eq!(cst.root(), grouped.root());
        assert_eq!(
            cst.source().span_count(),
            grouped.source().span_count() + usize::from(significant)
        );
        let root = cst.node(cst.root()).unwrap();
        if significant {
            assert_eq!(root.children().len(), 1);
            let id = root.children()[0];
            let expression = cst.node(id).unwrap();
            assert_eq!(expression.kind(), CstKind::Expression);
            assert_eq!(
                expression.children(),
                grouped.node(grouped.root()).unwrap().children()
            );
            assert_eq!(cst.source().slice(id), Some(source));
            assert_eq!(expression.opening_delimiter(), None);
            assert_eq!(expression.closing_delimiter(), None);
            assert_eq!(cst.diagnostics(), grouped.diagnostics());
        } else {
            assert_eq!(
                root.children(),
                grouped.node(grouped.root()).unwrap().children()
            );
            let mut expected = grouped.diagnostics().to_vec();
            expected.push(Diagnostic {
                kind: DiagnosticKind::ExpectedSyntax {
                    expected: Expected::Item("expression"),
                },
                span: Span {
                    start: source.len(),
                    end: source.len(),
                },
            });
            assert_eq!(cst.diagnostics(), expected);
        }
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
    fn significant_input_gets_one_opaque_node_with_all_surrounding_trivia() {
        for source in [
            "x",
            "42",
            "\"ok\"",
            "()",
            "( /*empty*/ )",
            "[]",
            "{x: A, ..}",
            " /*lead*/ f(x, [y], {z: 1}) //tail\n",
            "<T> (T) -> T",
            "A B",
            "->",
            "| & , = >",
            "def",
            "let",
            "type",
        ] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
        let cst = checked(" /*lead*/ (x) //tail\n");
        let rendered = cst.tree(cst.root()).unwrap().to_string();
        assert!(rendered.starts_with("Root\n  Expression\n"));
        assert!(rendered.contains("Group(Parenthesis)"));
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
        }
    }

    #[test]
    fn malformed_input_keeps_lexical_and_grouping_diagnostics_without_grammar_errors() {
        for source in [
            "@",
            "é🦀",
            ")",
            "([)]",
            "(x",
            "\"bad\\q\"",
            "\"unterminated",
            "x /*unterminated",
            "( /*unterminated",
            ") @ (",
        ] {
            let cst = checked(source);
            assert!(!cst.diagnostics().is_empty(), "{source:?}");
            assert!(!cst.diagnostics().iter().any(|diagnostic| matches!(
                diagnostic.kind,
                DiagnosticKind::ExpectedSyntax { .. }
                    | DiagnosticKind::TypeNestingLimitExceeded { .. }
            )));
        }
    }

    #[test]
    fn declaration_looking_input_is_not_separated_or_validated() {
        for source in [
            "def first = x\nlet second = y",
            "x\n\ntype Alias = A",
            "let =\ndef :\nlet third =",
        ] {
            assert!(checked(source).diagnostics().is_empty());
        }
    }

    #[test]
    fn recognition_from_a_header_position_consumes_only_the_remaining_scope() {
        let cst = group(lex("name = /*lead*/ (x) //tail\n"));
        let before = cst.tree(cst.root()).unwrap().to_string();
        let spans = cst.source().span_count();
        let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
        cursor.bump();
        cursor.expect(&Token::Equals).unwrap();
        let start = cursor.position();
        let remaining = cursor.remaining().to_vec();
        let mut events = Vec::new();
        let mut recovery = Recovery::default();
        parse_expression(&mut cursor, &mut events, &mut recovery).unwrap();
        assert_eq!(cursor.consumed_from(start), remaining);
        assert!(cursor.remaining().is_empty());
        assert!(matches!(events.as_slice(), [
            Event::Start { kind: GrammarKind::Expression, position },
            Event::Finish { position: end },
        ] if *position == start && *end == start + remaining.len()));
        assert!(recovery.diagnostics.is_empty());
        assert_eq!(recovery.depth, 0);
        assert_eq!(cst.source().span_count(), spans);
        assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);

        let cst = group(lex("( /*lead*/ x, y /*tail*/ ) = outside"));
        let group = cst.node(cst.root()).unwrap().children()[0];
        let mut cursor = Cursor::new(&cst, group).unwrap();
        let remaining = cursor.remaining().to_vec();
        let mut events = Vec::new();
        parse_expression(&mut cursor, &mut events, &mut recovery).unwrap();
        assert_eq!(cursor.consumed_from(0), remaining);
        assert!(cursor.remaining().is_empty());
        let text: String = remaining
            .iter()
            .map(|id| cst.source().slice(*id).unwrap())
            .collect();
        assert_eq!(text, " /*lead*/ x, y /*tail*/ ");
        assert_eq!(
            cst.token(cst.node(group).unwrap().closing_delimiter().unwrap()),
            Some(&Token::CloseParen)
        );
        assert!(recovery.diagnostics.is_empty());
        assert_eq!(recovery.depth, 0);
    }

    #[test]
    fn initial_failure_leaves_cursor_events_and_recovery_unchanged() {
        for source in ["", " /*only trivia*/ ", "name = //missing"] {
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
    fn opaque_wrapping_handles_wide_and_deep_input_without_type_recursion() {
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
    fn all_utf8_truncations_preserve_opaque_input() {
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
        fn arbitrary_utf8_input_retains_grouping_and_only_checks_presence(
            characters in prop::collection::vec(any::<char>(), 0..100),
        ) {
            checked(&characters.into_iter().collect::<String>());
        }

        #[test]
        fn generated_token_streams_remain_opaque(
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
