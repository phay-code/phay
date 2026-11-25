use super::{Diagnostic, DiagnosticKind, ExpectedSyntax};
use crate::source::Span;
use crate::token::Delimiter;

#[test]
fn grammar_messages_name_one_expectation_or_the_nesting_limit() {
    use crate::token::Token;
    for (kind, message) in [
        (
            DiagnosticKind::ExpectedSyntax {
                expected: ExpectedSyntax::Item("type"),
            },
            "expected type",
        ),
        (
            DiagnosticKind::ExpectedSyntax {
                expected: ExpectedSyntax::Token(&Token::Comma),
            },
            "expected `,`",
        ),
        (
            DiagnosticKind::ExpectedSyntax {
                expected: ExpectedSyntax::Token(&Token::Type),
            },
            "expected `type`",
        ),
        (
            DiagnosticKind::ExpectedSyntax {
                expected: ExpectedSyntax::EndOfInput,
            },
            "expected end of input",
        ),
        (
            DiagnosticKind::TypeNestingLimitExceeded { limit: 64 },
            "type nesting exceeds limit of 64",
        ),
        (
            DiagnosticKind::ExpressionNestingLimitExceeded { limit: 64 },
            "expression, pattern, and block nesting exceeds limit of 64",
        ),
        (
            DiagnosticKind::ExpectedSyntax {
                expected: ExpectedSyntax::Item("item\ncategory"),
            },
            "expected item\\ncategory",
        ),
    ] {
        let diagnostic = Diagnostic {
            kind,
            span: Span { start: 0, end: 0 },
        };
        assert_eq!(diagnostic.to_string(), message);
    }
}

#[test]
fn delimiter_messages_use_the_registered_closing_spelling() {
    for (delimiter, closer) in [
        (Delimiter::Parenthesis, ")"),
        (Delimiter::Bracket, "]"),
        (Delimiter::Brace, "}"),
    ] {
        let unexpected = Diagnostic {
            kind: DiagnosticKind::UnexpectedClosingDelimiter { delimiter },
            span: Span { start: 4, end: 5 },
        };
        assert_eq!(
            unexpected.to_string(),
            format!("unexpected closing delimiter `{closer}`"),
        );
        let missing = Diagnostic {
            kind: DiagnosticKind::MissingClosingDelimiter {
                delimiter,
                opening: Span { start: 1, end: 2 },
            },
            span: Span { start: 4, end: 4 },
        };
        assert_eq!(
            missing.to_string(),
            format!("missing `{closer}` to close this group"),
        );
    }
}

#[test]
fn messages_describe_the_specific_lexical_problem() {
    let opening = Span { start: 0, end: 1 };
    for (kind, expected) in [
        (
            DiagnosticKind::UnrecognizedCharacter { character: '@' },
            "unrecognized character '@'",
        ),
        (
            DiagnosticKind::UnsupportedEscape { character: 'q' },
            "unsupported string escape `\\q`",
        ),
        (
            DiagnosticKind::UnterminatedString { opening },
            "missing closing quote for string literal",
        ),
        (
            DiagnosticKind::UnterminatedBlockComment {
                opening: Span { start: 0, end: 2 },
            },
            "missing `*/` to close block comment",
        ),
    ] {
        let diagnostic = Diagnostic {
            kind,
            span: Span { start: 4, end: 4 },
        };
        assert_eq!(diagnostic.to_string(), expected);
    }
}

#[test]
fn control_characters_are_escaped_in_messages() {
    for character in ['\0', '\u{1b}'] {
        for kind in [
            DiagnosticKind::UnrecognizedCharacter { character },
            DiagnosticKind::UnsupportedEscape { character },
        ] {
            let message = Diagnostic {
                kind,
                span: Span { start: 0, end: 1 },
            }
            .to_string();
            assert!(!message.contains(character));
            assert!(message.contains('\\'));
        }
    }
}
