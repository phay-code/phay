//! Structured syntax errors, independent of terminal or editor rendering.
//!
//! [`Diagnostic`] describes an error and its main source location, the primary
//! span. Missing terminators also identify their opener for a related label.
//! [`crate::lex`] reports lexical errors; [`crate::group`] retains them and adds
//! errors for stray closers and groups missing their closing tokens.
//!
//! Use the structured fields for editor or terminal annotations, or [`fmt::Display`]
//! for a short message. Spans refer to the original source and are stored directly
//! in diagnostics, without allocating token or node IDs.

use std::fmt;

use crate::source::Span;
use crate::token::Delimiter;

/// One syntax error with a primary source location.
///
/// [`fmt::Display`] produces a short message without source excerpts, line/column
/// conversion, or terminal styling. Inspect [`Self::kind`] for structured details
/// and related opening-delimiter locations.
///
/// Diagnostics do not change or replace the tokens containing malformed input.
/// Diagnostics emitted by [`crate::lex`] and [`crate::group`] have valid UTF-8
/// byte spans; constructing this struct directly does not validate its spans.
///
/// ```
/// use phay_syntax::{diagnostic::DiagnosticKind, lex, source::Span};
///
/// let lexed = lex(r#""\q""#);
/// let error = &lexed.diagnostics()[0];
/// assert_eq!(error.kind, DiagnosticKind::UnsupportedEscape { character: 'q' });
/// assert_eq!(error.span, Span { start: 1, end: 3 });
/// assert_eq!(&lexed.source().text()[error.span.range()], r#"\q"#);
/// assert_eq!(error.to_string(), "unsupported string escape `\\q`");
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    /// The problem and any related location needed to explain it.
    pub kind: DiagnosticKind,
    /// The offending character, escape, or closing delimiter, or a zero-width
    /// insertion position for a missing terminator. Offsets are UTF-8 bytes in
    /// the owning source.
    pub span: Span,
}

/// A syntax error, without presentation-specific labels or suggested edits.
///
/// [`crate::lex`] emits only the character, escape, string, and comment variants.
/// [`crate::group`] emits the delimiter variants during recovery.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiagnosticKind {
    /// A character outside any recognized token category.
    UnrecognizedCharacter {
        /// The complete Unicode scalar retained in an invalid token.
        character: char,
    },
    /// A complete string escape other than `\"`, `\\`, `\n`, `\r`, `\t`, or `\0`.
    /// A dangling backslash at a line ending or EOF is reported only as
    /// [`Self::UnterminatedString`].
    UnsupportedEscape {
        /// The character immediately after the backslash.
        character: char,
    },
    /// A string reached a physical line ending or EOF before its closing quote.
    UnterminatedString {
        /// The opening quote's byte span, for a related source label.
        opening: Span,
    },
    /// A block comment reached EOF with at least one nesting level still open.
    UnterminatedBlockComment {
        /// The outermost opening `/*`, for a related source label. One error
        /// represents the entire unterminated comment, even with nested openers.
        opening: Span,
    },
    /// A closer with no matching open group.
    UnexpectedClosingDelimiter {
        /// The pair whose closing token was found. The primary span covers the
        /// actual closer; it remains an ordinary token rather than invalid text.
        delimiter: Delimiter,
    },
    /// An open group reached an outer group's closer or EOF without its own closer.
    MissingClosingDelimiter {
        /// The pair whose closing token is missing.
        delimiter: Delimiter,
        /// The opening token's span, for a related source label. The primary
        /// span is a zero-width insertion position at recovery or EOF.
        opening: Span,
    },
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            DiagnosticKind::UnrecognizedCharacter { character } => {
                write!(f, "unrecognized character {character:?}")
            }
            DiagnosticKind::UnsupportedEscape { character } => {
                write!(
                    f,
                    "unsupported string escape `\\{}`",
                    character.escape_debug()
                )
            }
            DiagnosticKind::UnterminatedString { .. } => {
                f.write_str("missing closing quote for string literal")
            }
            DiagnosticKind::UnterminatedBlockComment { .. } => {
                f.write_str("missing `*/` to close block comment")
            }
            DiagnosticKind::UnexpectedClosingDelimiter { delimiter } => write!(
                f,
                "unexpected closing delimiter `{}`",
                delimiter.closing_spelling()
            ),
            DiagnosticKind::MissingClosingDelimiter { delimiter, .. } => write!(
                f,
                "missing `{}` to close this group",
                delimiter.closing_spelling()
            ),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Diagnostic, DiagnosticKind};
    use crate::source::Span;
    use crate::token::Delimiter;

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
}
