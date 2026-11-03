//! Structured lexical errors, independent of terminal or editor rendering.
//!
//! [`Diagnostic`] provides an error kind and a primary byte span. Unterminated
//! constructs also identify their opening delimiter. Spans refer to the source
//! in the owning [`crate::Lexed`] result; diagnostics allocate no syntax identities.

use std::fmt;

use crate::source::Span;

/// One lexical error with a primary source location.
///
/// [`fmt::Display`] produces a short message without source excerpts, line/column
/// conversion, or terminal styling. Inspect [`Self::kind`] for structured details
/// and related opening-delimiter locations.
///
/// Diagnostics do not change or replace the tokens containing malformed input.
/// Diagnostics emitted by [`crate::lex`] have valid UTF-8 byte spans; constructing
/// this struct directly does not validate its spans.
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
    /// The offending character/escape, or a zero-width insertion position for
    /// an unterminated construct. Offsets are UTF-8 bytes in the owning source.
    pub span: Span,
}

/// A lexical error, without presentation-specific labels or suggested edits.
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
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Diagnostic, DiagnosticKind};
    use crate::source::Span;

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
