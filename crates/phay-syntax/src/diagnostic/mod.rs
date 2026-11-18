//! Structured syntax errors, independent of terminal or editor rendering.
//!
//! [`Diagnostic`] pairs a source location with a [`DiagnosticKind`].
//! [`ExpectedSyntax`] describes a grammar requirement without prescribing a
//! suggested edit. Inspect errors through [`crate::Lexed::diagnostics`] after
//! tokenization or [`crate::Cst::diagnostics`] after grouping or parsing; those
//! methods define diagnostic availability and ordering.
//!
//! Use structured fields for editor or terminal annotations, or [`fmt::Display`]
//! for a short message. [`Diagnostic`] documents locations and presentation limits.

use std::fmt;

use crate::source::Span;
use crate::token::{Delimiter, KEYWORDS, OPERATORS, Token};

/// One grammatical requirement at an error location, not a list of alternatives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExpectedSyntax {
    /// A fixed vocabulary token. Parsers do not use payload-bearing variants here.
    Token(&'static Token),
    /// A grammar category, such as "type" or "identifier".
    Item(&'static str),
    /// No further significant input after a complete construct.
    EndOfInput,
}

impl fmt::Display for ExpectedSyntax {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Token(token) => {
                if let Some((spelling, _)) = OPERATORS
                    .iter()
                    .chain(KEYWORDS)
                    .find(|(_, value)| value == *token)
                {
                    write!(f, "`{spelling}`")
                } else {
                    write!(f, "token {token:?}")
                }
            }
            Self::Item(label) => write!(f, "{}", label.escape_debug()),
            Self::EndOfInput => f.write_str("end of input"),
        }
    }
}

/// One syntax error with a primary source location.
///
/// [`Self::span`] is the primary span: the main location to highlight.
/// Some [`DiagnosticKind`] variants also identify an opener for a related label.
/// Spans refer to the original source and do not allocate token or node IDs.
///
/// [`fmt::Display`] produces a short message without source excerpts, line/column
/// conversion, or terminal styling. Messages escape control characters in
/// malformed input. Inspect [`Self::kind`] for structured details rather than
/// interpreting the message text.
///
/// Diagnostics do not change or replace the tokens containing malformed input.
/// The crate's scanning and parsing entry points produce valid UTF-8 byte spans;
/// constructing this struct directly does not validate its spans.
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
    /// The primary location, in UTF-8 bytes in the owning source.
    ///
    /// Lexical errors highlight an offending character or escape, or use an empty
    /// span at a missing terminator. Missing fixed-group closers likewise use an
    /// empty span at recovery or EOF and retain their opener in [`Self::kind`].
    /// Grammar expectations highlight the next token, only a group's opener, or a
    /// zero-width insertion position at the current scope boundary.
    pub span: Span,
}

/// A syntax error, without presentation-specific labels or suggested edits.
///
/// [`crate::lex`] emits only the character, escape, string, and comment variants.
/// [`crate::group`] emits the delimiter variants during recovery.
/// Grammar entry points emit [`Self::ExpectedSyntax`] and can report type or
/// expression nesting limits through [`Self::TypeNestingLimitExceeded`] or
/// [`Self::ExpressionNestingLimitExceeded`]. See the relevant entry point for
/// supported syntax and recovery behavior.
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
    /// A grammar rule needs one token, item category, or end of input.
    ExpectedSyntax {
        /// The single requirement at the primary span.
        expected: ExpectedSyntax,
    },
    /// A type construct would exceed the supported recursive-descent depth.
    TypeNestingLimitExceeded {
        /// Maximum active argument lists, tuple/collection/record interiors,
        /// definition bodies, and function return types combined.
        limit: usize,
    },
    /// An expression group would exceed the supported recursive-descent depth.
    ExpressionNestingLimitExceeded {
        /// Maximum active grouping, tuple, collection, record, block, call-argument,
        /// and index interiors combined, independent of the type nesting budget.
        limit: usize,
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
            DiagnosticKind::ExpectedSyntax { expected } => write!(f, "expected {expected}"),
            DiagnosticKind::TypeNestingLimitExceeded { limit } => {
                write!(f, "type nesting exceeds limit of {limit}")
            }
            DiagnosticKind::ExpressionNestingLimitExceeded { limit } => {
                write!(f, "expression nesting exceeds limit of {limit}")
            }
        }
    }
}

/// Stably merges primary-position-ordered streams, preferring the earlier stage
/// on ties. Neither input is reordered internally and no diagnostics are removed.
pub(crate) fn merge_diagnostics(
    earlier: Vec<Diagnostic>,
    later: Vec<Diagnostic>,
) -> Vec<Diagnostic> {
    debug_assert!(
        earlier
            .windows(2)
            .all(|pair| pair[0].span.start <= pair[1].span.start)
    );
    debug_assert!(
        later
            .windows(2)
            .all(|pair| pair[0].span.start <= pair[1].span.start)
    );
    if earlier.is_empty() {
        return later;
    }
    if later.is_empty() {
        return earlier;
    }
    let mut merged = Vec::with_capacity(earlier.len() + later.len());
    let mut earlier = earlier.into_iter().peekable();
    let mut later = later.into_iter().peekable();
    while let (Some(left), Some(right)) = (earlier.peek(), later.peek()) {
        if left.span.start <= right.span.start {
            merged.push(earlier.next().unwrap());
        } else {
            merged.push(later.next().unwrap());
        }
    }
    merged.extend(earlier);
    merged.extend(later);
    merged
}

#[cfg(test)]
mod tests;
