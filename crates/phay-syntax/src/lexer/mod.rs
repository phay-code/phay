//! Hand-written token scanning and source-preserving output storage.
//!
//! The scanner advances only across complete UTF-8 characters and emits a span
//! for every token. Malformed strings and comments retain their source text;
//! structured diagnostics describe errors without altering token storage.

use crate::diagnostic::{Diagnostic, DiagnosticKind};
use crate::source::{CstId, Source, Span};
use crate::token::{KEYWORDS, NumericLiteral, OPERATORS, Token};

/// Tokenizes phay source without discarding whitespace, comments, or invalid text.
///
/// Takes ownership of a supplied `String`, or copies an `&str`. Malformed input
/// still returns a [`Lexed`] result rather than failing the scan. Tokens retain
/// their source spellings, not decoded literal values; locations and lexical
/// errors are available through that result.
///
/// # Lexical rules
///
/// Identifiers use `[A-Za-z_][A-Za-z0-9_]*`. Keywords match complete identifiers
/// case-sensitively: `type` is a keyword, but `type_name` and `Type` are identifiers.
/// `axiom` and `ruleset` are reserved keywords even though the parser does not
/// yet recognize their items.
/// See [`KEYWORDS`] and [`OPERATORS`] for the fixed vocabulary.
/// Symbols use the longest matching spelling. For example, `>=` is one token,
/// not `>` followed by `=`. Whitespace or comments can separate symbols but
/// cannot occur inside a multi-character token. The lexer makes these choices
/// without knowing whether the tokens will be used in a type or an expression.
/// Outside strings and comments, `;` is a [`Token::Semicolon`]. The
/// [expression parser](crate::parse_expression) determines where it can
/// terminate a statement.
///
/// ## Numbers
///
/// Integers contain ASCII digits. Decimals require digit runs on both sides of
/// `.`. Both forms are unsigned: `-42` is a minus token and an integer token,
/// and `123/456` is two integer tokens separated by a slash token.
///
/// No whitespace or comments are allowed inside a numeric token. Both numeric
/// forms use [`Token::NumericLiteral`]; [`NumericLiteral`] distinguishes their
/// formats and retains exact spelling, including leading and trailing zeros.
/// [`crate::parse_type`] recognizes signed and rational singleton types from these
/// separate tokens; [`crate::parse_expression`] recognizes negation and division.
///
/// Dots outside decimals remain separate tokens: `1.foo` is integer `1`, dot,
/// and identifier `foo`; `1/2.3` is integer `1`, slash, and decimal `2.3`.
///
/// Plus signs, scientific notation, digit separators, suffixes, and base prefixes
/// are not part of numeric tokens. For example, `12e3` is an integer followed by
/// an identifier, not a single token with a lexical error.
///
/// ## Strings and trivia
///
/// Strings and comments accept UTF-8 text. Double-quoted strings retain their
/// quotes and escape spellings without decoding them. Supported escapes are
/// `\"`, `\\`, `\n`, `\r`, `\t`, and `\0`; Unicode escapes are not supported.
/// A string ends at its closing quote, a physical CR/LF line ending, or EOF.
/// Physical line endings remain outside the string, even after a backslash;
/// line-continuation syntax is not supported.
///
/// Whitespace and comments are retained as [`Token::Trivia`]. Whitespace forms
/// runs of space, tab, CR, LF, vertical tab, and form feed. Each comment is a
/// separate token. Block comments nest, and a `//` comment excludes its terminating
/// CR/LF line ending, which remains whitespace.
/// Comment openers `//` and `/*` take priority over a slash token. For example,
/// `1//note` has no slash token. To put a comment after a slash, separate them
/// with whitespace, as in `1 / /*note*/ 2`.
///
/// # Recovery
///
/// Unrecognized characters become individual [`Token::Invalid`] tokens without
/// stopping the scan. Unsupported escapes stay inside their string token and
/// produce diagnostics without ending the string. An unterminated string stops
/// before a physical line ending so scanning can resume on the next line.
/// A dangling backslash at a line ending or EOF produces only an unterminated-string
/// error, not a second escape error for that omission.
///
/// An unterminated block comment consumes through EOF and produces one error
/// referring to its outermost opener, even when nested. All malformed text stays
/// in the tokens and original source. Read errors through [`Lexed::diagnostics`].
///
/// No grammar parsing or delimiter matching is performed. Unmatched or mismatched
/// parentheses, braces, and brackets remain ordinary tokens without lexical errors;
/// use [`crate::group`] for matching. Delimiter text inside strings and comments
/// stays inside those tokens. `<` and `>` remain operators because their roles
/// depend on grammar.
///
/// # Examples
///
/// ```
/// use phay_syntax::{lex, token::Token};
///
/// let lexed = lex("type Count = Int");
/// assert_eq!(lexed.tokens()[0], Token::Type);
/// assert_eq!(lexed.tokens()[2], Token::Identifier("Count".into()));
/// assert!(lexed.diagnostics().is_empty());
///
/// let malformed = lex("\"unfinished\ntype Next = Int");
/// assert_eq!(malformed.diagnostics().len(), 1);
/// // The line ending bounds the error; the next declaration is still tokenized.
/// assert!(malformed.tokens().contains(&Token::Type));
/// ```
pub fn lex(text: impl Into<String>) -> Lexed {
    Scanner {
        source: Source::new(text),
        offset: 0,
        tokens: Vec::new(),
        diagnostics: Vec::new(),
    }
    .scan()
}

/// Lossless tokens, lexical diagnostics, and their original source with locations.
///
/// Tokens stay in source order, with nonempty spans covering the complete source
/// without gaps. An empty source has no tokens; EOF is a position, not a token.
/// Source text, tokens, and diagnostics are read-only through this container.
/// Use [`Self::token_id`] to identify a token occurrence and [`Self::source`] to
/// look up its text and UTF-8 byte span. Keep IDs with their owning source;
/// [`CstId`] describes their source-local identity and reparse limits.
///
/// Pass this result to [`crate::group`] or a grammar entry point such as
/// [`crate::parse_type`] to build a CST. Token IDs and spans remain valid after
/// grouping or parsing. Alternatively, [`Self::into_parts`] transfers the source,
/// tokens, and diagnostics without cloning them.
///
/// Construct this container with [`lex`]. Inspect [`Self::diagnostics`] before
/// treating input as lexically valid. An empty diagnostic list does not establish
/// grammatical or semantic validity.
///
/// ```
/// use phay_syntax::{lex, token::Token};
///
/// let lexed = lex("type Count = Int");
/// let name = lexed.token_id(2).unwrap();
/// assert_eq!(lexed.source().slice(name), Some("Count"));
/// assert_eq!(lexed.token(name), Some(&Token::Identifier("Count".into())));
///
/// let (source, tokens, diagnostics) = lexed.into_parts();
/// assert_eq!(source.slice(name), Some("Count")); // The ID survives ownership transfer.
/// assert_eq!(tokens[name.index()], Token::Identifier("Count".into()));
/// assert!(diagnostics.is_empty());
/// ```
#[derive(Debug)]
pub struct Lexed {
    /// Owns immutable source text and spans. Token index `i` has span-table ID `i`;
    /// token spans are nonempty and partition the source without gaps or overlaps.
    source: Source,
    /// Source-ordered tokens; the first table entries describe these occurrences.
    tokens: Vec<Token>,
    /// Errors in scan order with nondecreasing primary start bytes; their ranges
    /// do not allocate token IDs.
    diagnostics: Vec<Diagnostic>,
}

impl Lexed {
    /// Returns the original source and its span table.
    pub fn source(&self) -> &Source {
        &self.source
    }

    /// Returns the tokens in source order, including trivia and invalid input.
    pub fn tokens(&self) -> &[Token] {
        &self.tokens
    }

    /// Returns lexical errors in scan order (nondecreasing primary start byte),
    /// without discarding malformed tokens.
    ///
    /// Only lexical errors appear here; delimiter and grammar errors belong to
    /// later stages. See [`lex`]'s [recovery rules](lex#recovery) for malformed
    /// strings, comments, and characters, and [`Diagnostic`] for error locations
    /// and messages.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    /// Returns the token occurrence's ID, or `None` for an out-of-bounds index.
    pub fn token_id(&self, index: usize) -> Option<CstId> {
        self.tokens.get(index)?;
        self.source.id(index)
    }

    /// Returns the token with this ID, or `None` if it does not index a token.
    ///
    /// Supply an ID from this result. Foreign IDs with valid indices are not
    /// detected, just as for [`Source::span`].
    pub fn token(&self, id: CstId) -> Option<&Token> {
        self.tokens.get(id.index())
    }

    /// Moves out the source/span table, token vector, and diagnostics without
    /// cloning them.
    ///
    /// Keep tokens in their original order while token IDs are in use. New node
    /// spans may be allocated on the returned source without changing those IDs.
    /// Diagnostic spans continue to refer to the returned source.
    pub fn into_parts(self) -> (Source, Vec<Token>, Vec<Diagnostic>) {
        (self.source, self.tokens, self.diagnostics)
    }
}

/// Owns a single scan. `offset` is always a character boundary. At the start of
/// each scan-loop iteration, emitted token spans cover exactly `0..offset`.
struct Scanner {
    /// Original text and the span table for emitted tokens.
    source: Source,
    /// First unconsumed byte, between zero and the source length inclusive.
    offset: usize,
    /// Completed tokens, in the same order as their allocated spans.
    tokens: Vec<Token>,
    /// Errors in nondecreasing primary-start order, independent of span allocation.
    diagnostics: Vec<Diagnostic>,
}

impl Scanner {
    /// Emits nonempty tokens through EOF, allocating exactly one span per token.
    fn scan(mut self) -> Lexed {
        while self.offset < self.source.text().len() {
            let start = self.offset;
            let token = self.scan_token();
            debug_assert!(self.offset > start);
            let id = self
                .source
                .alloc_span(Span {
                    start,
                    end: self.offset,
                })
                .expect("scanner must emit valid UTF-8 byte spans");
            debug_assert_eq!(id.index(), self.tokens.len());
            self.tokens.push(token);
        }
        Lexed {
            source: self.source,
            tokens: self.tokens,
            diagnostics: self.diagnostics,
        }
    }

    /// Scans one token from a non-EOF position, always advancing the cursor.
    fn scan_token(&mut self) -> Token {
        // Comment openers take priority over the single slash operator.
        if self.remaining().starts_with("//") {
            return self.scan_line_comment();
        }
        if self.remaining().starts_with("/*") {
            return self.scan_block_comment();
        }

        let ch = self.peek().expect("scan_token requires a non-EOF position");
        if is_whitespace(ch) {
            let start = self.offset;
            while self.peek().is_some_and(is_whitespace) {
                self.bump();
            }
            return Token::Trivia(self.text_since(start).into());
        }
        if ch.is_ascii_alphabetic() || ch == '_' {
            return self.scan_identifier();
        }
        if ch.is_ascii_digit() {
            return self.scan_number();
        }
        if ch == '"' {
            return self.scan_string();
        }
        if let Some((spelling, token)) = OPERATORS
            .iter()
            .find(|(spelling, _)| self.remaining().starts_with(spelling))
        {
            self.offset += spelling.len();
            return token.clone();
        }

        let start = self.offset;
        self.bump();
        self.report(
            DiagnosticKind::UnrecognizedCharacter { character: ch },
            start,
        );
        Token::Invalid(self.text_since(start).into())
    }

    /// Requires an ASCII letter or underscore at the cursor. Classifies the
    /// complete identifier, never a keyword prefix of a longer name.
    fn scan_identifier(&mut self) -> Token {
        let start = self.offset;
        while self
            .peek()
            .is_some_and(|ch| ch.is_ascii_alphanumeric() || ch == '_')
        {
            self.bump();
        }
        let spelling = self.text_since(start);
        match KEYWORDS.iter().find(|(keyword, _)| *keyword == spelling) {
            Some((_, token)) => token.clone(),
            None => Token::Identifier(spelling.into()),
        }
    }

    /// Scans an unsigned integer or decimal from an ASCII digit.
    /// A dot belongs to the token only when another ASCII digit follows it.
    fn scan_number(&mut self) -> Token {
        let start = self.offset;
        self.scan_digits();
        if self.remaining().starts_with('.')
            && self
                .remaining()
                .as_bytes()
                .get(1)
                .is_some_and(u8::is_ascii_digit)
        {
            self.offset += 1;
            self.scan_digits();
            Token::NumericLiteral(NumericLiteral::Decimal(self.text_since(start).into()))
        } else {
            Token::NumericLiteral(NumericLiteral::Integer(self.text_since(start).into()))
        }
    }

    /// Consumes a run of ASCII digits without interpreting its numeric value.
    fn scan_digits(&mut self) {
        while self.peek().is_some_and(|ch| ch.is_ascii_digit()) {
            self.bump();
        }
    }

    /// Requires an opening quote at the cursor. Retains quotes and escapes while
    /// leaving physical line endings unconsumed, even after a backslash.
    fn scan_string(&mut self) -> Token {
        let start = self.offset;
        self.offset += 1;
        while let Some(ch) = self.peek() {
            match ch {
                '"' => {
                    self.bump();
                    return Token::StringLiteral(self.text_since(start).into());
                }
                '\r' | '\n' => break,
                '\\' => {
                    let escape_start = self.offset;
                    self.bump();
                    match self.peek() {
                        // Let the enclosing string report the missing terminator
                        // once; a second escape error would describe the same cause.
                        None | Some('\r' | '\n') => break,
                        Some(escaped) => {
                            self.bump();
                            if !matches!(escaped, '"' | '\\' | 'n' | 'r' | 't' | '0') {
                                self.report(
                                    DiagnosticKind::UnsupportedEscape { character: escaped },
                                    escape_start,
                                );
                            }
                        }
                    }
                }
                _ => {
                    self.bump();
                }
            }
        }
        self.report(
            DiagnosticKind::UnterminatedString {
                opening: Span {
                    start,
                    end: start + 1,
                },
            },
            self.offset,
        );
        Token::StringLiteral(self.text_since(start).into())
    }

    /// Requires `//` at the cursor. Retains comment text but leaves a terminating
    /// CR/LF for whitespace scanning.
    fn scan_line_comment(&mut self) -> Token {
        let start = self.offset;
        self.offset += 2;
        while self.peek().is_some_and(|ch| !matches!(ch, '\r' | '\n')) {
            self.bump();
        }
        Token::Trivia(self.text_since(start).into())
    }

    /// Requires `/*` at the cursor. Tracks nesting with a positive depth until
    /// completion; at EOF, reports one error for the outermost unclosed comment.
    fn scan_block_comment(&mut self) -> Token {
        let start = self.offset;
        self.offset += 2;
        let mut depth = 1usize;
        while self.offset < self.source.text().len() {
            if self.remaining().starts_with("/*") {
                depth += 1;
                self.offset += 2;
            } else if self.remaining().starts_with("*/") {
                self.offset += 2;
                depth -= 1;
                if depth == 0 {
                    break;
                }
            } else {
                self.bump();
            }
        }
        if depth != 0 {
            self.report(
                DiagnosticKind::UnterminatedBlockComment {
                    opening: Span {
                        start,
                        end: start + 2,
                    },
                },
                self.offset,
            );
        }
        Token::Trivia(self.text_since(start).into())
    }

    /// Reports a range ending at the cursor, without allocating a CST identity.
    /// `start` must be a character boundary no later than the cursor and must not
    /// precede the previous diagnostic's primary start, so grouping can merge
    /// diagnostics in linear time.
    fn report(&mut self, kind: DiagnosticKind, start: usize) {
        self.diagnostics.push(Diagnostic {
            kind,
            span: Span {
                start,
                end: self.offset,
            },
        });
    }

    /// Returns the unconsumed suffix at the cursor's character boundary.
    fn remaining(&self) -> &str {
        &self.source.text()[self.offset..]
    }

    /// Returns the next complete character without advancing.
    fn peek(&self) -> Option<char> {
        self.remaining().chars().next()
    }

    /// Advances by one complete character, doing nothing at EOF.
    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.offset += ch.len_utf8();
        Some(ch)
    }

    /// Returns consumed text from an earlier character boundary through the cursor.
    fn text_since(&self, start: usize) -> &str {
        &self.source.text()[start..self.offset]
    }
}

/// The six ASCII whitespace characters, including vertical tab and form feed.
fn is_whitespace(ch: char) -> bool {
    matches!(ch, ' ' | '\t' | '\r' | '\n' | '\u{b}' | '\u{c}')
}

#[cfg(test)]
mod tests;
