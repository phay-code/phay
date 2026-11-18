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
mod tests {
    use proptest::prelude::*;

    use super::{Lexed, lex};
    use crate::diagnostic::{Diagnostic, DiagnosticKind};
    use crate::source::{Source, Span};
    use crate::token::{KEYWORDS, NumericLiteral, OPERATORS, Token};

    /// Checks token contents and source partitioning independently of the scanner.
    fn assert_tokens(text: &str, expected: &[Token]) {
        let lexed = lex(text);
        assert_eq!(lexed.tokens(), expected, "wrong tokens for {text:?}");
        assert_lossless(text, &lexed);
    }

    /// Checks storage and diagnostic invariants, not whether token categories are
    /// correct. The token-spelling reconstruction is independent of source slices.
    fn assert_lossless(text: &str, lexed: &Lexed) {
        assert_eq!(lexed.source().text(), text);
        assert_eq!(lexed.source().span_count(), lexed.tokens().len());
        assert!(lexed.tokens().len() <= text.chars().count());

        let mut reconstructed = String::new();
        let mut end = 0;
        for (index, token) in lexed.tokens().iter().enumerate() {
            let id = lexed.token_id(index).unwrap();
            let span = lexed.source().span(id).unwrap();
            assert_eq!(id.index(), index);
            assert_eq!(lexed.source().id(index), Some(id));
            assert_eq!(lexed.token(id), Some(token));
            assert_eq!(span.start, end);
            assert!(span.end > span.start);
            assert!(text.is_char_boundary(span.start));
            assert!(text.is_char_boundary(span.end));
            let spelling = match token {
                Token::Identifier(text)
                | Token::StringLiteral(text)
                | Token::NumericLiteral(
                    NumericLiteral::Integer(text) | NumericLiteral::Decimal(text),
                )
                | Token::Trivia(text)
                | Token::Invalid(text) => text.as_str(),
                _ => {
                    OPERATORS
                        .iter()
                        .chain(KEYWORDS)
                        .find(|(_, fixed)| fixed == token)
                        .unwrap()
                        .0
                }
            };
            assert_eq!(lexed.source().slice(id), Some(spelling));
            reconstructed.push_str(spelling);
            end = span.end;
        }
        assert_eq!(end, text.len());
        assert_eq!(reconstructed, text);
        assert_eq!(lexed.token_id(lexed.tokens().len()), None);
        assert_eq!(lexed.source().id(lexed.tokens().len()), None);
        assert_diagnostic_spans(lexed);
    }

    /// Checks diagnostic locations without allocating IDs or assuming token-sized
    /// ranges: escapes can be inside a token and missing terminators are empty.
    fn assert_diagnostic_spans(lexed: &Lexed) {
        let text = lexed.source().text();
        assert!(lexed.diagnostics().len() <= text.chars().count());
        for pair in lexed.diagnostics().windows(2) {
            assert!(pair[0].span.end <= pair[1].span.start);
            assert_ne!(pair[0], pair[1]);
        }
        for diagnostic in lexed.diagnostics() {
            assert!(text.get(diagnostic.span.range()).is_some());
            assert!(diagnostic.to_string().chars().all(|ch| !ch.is_control()));
            match diagnostic.kind {
                DiagnosticKind::UnterminatedString { opening } => {
                    assert_eq!(text.get(opening.range()), Some("\""));
                    assert!(opening.start < diagnostic.span.start);
                    assert!(opening.end <= diagnostic.span.start);
                    assert_eq!(diagnostic.span.start, diagnostic.span.end);
                    assert!(matches!(
                        text[diagnostic.span.start..].chars().next(),
                        None | Some('\r' | '\n')
                    ));
                }
                DiagnosticKind::UnterminatedBlockComment { opening } => {
                    assert_eq!(text.get(opening.range()), Some("/*"));
                    assert!(opening.end <= diagnostic.span.start);
                    assert_eq!(diagnostic.span.start, text.len());
                    assert_eq!(diagnostic.span.end, text.len());
                }
                DiagnosticKind::UnrecognizedCharacter { character } => {
                    assert_eq!(&text[diagnostic.span.range()], character.to_string());
                }
                DiagnosticKind::UnsupportedEscape { character } => {
                    assert_eq!(&text[diagnostic.span.range()], format!("\\{character}"));
                    assert!(!matches!(
                        character,
                        '"' | '\\' | 'n' | 'r' | 't' | '0' | '\r' | '\n'
                    ));
                }
                DiagnosticKind::UnexpectedClosingDelimiter { .. }
                | DiagnosticKind::MissingClosingDelimiter { .. } => {
                    panic!("the lexer must not emit grouping diagnostics");
                }
                DiagnosticKind::ExpectedSyntax { .. }
                | DiagnosticKind::TypeNestingLimitExceeded { .. }
                | DiagnosticKind::ExpressionNestingLimitExceeded { .. } => {
                    panic!("the lexer must not emit grammar diagnostics");
                }
            }
        }
    }

    /// Verifies exact errors and that reporting never changes token/span alignment.
    fn assert_diagnostics(text: &str, expected: &[Diagnostic]) -> Lexed {
        let lexed = lex(text);
        assert_eq!(lexed.diagnostics(), expected, "wrong errors for {text:?}");
        assert_eq!(lexed.source().span_count(), lexed.tokens().len());
        assert_diagnostic_spans(&lexed);
        lexed
    }

    /// Bounds Unicode input by scalar count, including non-ASCII and control text.
    fn arbitrary_utf8() -> impl Strategy<Value = String> {
        prop::collection::vec(any::<char>(), 0..=256)
            .prop_map(|characters| characters.into_iter().collect())
    }

    /// Biases input toward lexical transitions that uniform Unicode rarely hits.
    /// Fragments can merge into malformed tokens; they are not an expected stream.
    fn fragmented_source() -> impl Strategy<Value = String> {
        let fragment = prop_oneof![
            4 => prop::sample::select(vec![
                "type", "name", "0", "001.25", "123/456", "1/0", "-", "--", "->", "-42", "-1.5", "-1/0", ".", "/", "//", "/*", "*/",
                "!", "&", "|", ",", "(", ")", "{", "}", "[", "]", "=", "<", ">", ":", "::",
                "\"", "\\", "\\q", "\\\"", "\\\\", "\"café\"", "é", "🦀", "@",
                " ", "\t", "\r", "\n", "\r\n", "\0",
            ]).prop_map(str::to_owned),
            1 => any::<char>().prop_map(|character| character.to_string()),
        ];
        prop::collection::vec(fragment, 0..=64).prop_map(|fragments| fragments.concat())
    }

    /// Builds valid spellings and expected categories without invoking the scanner.
    /// Newline separators in the stream property prevent adjacent tokens merging.
    fn valid_token() -> impl Strategy<Value = (String, Token)> {
        let fixed = prop::sample::select(
            OPERATORS
                .iter()
                .chain(KEYWORDS)
                .map(|(spelling, token)| (spelling.to_string(), token.clone()))
                .collect::<Vec<_>>(),
        );
        let identifier = "[A-Za-z_][A-Za-z0-9_]{0,15}"
            .prop_filter("identifier must not be a keyword", |name| {
                !KEYWORDS.iter().any(|(keyword, _)| *keyword == name)
            })
            .prop_map(|text| (text.clone(), Token::Identifier(text)));
        let integer = "[0-9]{1,40}".prop_map(|text| {
            (
                text.clone(),
                Token::NumericLiteral(NumericLiteral::Integer(text)),
            )
        });
        let decimal = ("[0-9]{1,40}", "[0-9]{1,40}").prop_map(|(whole, fraction)| {
            let text = format!("{whole}.{fraction}");
            (
                text.clone(),
                Token::NumericLiteral(NumericLiteral::Decimal(text)),
            )
        });
        let string = prop::collection::vec(any::<char>(), 0..=32).prop_map(|characters| {
            let mut text = String::from("\"");
            for character in characters {
                match character {
                    '"' => text.push_str("\\\""),
                    '\\' => text.push_str("\\\\"),
                    '\n' => text.push_str("\\n"),
                    '\r' => text.push_str("\\r"),
                    '\t' => text.push_str("\\t"),
                    '\0' => text.push_str("\\0"),
                    other => text.push(other),
                }
            }
            text.push('"');
            (text.clone(), Token::StringLiteral(text))
        });
        let line_comment = prop::collection::vec(
            any::<char>().prop_filter("no physical line endings", |ch| !matches!(ch, '\r' | '\n')),
            0..=32,
        )
        .prop_map(|characters| {
            let mut text = String::from("//");
            text.extend(characters);
            (text.clone(), Token::Trivia(text))
        });
        let block_comment = (
            1usize..=8,
            prop::collection::vec(
                any::<char>().prop_filter("no accidental comment markers", |ch| {
                    !matches!(ch, '/' | '*')
                }),
                0..=32,
            ),
        )
            .prop_map(|(depth, characters)| {
                let body: String = characters.into_iter().collect();
                let text = format!("{}{body}{}", "/*".repeat(depth), "*/".repeat(depth));
                (text.clone(), Token::Trivia(text))
            });
        prop_oneof![
            fixed,
            identifier,
            integer,
            decimal,
            string,
            line_comment,
            block_comment
        ]
    }

    proptest! {
        #[test]
        fn arbitrary_utf8_preserves_text_spans_and_diagnostics(text in arbitrary_utf8()) {
            let lexed = lex(text.clone());
            assert_lossless(&text, &lexed);
        }

        #[test]
        fn lexical_fragment_combinations_preserve_malformed_input(text in fragmented_source()) {
            let lexed = lex(text.clone());
            assert_lossless(&text, &lexed);
        }

        #[test]
        fn generated_valid_streams_have_exact_tokens_and_no_errors(
            entries in prop::collection::vec(valid_token(), 0..=32),
        ) {
            let mut text = String::new();
            let mut expected = Vec::new();
            for (spelling, token) in entries {
                if !text.is_empty() {
                    text.push('\n');
                    expected.push(Token::Trivia("\n".into()));
                }
                text.push_str(&spelling);
                expected.push(token);
            }
            assert_tokens(&text, &expected);
            assert_diagnostics(&text, &[]);
        }

        #[test]
        fn generated_unsupported_escapes_have_exact_byte_spans(
            character in any::<char>().prop_filter("unsupported escape character", |ch| {
                !matches!(ch, '"' | '\\' | 'n' | 'r' | 't' | '0' | '\r' | '\n')
            }),
        ) {
            let prefix = "\"pré";
            let string = format!("{prefix}\\{character}\"");
            let text = format!("{string}type");
            assert_tokens(&text, &[Token::StringLiteral(string), Token::Type]);
            assert_diagnostics(&text, &[Diagnostic {
                kind: DiagnosticKind::UnsupportedEscape { character },
                span: Span {
                    start: prefix.len(),
                    end: prefix.len() + 1 + character.len_utf8(),
                },
            }]);
        }

        #[test]
        fn repeated_scans_are_deterministic_and_keep_ids_local(text in fragmented_source()) {
            let first = lex(text.clone());
            let second = lex(text.clone());
            prop_assert_eq!(first.tokens(), second.tokens());
            prop_assert_eq!(first.diagnostics(), second.diagnostics());
            for index in 0..first.tokens().len() {
                let first_id = first.token_id(index).unwrap();
                let second_id = second.token_id(index).unwrap();
                prop_assert_eq!(first_id, second_id);
                prop_assert_eq!(first.source().span(first_id), second.source().span(second_id));
            }
        }
    }

    #[test]
    fn every_ascii_character_has_the_expected_standalone_classification() {
        for byte in 0u8..=127 {
            let character = char::from(byte);
            let text = character.to_string();
            let span = Span { start: 0, end: 1 };
            let mut errors = Vec::new();
            let token = match byte {
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => Token::Identifier(text.clone()),
                b'0'..=b'9' => Token::NumericLiteral(NumericLiteral::Integer(text.clone())),
                b' ' | b'\t' | b'\r' | b'\n' | 0x0b | 0x0c => Token::Trivia(text.clone()),
                b'"' => {
                    errors.push(Diagnostic {
                        kind: DiagnosticKind::UnterminatedString { opening: span },
                        span: Span { start: 1, end: 1 },
                    });
                    Token::StringLiteral(text.clone())
                }
                _ => match OPERATORS.iter().find(|(spelling, _)| *spelling == text) {
                    Some((_, token)) => token.clone(),
                    None => {
                        errors.push(Diagnostic {
                            kind: DiagnosticKind::UnrecognizedCharacter { character },
                            span,
                        });
                        Token::Invalid(text.clone())
                    }
                },
            };
            assert_tokens(&text, &[token]);
            assert_diagnostics(&text, &errors);
        }
    }

    #[test]
    fn every_utf8_boundary_prefix_of_lexical_fixtures_is_lossless() {
        for text in [
            "type Name = (Int | [123, 001.050]) // café\r\n",
            "foo<baz::qux<A, B>>::bar<corge>",
            "001/002, 1/0, 1/ /*é*/ 2, 3//4\r\n5/6",
            "-42, -001.0200, -123/000, --1, - /*é*/ 2, 1/-2",
            "(-42)->(/*é*/-1.5)->-1/2",
            r#""café 🦀 \" \\ \n \r \t \0 \q"type"#,
            "/* outer\n /* nested 🦀 */ é */type",
            "@é\"bad\\q\\\r\ntype Next = Int /* unclosed",
        ] {
            for end in text
                .char_indices()
                .map(|(index, _)| index)
                .chain(std::iter::once(text.len()))
            {
                let prefix = &text[..end];
                assert_lossless(prefix, &lex(prefix));
            }
        }
    }

    #[test]
    fn deeply_nested_comments_remain_one_token_without_recursive_scanning() {
        let depth = 4096;
        let comment = format!("{}café{}", "/*".repeat(depth), "*/".repeat(depth));
        let text = format!("{comment}type");
        assert_tokens(&text, &[Token::Trivia(comment), Token::Type]);
        assert_diagnostics(&text, &[]);

        let comment = format!("{}café{}", "/*".repeat(depth), "*/".repeat(depth - 1));
        let end = comment.len();
        assert_tokens(&comment, &[Token::Trivia(comment.clone())]);
        assert_diagnostics(
            &comment,
            &[Diagnostic {
                kind: DiagnosticKind::UnterminatedBlockComment {
                    opening: Span { start: 0, end: 2 },
                },
                span: Span { start: end, end },
            }],
        );
    }

    #[test]
    fn valid_tokens_comments_and_supported_escapes_have_no_diagnostics() {
        for (spelling, _) in OPERATORS.iter().chain(KEYWORDS) {
            assert_diagnostics(spelling, &[]);
        }
        for text in [
            "",
            "type A = Int | (Bool & [123, 001.050])",
            " \t\r\n\u{b}\u{c}",
            r#""café 🦀 \" \\ \n \r \t \0""#,
            "// @ \\q café\n/**/ /* \\q /* nested */ */",
            "12e3 0x10 1_000",
        ] {
            assert_diagnostics(text, &[]);
        }
    }

    #[test]
    fn unrecognized_characters_report_exact_utf8_byte_spans_and_continue() {
        let text = "@é🦀\u{a0}type";
        let expected = [('@', 0, 1), ('é', 1, 3), ('🦀', 3, 7), ('\u{a0}', 7, 9)].map(
            |(character, start, end)| Diagnostic {
                kind: DiagnosticKind::UnrecognizedCharacter { character },
                span: Span { start, end },
            },
        );
        let lexed = assert_diagnostics(text, &expected);
        assert_eq!(lexed.tokens().last(), Some(&Token::Type));
        assert_eq!(lexed.token_id(4).unwrap().index(), 4);
    }

    #[test]
    fn unsupported_escapes_report_each_complete_escape_without_splitting_the_string() {
        let text = r#""é\🦀\q"type"#;
        let lexed = assert_diagnostics(
            text,
            &[
                Diagnostic {
                    kind: DiagnosticKind::UnsupportedEscape { character: '🦀' },
                    span: Span { start: 3, end: 8 },
                },
                Diagnostic {
                    kind: DiagnosticKind::UnsupportedEscape { character: 'q' },
                    span: Span { start: 8, end: 10 },
                },
            ],
        );
        assert_eq!(
            lexed.tokens(),
            &[Token::StringLiteral(r#""é\🦀\q""#.into()), Token::Type],
        );
        assert_eq!(lexed.token_id(1).unwrap().index(), 1);
        assert_tokens(text, lexed.tokens());
    }

    #[test]
    fn unicode_and_hex_escape_syntax_are_not_supported_yet() {
        for (text, character) in [(r#""\u{1F980}""#, 'u'), (r#""\x41""#, 'x')] {
            assert_diagnostics(
                text,
                &[Diagnostic {
                    kind: DiagnosticKind::UnsupportedEscape { character },
                    span: Span { start: 1, end: 3 },
                }],
            );
        }
    }

    #[test]
    fn unterminated_strings_at_eof_report_one_insertion_point_and_the_opener() {
        let prefix = "type A = ";
        for string in ["\"", "\"café", "\"abc\\"] {
            let text = format!("{prefix}{string}");
            let end = text.len();
            let lexed = assert_diagnostics(
                &text,
                &[Diagnostic {
                    kind: DiagnosticKind::UnterminatedString {
                        opening: Span {
                            start: prefix.len(),
                            end: prefix.len() + 1,
                        },
                    },
                    span: Span { start: end, end },
                }],
            );
            assert_eq!(
                lexed.tokens().last(),
                Some(&Token::StringLiteral(string.into()))
            );
        }
    }

    #[test]
    fn unterminated_strings_leave_each_kind_of_line_ending_and_the_next_declaration() {
        for newline in ["\n", "\r", "\r\n"] {
            for string in ["\"café", "\"abc\\"] {
                let lexed = assert_diagnostics(
                    &format!("{string}{newline}type"),
                    &[Diagnostic {
                        kind: DiagnosticKind::UnterminatedString {
                            opening: Span { start: 0, end: 1 },
                        },
                        span: Span {
                            start: string.len(),
                            end: string.len(),
                        },
                    }],
                );
                assert_eq!(
                    lexed.tokens(),
                    &[
                        Token::StringLiteral(string.into()),
                        Token::Trivia(newline.into()),
                        Token::Type,
                    ],
                );
            }
        }
    }

    #[test]
    fn unsupported_escape_and_missing_quote_are_independent_errors() {
        assert_diagnostics(
            "\"\\q\\",
            &[
                Diagnostic {
                    kind: DiagnosticKind::UnsupportedEscape { character: 'q' },
                    span: Span { start: 1, end: 3 },
                },
                Diagnostic {
                    kind: DiagnosticKind::UnterminatedString {
                        opening: Span { start: 0, end: 1 },
                    },
                    span: Span { start: 4, end: 4 },
                },
            ],
        );
    }

    #[test]
    fn unterminated_nested_comments_report_once_at_eof_with_the_outermost_opener() {
        let prefix = "type ";
        for comment in ["/*", "/*/", "/* café", "/* outer /* inner */", "/* /* /*"] {
            let text = format!("{prefix}{comment}");
            let end = text.len();
            let lexed = assert_diagnostics(
                &text,
                &[Diagnostic {
                    kind: DiagnosticKind::UnterminatedBlockComment {
                        opening: Span {
                            start: prefix.len(),
                            end: prefix.len() + 2,
                        },
                    },
                    span: Span { start: end, end },
                }],
            );
            assert_eq!(lexed.tokens().last(), Some(&Token::Trivia(comment.into())));
            assert_tokens(&text, lexed.tokens());
        }
    }

    #[test]
    fn independent_errors_are_reported_in_scan_order_without_losing_later_tokens() {
        let text = "@ \"\\q\"\n\"unfinished\r\ntype B = Bool";
        let insertion = text.find('\r').unwrap();
        let lexed = assert_diagnostics(
            text,
            &[
                Diagnostic {
                    kind: DiagnosticKind::UnrecognizedCharacter { character: '@' },
                    span: Span { start: 0, end: 1 },
                },
                Diagnostic {
                    kind: DiagnosticKind::UnsupportedEscape { character: 'q' },
                    span: Span { start: 3, end: 5 },
                },
                Diagnostic {
                    kind: DiagnosticKind::UnterminatedString {
                        opening: Span { start: 7, end: 8 },
                    },
                    span: Span {
                        start: insertion,
                        end: insertion,
                    },
                },
            ],
        );
        assert!(lexed.tokens().contains(&Token::Type));
        assert_eq!(
            lexed.tokens().last(),
            Some(&Token::Identifier("Bool".into()))
        );
        assert_tokens(text, lexed.tokens());
    }

    #[test]
    fn consuming_output_preserves_diagnostics_and_does_not_reserve_extra_ids() {
        let lexed = lex("@");
        let token_id = lexed.token_id(0).unwrap();
        let expected = lexed.diagnostics().to_vec();
        let (mut source, tokens, diagnostics) = lexed.into_parts();
        assert_eq!(diagnostics, expected);
        assert_eq!(tokens, [Token::Invalid("@".into())]);
        assert_eq!(source.slice(token_id), Some("@"));
        let node = source.alloc_span(Span { start: 0, end: 1 }).unwrap();
        assert_eq!(node.index(), 1);
    }

    #[test]
    fn fixed_vocabulary_is_scanned_from_the_tables() {
        for (spelling, token) in OPERATORS.iter().chain(KEYWORDS) {
            assert_tokens(spelling, std::slice::from_ref(token));
        }
        let operators: String = OPERATORS.iter().map(|(spelling, _)| *spelling).collect();
        let expected: Vec<_> = OPERATORS.iter().map(|(_, token)| token.clone()).collect();
        assert_tokens(&operators, &expected);
    }

    #[test]
    fn colon_runs_prefer_path_separators_then_single_colons() {
        for count in 0..=9 {
            let text = ":".repeat(count);
            let mut expected = vec![Token::ColonColon; count / 2];
            if count % 2 != 0 {
                expected.push(Token::Colon);
            }
            assert_tokens(&text, &expected);
            assert_diagnostics(&text, &[]);
        }
    }

    #[test]
    fn type_reference_spellings_keep_qualification_and_nested_angles_as_tokens() {
        assert_tokens(
            "foo::bar",
            &[
                Token::Identifier("foo".into()),
                Token::ColonColon,
                Token::Identifier("bar".into()),
            ],
        );
        let text = "foo<baz::qux<A, B>>::bar<corge>";
        assert_tokens(
            text,
            &[
                Token::Identifier("foo".into()),
                Token::LessThan,
                Token::Identifier("baz".into()),
                Token::ColonColon,
                Token::Identifier("qux".into()),
                Token::LessThan,
                Token::Identifier("A".into()),
                Token::Comma,
                Token::Trivia(" ".into()),
                Token::Identifier("B".into()),
                Token::GreaterThan,
                Token::GreaterThan,
                Token::ColonColon,
                Token::Identifier("bar".into()),
                Token::LessThan,
                Token::Identifier("corge".into()),
                Token::GreaterThan,
            ],
        );
        assert_diagnostics("foo::bar", &[]);
        assert_diagnostics(text, &[]);
    }

    #[test]
    fn path_separators_require_adjacent_colons_without_intervening_trivia() {
        for (text, trivia, second_colon) in [
            ("a: :b", " ", 3),
            ("a:\r\n:b", "\r\n", 4),
            ("a:/*::*/:b", "/*::*/", 8),
        ] {
            assert_tokens(
                text,
                &[
                    Token::Identifier("a".into()),
                    Token::Colon,
                    Token::Trivia(trivia.into()),
                    Token::Colon,
                    Token::Identifier("b".into()),
                ],
            );
            assert_diagnostics(text, &[]);
            let lexed = lex(text);
            assert_eq!(
                lexed.source().span(lexed.token_id(3).unwrap()),
                Some(Span {
                    start: second_colon,
                    end: second_colon + 1
                })
            );
        }
    }

    #[test]
    fn dot_runs_prefer_pairs_without_changing_decimal_scanning() {
        for count in 0..=9 {
            let text = ".".repeat(count);
            let mut expected = vec![Token::DotDot; count / 2];
            if count % 2 != 0 {
                expected.push(Token::Dot);
            }
            assert_tokens(&text, &expected);
            assert_diagnostics(&text, &[]);
        }
        assert_tokens(
            "1..2 1.2..3",
            &[
                Token::NumericLiteral(NumericLiteral::Integer("1".into())),
                Token::DotDot,
                Token::NumericLiteral(NumericLiteral::Integer("2".into())),
                Token::Trivia(" ".into()),
                Token::NumericLiteral(NumericLiteral::Decimal("1.2".into())),
                Token::DotDot,
                Token::NumericLiteral(NumericLiteral::Integer("3".into())),
            ],
        );
        assert_diagnostics("1..2 1.2..3", &[]);
    }

    #[test]
    fn projection_dots_preserve_numeric_literals_and_longest_match() {
        let integer = |text: &str| Token::NumericLiteral(NumericLiteral::Integer(text.into()));
        let identifier = |text: &str| Token::Identifier(text.into());
        for (source, expected) in [
            (
                "foo.bar",
                vec![identifier("foo"), Token::Dot, identifier("bar")],
            ),
            ("1.foo", vec![integer("1"), Token::Dot, identifier("foo")]),
            (
                "1.2.foo",
                vec![
                    Token::NumericLiteral(NumericLiteral::Decimal("1.2".into())),
                    Token::Dot,
                    identifier("foo"),
                ],
            ),
            (
                "-1/2.foo",
                vec![
                    Token::Minus,
                    integer("1"),
                    Token::Slash,
                    integer("2"),
                    Token::Dot,
                    identifier("foo"),
                ],
            ),
            (
                "1..foo",
                vec![integer("1"), Token::DotDot, identifier("foo")],
            ),
            (
                "1...foo",
                vec![integer("1"), Token::DotDot, Token::Dot, identifier("foo")],
            ),
            (".5", vec![Token::Dot, integer("5")]),
        ] {
            assert_tokens(source, &expected);
            assert_diagnostics(source, &[]);
        }
    }

    #[test]
    fn record_punctuation_inside_strings_and_comments_stays_in_its_payload() {
        let source = "\": ..\" /* : .. */ // : ..\n:..";
        assert_tokens(
            source,
            &[
                Token::StringLiteral("\": ..\"".into()),
                Token::Trivia(" ".into()),
                Token::Trivia("/* : .. */".into()),
                Token::Trivia(" ".into()),
                Token::Trivia("// : ..".into()),
                Token::Trivia("\n".into()),
                Token::Colon,
                Token::DotDot,
            ],
        );
        assert_diagnostics(source, &[]);
    }

    #[test]
    fn colon_pairs_inside_strings_and_comments_stay_in_their_payloads() {
        let text = "\"::\" /* :: */ // ::\n::";
        assert_tokens(
            text,
            &[
                Token::StringLiteral("\"::\"".into()),
                Token::Trivia(" ".into()),
                Token::Trivia("/* :: */".into()),
                Token::Trivia(" ".into()),
                Token::Trivia("// ::".into()),
                Token::Trivia("\n".into()),
                Token::ColonColon,
            ],
        );
        assert_diagnostics(text, &[]);
    }

    #[test]
    fn colon_pairs_keep_two_byte_spans_next_to_multibyte_invalid_characters() {
        let text = "é::🦀::x";
        assert_tokens(
            text,
            &[
                Token::Invalid("é".into()),
                Token::ColonColon,
                Token::Invalid("🦀".into()),
                Token::ColonColon,
                Token::Identifier("x".into()),
            ],
        );
        let lexed = assert_diagnostics(
            text,
            &[
                Diagnostic {
                    kind: DiagnosticKind::UnrecognizedCharacter { character: 'é' },
                    span: Span { start: 0, end: 2 },
                },
                Diagnostic {
                    kind: DiagnosticKind::UnrecognizedCharacter { character: '🦀' },
                    span: Span { start: 4, end: 8 },
                },
            ],
        );
        for (index, span) in [
            (1, Span { start: 2, end: 4 }),
            (3, Span { start: 8, end: 10 }),
        ] {
            assert_eq!(
                lexed.source().span(lexed.token_id(index).unwrap()),
                Some(span)
            );
        }
    }

    #[test]
    fn balanced_delimiters_remain_a_flat_source_ordered_token_stream() {
        let expected = [
            Token::OpenParen,
            Token::OpenBracket,
            Token::OpenBrace,
            Token::CloseBrace,
            Token::CloseBracket,
            Token::CloseParen,
        ];
        assert_tokens("([{}])", &expected);
        assert_diagnostics("([{}])", &[]);
    }

    #[test]
    fn unmatched_and_mismatched_delimiters_are_not_lexical_errors() {
        let cases: &[(&str, &[Token])] = &[
            ("(", &[Token::OpenParen]),
            (")", &[Token::CloseParen]),
            ("{", &[Token::OpenBrace]),
            ("}", &[Token::CloseBrace]),
            ("[", &[Token::OpenBracket]),
            ("]", &[Token::CloseBracket]),
            (
                "{[(",
                &[Token::OpenBrace, Token::OpenBracket, Token::OpenParen],
            ),
            (
                ")]}",
                &[Token::CloseParen, Token::CloseBracket, Token::CloseBrace],
            ),
            (
                "([)]",
                &[
                    Token::OpenParen,
                    Token::OpenBracket,
                    Token::CloseParen,
                    Token::CloseBracket,
                ],
            ),
            (
                "(type]",
                &[Token::OpenParen, Token::Type, Token::CloseBracket],
            ),
        ];
        for (text, expected) in cases {
            assert_tokens(text, expected);
            assert_diagnostics(text, &[]);
        }
    }

    #[test]
    fn delimiter_text_inside_strings_and_comments_does_not_emit_delimiter_tokens() {
        for string in [r#""(){}[]""#, r#""\"(){}[]""#] {
            let text = format!("({string}]");
            assert_tokens(
                &text,
                &[
                    Token::OpenParen,
                    Token::StringLiteral(string.into()),
                    Token::CloseBracket,
                ],
            );
            assert_diagnostics(&text, &[]);
        }
        for comment in ["/* (){}[] */", "/* ( /* ] */ } */"] {
            let text = format!("({comment}]");
            assert_tokens(
                &text,
                &[
                    Token::OpenParen,
                    Token::Trivia(comment.into()),
                    Token::CloseBracket,
                ],
            );
            assert_diagnostics(&text, &[]);
        }
        for newline in ["\n", "\r", "\r\n"] {
            let text = format!("(// (){{}}[]{newline}]");
            assert_tokens(
                &text,
                &[
                    Token::OpenParen,
                    Token::Trivia("// (){}[]".into()),
                    Token::Trivia(newline.into()),
                    Token::CloseBracket,
                ],
            );
            assert_diagnostics(&text, &[]);
        }
    }

    #[test]
    fn invalid_characters_do_not_consume_following_delimiters() {
        let text = "(@é]type";
        assert_tokens(
            text,
            &[
                Token::OpenParen,
                Token::Invalid("@".into()),
                Token::Invalid("é".into()),
                Token::CloseBracket,
                Token::Type,
            ],
        );
        assert_diagnostics(
            text,
            &[
                Diagnostic {
                    kind: DiagnosticKind::UnrecognizedCharacter { character: '@' },
                    span: Span { start: 1, end: 2 },
                },
                Diagnostic {
                    kind: DiagnosticKind::UnrecognizedCharacter { character: 'é' },
                    span: Span { start: 2, end: 4 },
                },
            ],
        );
    }

    #[test]
    fn unsupported_delimiter_escapes_stay_inside_strings_during_recovery() {
        for character in ['(', ')', '{', '}', '[', ']'] {
            let string = format!("\"\\{character}\"");
            let text = format!("({string}]");
            assert_tokens(
                &text,
                &[
                    Token::OpenParen,
                    Token::StringLiteral(string),
                    Token::CloseBracket,
                ],
            );
            assert_diagnostics(
                &text,
                &[Diagnostic {
                    kind: DiagnosticKind::UnsupportedEscape { character },
                    span: Span { start: 2, end: 4 },
                }],
            );
        }
    }

    #[test]
    fn unterminated_strings_hide_only_the_delimiters_before_the_line_ending() {
        for newline in ["\n", "\r", "\r\n"] {
            for string in ["\"text )]}", "\"text )]}\\"] {
                let text = format!("({string}{newline})]type");
                assert_tokens(
                    &text,
                    &[
                        Token::OpenParen,
                        Token::StringLiteral(string.into()),
                        Token::Trivia(newline.into()),
                        Token::CloseParen,
                        Token::CloseBracket,
                        Token::Type,
                    ],
                );
                let insertion = 1 + string.len();
                assert_diagnostics(
                    &text,
                    &[Diagnostic {
                        kind: DiagnosticKind::UnterminatedString {
                            opening: Span { start: 1, end: 2 },
                        },
                        span: Span {
                            start: insertion,
                            end: insertion,
                        },
                    }],
                );
            }
        }
    }

    #[test]
    fn unterminated_comments_keep_delimiter_text_inside_trivia_through_eof() {
        let comment = "/* )]} /* ([{";
        let text = format!("({comment}");
        assert_tokens(&text, &[Token::OpenParen, Token::Trivia(comment.into())]);
        assert_diagnostics(
            &text,
            &[Diagnostic {
                kind: DiagnosticKind::UnterminatedBlockComment {
                    opening: Span { start: 1, end: 3 },
                },
                span: Span {
                    start: text.len(),
                    end: text.len(),
                },
            }],
        );
    }

    #[test]
    fn identifiers_are_complete_before_keyword_lookup() {
        for name in [
            "type_name",
            "typename",
            "type1",
            "_",
            "_9",
            "x_2",
            "Type",
            "TYPE",
            "define",
            "def_name",
            "def1",
            "Def",
            "DEF",
            "letter",
            "let_value",
            "let1",
            "Let",
            "LET",
        ] {
            assert_tokens(name, &[Token::Identifier(name.into())]);
        }
        assert_tokens(
            "type Type",
            &[
                Token::Type,
                Token::Trivia(" ".into()),
                Token::Identifier("Type".into()),
            ],
        );
        assert_tokens(
            "def let type",
            &[
                Token::Def,
                Token::Trivia(" ".into()),
                Token::Let,
                Token::Trivia(" ".into()),
                Token::Type,
            ],
        );
        assert_diagnostics("def let type", &[]);
    }

    #[test]
    fn new_keywords_preserve_trivia_and_stay_inside_string_and_comment_payloads() {
        let source = "def/*let*/let//def\n\"def let\"";
        assert_tokens(
            source,
            &[
                Token::Def,
                Token::Trivia("/*let*/".into()),
                Token::Let,
                Token::Trivia("//def".into()),
                Token::Trivia("\n".into()),
                Token::StringLiteral("\"def let\"".into()),
            ],
        );
        assert_diagnostics(source, &[]);
    }

    #[test]
    fn numbers_preserve_spelling_without_conversion() {
        for integer in ["0", "001", "123", "99999999999999999999999999999999999999"] {
            assert_tokens(
                integer,
                &[Token::NumericLiteral(NumericLiteral::Integer(
                    integer.into(),
                ))],
            );
            assert_diagnostics(integer, &[]);
        }
        for decimal in ["0.0", "001.0200", "123.456"] {
            assert_tokens(
                decimal,
                &[Token::NumericLiteral(NumericLiteral::Decimal(
                    decimal.into(),
                ))],
            );
            assert_diagnostics(decimal, &[]);
        }
    }

    #[test]
    fn arrows_are_atomic_beside_separate_minus_tokens() {
        let integer = |text: &str| Token::NumericLiteral(NumericLiteral::Integer(text.into()));
        for (source, expected) in [
            ("->", vec![Token::Arrow]),
            ("->>", vec![Token::Arrow, Token::GreaterThan]),
            ("->->", vec![Token::Arrow, Token::Arrow]),
            ("1->2", vec![integer("1"), Token::Arrow, integer("2")]),
            ("->-42", vec![Token::Arrow, Token::Minus, integer("42")]),
            (
                "-42->-1.5->-1/2",
                vec![
                    Token::Minus,
                    integer("42"),
                    Token::Arrow,
                    Token::Minus,
                    Token::NumericLiteral(NumericLiteral::Decimal("1.5".into())),
                    Token::Arrow,
                    Token::Minus,
                    integer("1"),
                    Token::Slash,
                    integer("2"),
                ],
            ),
        ] {
            assert_tokens(source, &expected);
            assert_diagnostics(source, &[]);
        }
        assert_tokens("-->", &[Token::Minus, Token::Arrow]);
        assert_diagnostics("-->", &[]);
    }

    #[test]
    fn arrows_require_adjacency_and_remain_inside_strings_and_comments() {
        for gap in [" ", "\n", "/*é*/"] {
            let source = format!("-{gap}>");
            assert_tokens(
                &source,
                &[Token::Minus, Token::Trivia(gap.into()), Token::GreaterThan],
            );
            assert_diagnostics(&source, &[]);
        }
        let source = "\"->\" /* -> */ // ->\n->";
        assert_tokens(
            source,
            &[
                Token::StringLiteral("\"->\"".into()),
                Token::Trivia(" ".into()),
                Token::Trivia("/* -> */".into()),
                Token::Trivia(" ".into()),
                Token::Trivia("// ->".into()),
                Token::Trivia("\n".into()),
                Token::Arrow,
            ],
        );
        assert_diagnostics(source, &[]);
    }

    #[test]
    fn minus_tokens_are_independent_of_spacing_and_repetition() {
        for (spelling, literal) in [
            ("42", NumericLiteral::Integer("42".into())),
            ("1.5", NumericLiteral::Decimal("1.5".into())),
        ] {
            for gap in [" ", "\t", "\r\n", "/*é*/"] {
                let source = format!("-{gap}{spelling}");
                assert_tokens(
                    &source,
                    &[
                        Token::Minus,
                        Token::Trivia(gap.into()),
                        Token::NumericLiteral(literal.clone()),
                    ],
                );
                assert_diagnostics(&source, &[]);
            }
        }
        for count in 1..=4 {
            let source = format!("{}1.5", "-".repeat(count));
            let mut expected = vec![Token::Minus; count];
            expected.push(Token::NumericLiteral(NumericLiteral::Decimal("1.5".into())));
            assert_tokens(&source, &expected);
            assert_diagnostics(&source, &[]);
        }
        assert_tokens("-", &[Token::Minus]);
        assert_diagnostics("-", &[]);
        assert_tokens(
            "-.5",
            &[
                Token::Minus,
                Token::Dot,
                Token::NumericLiteral(NumericLiteral::Integer("5".into())),
            ],
        );
    }

    #[test]
    fn binary_operators_use_longest_match_without_absorbing_numbers_or_comments() {
        assert_tokens(
            "+-*/%^&&||==!=><>=<=",
            &[
                Token::Plus,
                Token::Minus,
                Token::Star,
                Token::Slash,
                Token::Percent,
                Token::Caret,
                Token::AmpersandAmpersand,
                Token::PipePipe,
                Token::EqualsEquals,
                Token::BangEquals,
                Token::GreaterThan,
                Token::LessThan,
                Token::GreaterThanEquals,
                Token::LessThanEquals,
            ],
        );
        for (source, expected) in [
            ("&&&", vec![Token::AmpersandAmpersand, Token::Ampersand]),
            ("|||", vec![Token::PipePipe, Token::Pipe]),
            ("===", vec![Token::EqualsEquals, Token::Equals]),
            ("!==", vec![Token::BangEquals, Token::Equals]),
            (
                "<=>=",
                vec![Token::LessThanEquals, Token::GreaterThanEquals],
            ),
            (
                "-/**//",
                vec![Token::Minus, Token::Trivia("/**/".into()), Token::Slash],
            ),
        ] {
            assert_tokens(source, &expected);
            assert_diagnostics(source, &[]);
        }
    }

    #[test]
    fn signed_numbers_preserve_token_comment_and_rational_boundaries() {
        let integer = |text: &str| Token::NumericLiteral(NumericLiteral::Integer(text.into()));
        for (source, expected) in [
            ("1-2", vec![integer("1"), Token::Minus, integer("2")]),
            (
                "1/-2",
                vec![integer("1"), Token::Slash, Token::Minus, integer("2")],
            ),
            (
                "-1/-2",
                vec![
                    Token::Minus,
                    integer("1"),
                    Token::Slash,
                    Token::Minus,
                    integer("2"),
                ],
            ),
            (
                "-1//2\n-3/4",
                vec![
                    Token::Minus,
                    integer("1"),
                    Token::Trivia("//2".into()),
                    Token::Trivia("\n".into()),
                    Token::Minus,
                    integer("3"),
                    Token::Slash,
                    integer("4"),
                ],
            ),
            (
                "-1/*2*/-3.5",
                vec![
                    Token::Minus,
                    integer("1"),
                    Token::Trivia("/*2*/".into()),
                    Token::Minus,
                    Token::NumericLiteral(NumericLiteral::Decimal("3.5".into())),
                ],
            ),
            (
                "-1/2..-3",
                vec![
                    Token::Minus,
                    integer("1"),
                    Token::Slash,
                    integer("2"),
                    Token::DotDot,
                    Token::Minus,
                    integer("3"),
                ],
            ),
        ] {
            assert_tokens(source, &expected);
            assert_diagnostics(source, &[]);
        }
    }

    #[test]
    fn negative_numeric_spellings_inside_strings_and_comments_stay_in_payloads() {
        let source = "\"-42\" /*-1.5*/ //-1/2\n-3";
        assert_tokens(
            source,
            &[
                Token::StringLiteral("\"-42\"".into()),
                Token::Trivia(" ".into()),
                Token::Trivia("/*-1.5*/".into()),
                Token::Trivia(" ".into()),
                Token::Trivia("//-1/2".into()),
                Token::Trivia("\n".into()),
                Token::Minus,
                Token::NumericLiteral(NumericLiteral::Integer("3".into())),
            ],
        );
        assert_diagnostics(source, &[]);
    }

    #[test]
    fn fraction_shaped_input_retains_separate_tokens_and_zero_digit_runs() {
        for text in [
            "123/456".to_owned(),
            "00123/004560".to_owned(),
            "0/1".to_owned(),
            "1/0".to_owned(),
            "0/000".to_owned(),
            "-00123/004560".to_owned(),
            "-1/0".to_owned(),
            "-0/000".to_owned(),
            format!("{}/{}", "9".repeat(4096), "0".repeat(4096)),
        ] {
            let mut expected = Vec::new();
            let unsigned = if let Some(unsigned) = text.strip_prefix('-') {
                expected.push(Token::Minus);
                unsigned
            } else {
                &text
            };
            let (numerator, denominator) = unsigned.split_once('/').unwrap();
            expected.extend([
                Token::NumericLiteral(NumericLiteral::Integer(numerator.into())),
                Token::Slash,
                Token::NumericLiteral(NumericLiteral::Integer(denominator.into())),
            ]);
            assert_tokens(&text, &expected);
            let lexed = assert_diagnostics(&text, &[]);
            assert_eq!(
                lexed
                    .source()
                    .span(lexed.token_id(lexed.tokens().len() - 1).unwrap()),
                Some(Span {
                    start: text.len() - denominator.len(),
                    end: text.len()
                })
            );
        }
    }

    #[test]
    fn slash_tokens_do_not_depend_on_adjacent_digits() {
        for (before, after) in [(" ", ""), ("", " "), (" ", " "), ("\t", "\r\n")] {
            let source = format!("123{before}/{after}456");
            let mut expected = vec![Token::NumericLiteral(NumericLiteral::Integer("123".into()))];
            if !before.is_empty() {
                expected.push(Token::Trivia(before.into()));
            }
            expected.push(Token::Slash);
            if !after.is_empty() {
                expected.push(Token::Trivia(after.into()));
            }
            expected.push(Token::NumericLiteral(NumericLiteral::Integer("456".into())));
            assert_tokens(&source, &expected);
            assert_diagnostics(&source, &[]);
        }
        let integer = |text: &str| Token::NumericLiteral(NumericLiteral::Integer(text.into()));
        for (source, expected) in [
            ("123/", vec![integer("123"), Token::Slash]),
            ("/456", vec![Token::Slash, integer("456")]),
            (
                "123/name",
                vec![
                    integer("123"),
                    Token::Slash,
                    Token::Identifier("name".into()),
                ],
            ),
            (
                "1/2/3",
                vec![
                    integer("1"),
                    Token::Slash,
                    integer("2"),
                    Token::Slash,
                    integer("3"),
                ],
            ),
            (
                "1.2/3",
                vec![
                    Token::NumericLiteral(NumericLiteral::Decimal("1.2".into())),
                    Token::Slash,
                    integer("3"),
                ],
            ),
            (
                "1/2..3",
                vec![
                    integer("1"),
                    Token::Slash,
                    integer("2"),
                    Token::DotDot,
                    integer("3"),
                ],
            ),
        ] {
            assert_tokens(source, &expected);
            assert_diagnostics(source, &[]);
        }
        assert_tokens(
            "1/2.3",
            &[
                integer("1"),
                Token::Slash,
                Token::NumericLiteral(NumericLiteral::Decimal("2.3".into())),
            ],
        );
        assert_diagnostics("1/2.3", &[]);
    }

    #[test]
    fn slash_scanning_leaves_comment_openers_intact() {
        let integer = |text: &str| Token::NumericLiteral(NumericLiteral::Integer(text.into()));
        for (source, expected) in [
            (
                "123//456\n7/8",
                vec![
                    integer("123"),
                    Token::Trivia("//456".into()),
                    Token::Trivia("\n".into()),
                    integer("7"),
                    Token::Slash,
                    integer("8"),
                ],
            ),
            (
                "123/*456*/789",
                vec![
                    integer("123"),
                    Token::Trivia("/*456*/".into()),
                    integer("789"),
                ],
            ),
            (
                "1/2//3",
                vec![
                    integer("1"),
                    Token::Slash,
                    integer("2"),
                    Token::Trivia("//3".into()),
                ],
            ),
            (
                "1/2/*3*/4",
                vec![
                    integer("1"),
                    Token::Slash,
                    integer("2"),
                    Token::Trivia("/*3*/".into()),
                    integer("4"),
                ],
            ),
            (
                "123/*é*//456",
                vec![
                    integer("123"),
                    Token::Trivia("/*é*/".into()),
                    Token::Slash,
                    integer("456"),
                ],
            ),
        ] {
            assert_tokens(source, &expected);
            assert_diagnostics(source, &[]);
        }
    }

    #[test]
    fn rational_spellings_inside_strings_and_comments_remain_in_their_payloads() {
        let source = "\"123/456\" /* 1/2 */ // 3/4\n5/6";
        assert_tokens(
            source,
            &[
                Token::StringLiteral("\"123/456\"".into()),
                Token::Trivia(" ".into()),
                Token::Trivia("/* 1/2 */".into()),
                Token::Trivia(" ".into()),
                Token::Trivia("// 3/4".into()),
                Token::Trivia("\n".into()),
                Token::NumericLiteral(NumericLiteral::Integer("5".into())),
                Token::Slash,
                Token::NumericLiteral(NumericLiteral::Integer("6".into())),
            ],
        );
        assert_diagnostics(source, &[]);
    }

    #[test]
    fn decimals_require_digits_on_both_sides_of_the_dot() {
        assert_tokens(
            "123.",
            &[
                Token::NumericLiteral(NumericLiteral::Integer("123".into())),
                Token::Dot,
            ],
        );
        assert_tokens(
            ".456",
            &[
                Token::Dot,
                Token::NumericLiteral(NumericLiteral::Integer("456".into())),
            ],
        );
        assert_tokens(
            "1.2.3",
            &[
                Token::NumericLiteral(NumericLiteral::Decimal("1.2".into())),
                Token::Dot,
                Token::NumericLiteral(NumericLiteral::Integer("3".into())),
            ],
        );
    }

    #[test]
    fn unsupported_numeric_forms_are_not_absorbed_into_a_number() {
        for (text, digits, suffix) in [
            ("12e3", "12", "e3"),
            ("123abc", "123", "abc"),
            ("0x10", "0", "x10"),
            ("1_000", "1", "_000"),
        ] {
            assert_tokens(
                text,
                &[
                    Token::NumericLiteral(NumericLiteral::Integer(digits.into())),
                    Token::Identifier(suffix.into()),
                ],
            );
        }
        assert_tokens(
            "+1",
            &[
                Token::Plus,
                Token::NumericLiteral(NumericLiteral::Integer("1".into())),
            ],
        );
    }

    #[test]
    fn strings_preserve_quotes_utf8_and_escape_spellings() {
        for string in [
            r#""""#,
            r#""foo bar baz""#,
            r#""café 🦀""#,
            r#""\" \\ \n \r \t \0""#,
            r#""// /* not comments */""#,
            r#""\q \🦀""#,
        ] {
            assert_tokens(string, &[Token::StringLiteral(string.into())]);
        }
    }

    #[test]
    fn adjacent_strings_and_escaped_backslashes_do_not_hide_terminating_quotes() {
        assert_tokens(
            r#""a""b""#,
            &[
                Token::StringLiteral(r#""a""#.into()),
                Token::StringLiteral(r#""b""#.into()),
            ],
        );
        assert_tokens(
            r#""\\"type"#,
            &[Token::StringLiteral(r#""\\""#.into()), Token::Type],
        );
    }

    #[test]
    fn ascii_whitespace_is_preserved_as_one_run() {
        let whitespace = " \t\n\r\u{b}\u{c}\r\n";
        assert_tokens(whitespace, &[Token::Trivia(whitespace.into())]);
    }

    #[test]
    fn line_comments_leave_line_endings_for_whitespace_scanning() {
        for newline in ["\n", "\r", "\r\n"] {
            let text = format!("// café 🦀{newline}type// end");
            assert_tokens(
                &text,
                &[
                    Token::Trivia("// café 🦀".into()),
                    Token::Trivia(newline.into()),
                    Token::Type,
                    Token::Trivia("// end".into()),
                ],
            );
        }
    }

    #[test]
    fn block_comments_nest_and_ignore_string_and_line_comment_syntax() {
        let comment = "/* outer\n café /* nested */ \"//\" end */";
        assert_tokens(
            &format!("{comment}type"),
            &[Token::Trivia(comment.into()), Token::Type],
        );
    }

    #[test]
    fn adjacent_comments_and_whitespace_remain_separate_trivia_tokens() {
        assert_tokens(
            " /**//**/ // end\n",
            &[
                Token::Trivia(" ".into()),
                Token::Trivia("/**/".into()),
                Token::Trivia("/**/".into()),
                Token::Trivia(" ".into()),
                Token::Trivia("// end".into()),
                Token::Trivia("\n".into()),
            ],
        );
    }

    #[test]
    fn unterminated_strings_preserve_text_and_stop_before_line_endings() {
        for string in ["\"", "\"café", "\"abc\\"] {
            assert_tokens(string, &[Token::StringLiteral(string.into())]);
        }
        for newline in ["\n", "\r", "\r\n"] {
            for string in ["\"café", "\"abc\\"] {
                assert_tokens(
                    &format!("{string}{newline}type"),
                    &[
                        Token::StringLiteral(string.into()),
                        Token::Trivia(newline.into()),
                        Token::Type,
                    ],
                );
            }
        }
    }

    #[test]
    fn unterminated_block_comments_preserve_text_through_eof() {
        for comment in ["/*", "/*/", "/* café", "/* outer /* inner */"] {
            assert_tokens(comment, &[Token::Trivia(comment.into())]);
        }
    }

    #[test]
    fn unknown_characters_preserve_complete_unicode_scalars_and_make_progress() {
        assert_tokens(
            "@é🦀\u{a0}type",
            &[
                Token::Invalid("@".into()),
                Token::Invalid("é".into()),
                Token::Invalid("🦀".into()),
                Token::Invalid("\u{a0}".into()),
                Token::Type,
            ],
        );
    }

    #[test]
    fn scanning_empty_source_emits_no_eof_token() {
        assert_tokens("", &[]);
    }

    #[test]
    fn token_positions_identify_source_spans_and_reconstruct_the_source() {
        let text = "type \"é\"";
        let mut source = Source::new(text);
        let ids = [
            source.alloc_span(Span { start: 0, end: 4 }).unwrap(),
            source.alloc_span(Span { start: 4, end: 5 }).unwrap(),
            source.alloc_span(Span { start: 5, end: 9 }).unwrap(),
        ];
        let lexed = Lexed {
            source,
            tokens: vec![
                Token::Type,
                Token::Trivia(" ".into()),
                Token::StringLiteral("\"é\"".into()),
            ],
            diagnostics: Vec::new(),
        };

        let mut reconstructed = String::new();
        for (index, expected_id) in ids.into_iter().enumerate() {
            let id = lexed.token_id(index).unwrap();
            assert_eq!(id, expected_id);
            assert_eq!(lexed.token(id), Some(&lexed.tokens()[index]));
            reconstructed.push_str(lexed.source().slice(id).unwrap());
        }
        assert_eq!(lexed.source().text(), text);
        assert_eq!(reconstructed, text);
        assert_eq!(lexed.token_id(lexed.tokens().len()), None);
        assert_eq!(lexed.token_id(usize::MAX), None);
    }

    #[test]
    fn empty_source_has_no_tokens_or_eof_token() {
        let lexed = Lexed {
            source: Source::new(""),
            tokens: Vec::new(),
            diagnostics: Vec::new(),
        };
        assert_eq!(lexed.source().text(), "");
        assert!(lexed.tokens().is_empty());
        assert_eq!(lexed.source().span_count(), 0);
        assert_eq!(lexed.token_id(0), None);
    }

    #[test]
    fn consuming_output_allows_node_allocation_without_changing_token_ids() {
        let mut source = Source::new("x");
        let token_id = source.alloc_span(Span { start: 0, end: 1 }).unwrap();
        let lexed = Lexed {
            source,
            tokens: vec![Token::Identifier("x".into())],
            diagnostics: Vec::new(),
        };
        let (mut source, tokens, diagnostics) = lexed.into_parts();
        assert!(diagnostics.is_empty());
        let node_id = source.alloc_span(Span { start: 0, end: 1 }).unwrap();
        assert_eq!(token_id.index(), 0);
        assert_eq!(node_id.index(), 1);
        assert_eq!(source.slice(token_id), Some("x"));
        assert_eq!(tokens[token_id.index()], Token::Identifier("x".into()));
    }

    #[test]
    fn node_ids_do_not_index_tokens() {
        let mut source = Source::new("x");
        source.alloc_span(Span { start: 0, end: 1 }).unwrap();
        let node_id = source.alloc_span(Span { start: 0, end: 1 }).unwrap();
        let lexed = Lexed {
            source,
            tokens: vec![Token::Identifier("x".into())],
            diagnostics: Vec::new(),
        };
        assert_eq!(lexed.source().slice(node_id), Some("x"));
        assert_eq!(lexed.token_id(1), None);
        assert_eq!(lexed.token(node_id), None);
    }
}
