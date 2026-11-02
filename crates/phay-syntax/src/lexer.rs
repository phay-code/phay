//! Hand-written token scanning and source-preserving output storage.
//!
//! The scanner advances only across complete UTF-8 characters and emits a span
//! for every token. Malformed strings and comments retain their source text;
//! structured lexical diagnostics are not implemented yet.

use crate::source::{CstId, Source, Span};
use crate::token::{KEYWORDS, OPERATORS, Token};

/// Tokenizes phay source without discarding whitespace, comments, or invalid text.
///
/// Identifiers use ASCII C-style spelling. Numbers contain ASCII digits, with
/// digits on both sides of `.` for decimals; no numeric conversion is performed.
/// Strings and comments accept UTF-8 text. Quoted strings retain escapes without
/// decoding them and end at a closing quote, a physical CR/LF line ending, or
/// EOF. Block comments nest; line comments leave the line ending as whitespace.
/// Whitespace includes space, tab, CR, LF, vertical tab, and form feed.
///
/// Unsupported characters become individual [`Token::Invalid`] tokens. Invalid
/// escapes and unterminated strings/comments are preserved, but are not yet
/// reported as diagnostics. No grammar or delimiter matching is performed.
///
/// ```
/// use phay_syntax::{lex, token::Token};
///
/// let lexed = lex("type Count = Int");
/// assert_eq!(lexed.tokens()[0], Token::Type);
/// assert_eq!(lexed.tokens()[2], Token::Identifier("Count".into()));
/// let name = lexed.token_id(2).unwrap();
/// assert_eq!(lexed.source().slice(name), Some("Count"));
/// ```
pub fn lex(text: impl Into<String>) -> Lexed {
    Scanner {
        source: Source::new(text),
        offset: 0,
        tokens: Vec::new(),
    }
    .scan()
}

/// Owned source, tokens, and their source locations.
///
/// Token position `i` corresponds to span-table ID `i`. The initial token spans
/// are nonempty, contiguous, and cover the complete source. An empty source has
/// no tokens; EOF is a position, not a source token.
///
/// Tokens are read-only so their position-based IDs cannot be invalidated by
/// reordering. A later parser can consume this container with [`Self::into_parts`]
/// and append node spans while retaining the original token IDs.
///
/// Construct this container with [`lex`]. Lexical diagnostics are not implemented
/// yet, so a result does not establish that the input is lexically valid.
#[derive(Debug)]
pub struct Lexed {
    /// Owns the immutable source and the span table indexed by token position.
    source: Source,
    /// Source-ordered tokens; the first table entries describe these occurrences.
    tokens: Vec<Token>,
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

    /// Moves out the source/span table and token vector without cloning them.
    ///
    /// Keep tokens in their original order while token IDs are in use. New node
    /// spans may be allocated on the returned source without changing those IDs.
    pub fn into_parts(self) -> (Source, Vec<Token>) {
        (self.source, self.tokens)
    }
}

/// Owns a single scan. `offset` is always a character boundary, and emitted token
/// spans cover exactly `0..offset` between calls to `scan_token`.
struct Scanner {
    /// Original text and the span table for emitted tokens.
    source: Source,
    /// First unconsumed byte, between zero and the source length inclusive.
    offset: usize,
    /// Completed tokens, in the same order as their allocated spans.
    tokens: Vec<Token>,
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
        Token::Invalid(self.text_since(start).into())
    }

    /// Classifies the complete identifier, never a keyword prefix of a name.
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

    /// Scans digits and an optional fractional part with at least one digit.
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
            Token::DecimalLiteral(self.text_since(start).into())
        } else {
            Token::IntegerLiteral(self.text_since(start).into())
        }
    }

    /// Consumes a run of ASCII digits without interpreting its numeric value.
    fn scan_digits(&mut self) {
        while self.peek().is_some_and(|ch| ch.is_ascii_digit()) {
            self.bump();
        }
    }

    /// Scans a quoted string, leaving physical line endings unconsumed.
    fn scan_string(&mut self) -> Token {
        let start = self.offset;
        self.offset += 1;
        while let Some(ch) = self.peek() {
            match ch {
                '"' => {
                    self.bump();
                    break;
                }
                '\r' | '\n' => break,
                '\\' => {
                    self.bump();
                    // An escaped quote is content, not a terminator. Unknown
                    // escapes also keep their spelling; validation comes later.
                    // Physical line continuation is not part of string syntax.
                    if self.peek().is_some_and(|ch| !matches!(ch, '\r' | '\n')) {
                        self.bump();
                    }
                }
                _ => {
                    self.bump();
                }
            }
        }
        Token::StringLiteral(self.text_since(start).into())
    }

    /// Scans through the comment text, excluding its CR/LF terminator if present.
    fn scan_line_comment(&mut self) -> Token {
        let start = self.offset;
        self.offset += 2;
        while self.peek().is_some_and(|ch| !matches!(ch, '\r' | '\n')) {
            self.bump();
        }
        Token::Trivia(self.text_since(start).into())
    }

    /// Tracks nesting iteratively; an unclosed comment retains text through EOF.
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
        Token::Trivia(self.text_since(start).into())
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
    use super::{Lexed, lex};
    use crate::source::{Source, Span};
    use crate::token::{KEYWORDS, OPERATORS, Token};

    /// Checks token contents and source partitioning independently of the scanner.
    fn assert_tokens(text: &str, expected: &[Token]) {
        let lexed = lex(text);
        assert_eq!(lexed.tokens(), expected, "wrong tokens for {text:?}");
        assert_eq!(lexed.source().text(), text);
        assert_eq!(lexed.source().span_count(), expected.len());

        let mut reconstructed = String::new();
        let mut end = 0;
        for (index, token) in lexed.tokens().iter().enumerate() {
            let id = lexed.token_id(index).unwrap();
            let span = lexed.source().span(id).unwrap();
            assert_eq!(id.index(), index);
            assert_eq!(span.start, end);
            assert!(span.end > span.start);
            let spelling = match token {
                Token::Identifier(text)
                | Token::StringLiteral(text)
                | Token::IntegerLiteral(text)
                | Token::DecimalLiteral(text)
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
    }

    #[test]
    fn numbers_preserve_spelling_without_conversion() {
        for integer in ["0", "001", "123", "99999999999999999999999999999999999999"] {
            assert_tokens(integer, &[Token::IntegerLiteral(integer.into())]);
        }
        for decimal in ["0.0", "001.0200", "123.456"] {
            assert_tokens(decimal, &[Token::DecimalLiteral(decimal.into())]);
        }
    }

    #[test]
    fn decimals_require_digits_on_both_sides_of_the_dot() {
        assert_tokens(
            "123.",
            &[
                Token::IntegerLiteral("123".into()),
                Token::Invalid(".".into()),
            ],
        );
        assert_tokens(
            ".456",
            &[
                Token::Invalid(".".into()),
                Token::IntegerLiteral("456".into()),
            ],
        );
        assert_tokens(
            "1.2.3",
            &[
                Token::DecimalLiteral("1.2".into()),
                Token::Invalid(".".into()),
                Token::IntegerLiteral("3".into()),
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
                    Token::IntegerLiteral(digits.into()),
                    Token::Identifier(suffix.into()),
                ],
            );
        }
        assert_tokens(
            "-1",
            &[
                Token::Invalid("-".into()),
                Token::IntegerLiteral("1".into()),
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
        };
        let (mut source, tokens) = lexed.into_parts();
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
        };
        assert_eq!(lexed.source().slice(node_id), Some("x"));
        assert_eq!(lexed.token_id(1), None);
        assert_eq!(lexed.token(node_id), None);
    }
}
