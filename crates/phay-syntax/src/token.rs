//! Phay's tokens and fixed vocabulary.
//!
//! [`Token`] distinguishes fixed symbols and keywords from identifiers, literal
//! spellings, trivia (whitespace and comments), and unrecognized input.
//!
//! [`OPERATORS`] and [`KEYWORDS`] expose the spellings of fixed tokens.
//! [`crate::lex`] documents lexical recognition and recovery rules.
//!
//! Payloads retain exact source spellings, rather than decoded literal values.
//! [`NumericLiteral`] distinguishes unsigned integer and decimal spellings inside
//! [`Token::NumericLiteral`].
//! Token locations belong in the source-span side table, not in this enum.
//!
//! [`Delimiter`] and [`DELIMITERS`] describe the fixed pairs used by
//! [`crate::group`]. Classifying a delimiter does not match it with another
//! occurrence. Angle brackets remain operators, not automatic groups.

/// A source token without its location.
///
/// String payloads preserve source text exactly. Constructing a token does not
/// validate its spelling. Recognizable but malformed literals and comments can
/// retain their category while separate diagnostics describe their errors.
/// Obtain tokens with [`crate::lex`]; use [`crate::Lexed`] for their original
/// source locations and lexical diagnostics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Token {
    /// `::`.
    ColonColon,
    /// `:`.
    Colon,
    /// `..`.
    DotDot,
    /// `.`.
    Dot,
    /// `->`.
    Arrow,
    /// `+`.
    Plus,
    /// `-`.
    Minus,
    /// `*`.
    Star,
    /// `%`.
    Percent,
    /// `^`.
    Caret,
    /// `&&`.
    AmpersandAmpersand,
    /// `||`.
    PipePipe,
    /// `==`.
    EqualsEquals,
    /// `!=`.
    BangEquals,
    /// `<=`.
    LessThanEquals,
    /// `>=`.
    GreaterThanEquals,
    /// `/`.
    Slash,
    /// `!`.
    Bang,
    /// `&`.
    Ampersand,
    /// `|`.
    Pipe,
    /// `,`.
    Comma,
    /// `;`.
    Semicolon,
    /// `(`.
    OpenParen,
    /// `)`.
    CloseParen,
    /// `{`.
    OpenBrace,
    /// `}`.
    CloseBrace,
    /// `[`.
    OpenBracket,
    /// `]`.
    CloseBracket,
    /// `=`.
    Equals,
    /// `<`.
    LessThan,
    /// `>`.
    GreaterThan,
    /// The `def` keyword.
    Def,
    /// The `let` keyword.
    Let,
    /// The `type` keyword.
    Type,
    /// An identifier's original spelling.
    Identifier(String),
    /// A string literal, including any quotes and escape spellings present.
    StringLiteral(String),
    /// A numeric literal's lexical format and original spelling.
    NumericLiteral(NumericLiteral),
    /// A whitespace run or one complete or unterminated comment.
    Trivia(String),
    /// Source text not recognized as another token category.
    Invalid(String),
}

/// A numeric literal's lexical format and original source spelling.
///
/// [`crate::lex`] retains leading and trailing zeros without numeric conversion
/// or range checks. These variants classify spelling, not machine numeric types.
/// A leading minus and a fraction slash are separate tokens. They can be part of
/// a [numeric singleton type](crate::parse_type) or act as
/// [value operators](crate::parse_expression).
/// Constructing a value does not validate its spelling.
///
/// ```
/// use phay_syntax::{lex, token::{NumericLiteral, Token}};
///
/// let lexed = lex("007 001.0200");
/// assert_eq!(lexed.tokens()[0],
///     Token::NumericLiteral(NumericLiteral::Integer("007".into())));
/// assert_eq!(lexed.tokens()[2],
///     Token::NumericLiteral(NumericLiteral::Decimal("001.0200".into())));
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NumericLiteral {
    /// ASCII digits on both sides of a dot, including the dot.
    Decimal(String),
    /// One or more ASCII digits, without a fractional part.
    Integer(String),
}

/// Operators and delimiters in descending spelling byte length.
///
/// Scanners should select the first matching entry. Equal-length entries may
/// appear in any order. Comment openers must be recognized before matching `/`.
/// Entries contain only fixed tokens, never variants with string payloads.
pub const OPERATORS: &[(&str, Token)] = &[
    ("::", Token::ColonColon),
    ("..", Token::DotDot),
    ("->", Token::Arrow),
    ("&&", Token::AmpersandAmpersand),
    ("||", Token::PipePipe),
    ("==", Token::EqualsEquals),
    ("!=", Token::BangEquals),
    ("<=", Token::LessThanEquals),
    (">=", Token::GreaterThanEquals),
    (":", Token::Colon),
    (".", Token::Dot),
    ("/", Token::Slash),
    ("+", Token::Plus),
    ("-", Token::Minus),
    ("*", Token::Star),
    ("%", Token::Percent),
    ("^", Token::Caret),
    ("!", Token::Bang),
    ("&", Token::Ampersand),
    ("|", Token::Pipe),
    (",", Token::Comma),
    (";", Token::Semicolon),
    ("(", Token::OpenParen),
    (")", Token::CloseParen),
    ("{", Token::OpenBrace),
    ("}", Token::CloseBrace),
    ("[", Token::OpenBracket),
    ("]", Token::CloseBracket),
    ("=", Token::Equals),
    ("<", Token::LessThan),
    (">", Token::GreaterThan),
];

/// Keywords in alphabetical spelling order.
///
/// Match only after scanning a complete identifier. Entries contain only fixed
/// tokens, never variants with string payloads.
pub const KEYWORDS: &[(&str, Token)] = &[
    ("def", Token::Def),
    ("let", Token::Let),
    ("type", Token::Type),
];

/// A delimiter pair recognized independently of the language grammar.
///
/// Parentheses, brackets, and braces can form groups. `<` and `>` are excluded
/// because their role depends on grammar context. These definitions do not
/// perform grouping or change lexical recognition.
///
/// ```
/// use phay_syntax::token::{Delimiter, Token};
///
/// let delimiter = Delimiter::from_opening(&Token::OpenParen).unwrap();
/// assert_eq!(delimiter, Delimiter::Parenthesis);
/// assert_eq!(delimiter.closing_token(), &Token::CloseParen);
/// assert_eq!(delimiter.closing_spelling(), ")");
/// assert_eq!(Delimiter::from_opening(&Token::LessThan), None);
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Delimiter {
    /// `(` and `)`.
    Parenthesis,
    /// `[` and `]`.
    Bracket,
    /// `{` and `}`.
    Brace,
}

/// Fixed grouping pairs as `(kind, opening token, closing token)`.
///
/// Every [`Delimiter`] has exactly one entry. All endpoints are distinct fixed
/// tokens registered in [`OPERATORS`]. Table order has no semantic significance.
/// The lexer does not consult this table; grouping remains a separate stage.
pub const DELIMITERS: &[(Delimiter, Token, Token)] = &[
    (Delimiter::Parenthesis, Token::OpenParen, Token::CloseParen),
    (Delimiter::Bracket, Token::OpenBracket, Token::CloseBracket),
    (Delimiter::Brace, Token::OpenBrace, Token::CloseBrace),
];

impl Delimiter {
    /// Returns the kind for an opening token, or `None` for any other token.
    pub fn from_opening(token: &Token) -> Option<Self> {
        DELIMITERS
            .iter()
            .find(|(_, opening, _)| opening == token)
            .map(|(delimiter, _, _)| *delimiter)
    }

    /// Returns the kind for a closing token, or `None` for any other token.
    pub fn from_closing(token: &Token) -> Option<Self> {
        DELIMITERS
            .iter()
            .find(|(_, _, closing)| closing == token)
            .map(|(delimiter, _, _)| *delimiter)
    }

    /// Returns this kind's fixed opening token.
    pub fn opening_token(self) -> &'static Token {
        &self.pair().1
    }

    /// Returns this kind's fixed closing token.
    pub fn closing_token(self) -> &'static Token {
        &self.pair().2
    }

    /// Returns the opening token's source spelling from [`OPERATORS`].
    pub fn opening_spelling(self) -> &'static str {
        operator_spelling(self.opening_token())
    }

    /// Returns the closing token's source spelling from [`OPERATORS`].
    pub fn closing_spelling(self) -> &'static str {
        operator_spelling(self.closing_token())
    }

    /// Looks up the unique pair required for every delimiter variant.
    fn pair(self) -> &'static (Self, Token, Token) {
        DELIMITERS
            .iter()
            .find(|(delimiter, _, _)| *delimiter == self)
            .expect("every delimiter must have a fixed pair")
    }
}

/// Resolves a fixed operator token; delimiter endpoints must be registered in
/// `OPERATORS` so spellings have one source of truth.
fn operator_spelling(token: &Token) -> &'static str {
    OPERATORS
        .iter()
        .find(|(_, operator)| operator == token)
        .expect("delimiter tokens must be registered operators")
        .0
}

#[cfg(test)]
mod tests {
    use super::{DELIMITERS, Delimiter, KEYWORDS, NumericLiteral, OPERATORS, Token};

    #[test]
    fn delimiter_pairs_classify_both_ends_and_share_operator_spellings() {
        for (delimiter, opening, closing, opening_text, closing_text) in [
            (
                Delimiter::Parenthesis,
                Token::OpenParen,
                Token::CloseParen,
                "(",
                ")",
            ),
            (
                Delimiter::Bracket,
                Token::OpenBracket,
                Token::CloseBracket,
                "[",
                "]",
            ),
            (
                Delimiter::Brace,
                Token::OpenBrace,
                Token::CloseBrace,
                "{",
                "}",
            ),
        ] {
            assert_eq!(Delimiter::from_opening(&opening), Some(delimiter));
            assert_eq!(Delimiter::from_closing(&closing), Some(delimiter));
            assert_eq!(Delimiter::from_closing(&opening), None);
            assert_eq!(Delimiter::from_opening(&closing), None);
            assert_eq!(delimiter.opening_token(), &opening);
            assert_eq!(delimiter.closing_token(), &closing);
            assert_eq!(delimiter.opening_spelling(), opening_text);
            assert_eq!(delimiter.closing_spelling(), closing_text);
            assert!(OPERATORS.contains(&(opening_text, opening)));
            assert!(OPERATORS.contains(&(closing_text, closing)));
        }
    }

    #[test]
    fn delimiter_pairs_have_unique_kinds_and_distinct_registered_endpoints() {
        for (index, (delimiter, opening, closing)) in DELIMITERS.iter().enumerate() {
            assert_ne!(opening, closing);
            for endpoint in [opening, closing] {
                assert!(OPERATORS.iter().any(|(_, token)| token == endpoint));
            }
            for (other, other_opening, other_closing) in &DELIMITERS[..index] {
                assert_ne!(delimiter, other);
                for endpoint in [opening, closing] {
                    assert_ne!(endpoint, other_opening);
                    assert_ne!(endpoint, other_closing);
                }
            }
        }
    }

    #[test]
    fn non_delimiters_and_delimiter_text_in_payloads_are_not_classified_as_pairs() {
        for token in [
            Token::ColonColon,
            Token::Colon,
            Token::DotDot,
            Token::Dot,
            Token::Arrow,
            Token::LessThan,
            Token::GreaterThan,
            Token::Slash,
            Token::Def,
            Token::Let,
            Token::Type,
            Token::Identifier("(".into()),
            Token::StringLiteral("\"()\"".into()),
            Token::NumericLiteral(NumericLiteral::Integer("123".into())),
            Token::NumericLiteral(NumericLiteral::Decimal("1.2".into())),
            Token::Trivia("/* [] */".into()),
            Token::Invalid("}".into()),
        ] {
            assert_eq!(Delimiter::from_opening(&token), None);
            assert_eq!(Delimiter::from_closing(&token), None);
        }
    }

    #[test]
    fn operators_are_longest_first() {
        for pair in OPERATORS.windows(2) {
            assert!(
                pair[0].0.len() >= pair[1].0.len(),
                "operator {:?} must not precede longer operator {:?}",
                pair[0].0,
                pair[1].0,
            );
        }
    }

    #[test]
    fn keywords_are_alphabetical() {
        for pair in KEYWORDS.windows(2) {
            assert!(pair[0].0 < pair[1].0);
        }
    }

    #[test]
    fn fixed_vocabulary_has_nonempty_unique_spellings_and_variants() {
        let entries: Vec<_> = OPERATORS.iter().chain(KEYWORDS).collect();
        for (index, (spelling, token)) in entries.iter().enumerate() {
            assert!(!spelling.is_empty());
            for (other_spelling, other_token) in &entries[..index] {
                assert_ne!(spelling, other_spelling, "duplicate fixed-token spelling");
                assert_ne!(token, other_token, "duplicate fixed-token variant");
            }
        }
    }

    #[test]
    fn keywords_have_c_style_identifier_spellings() {
        for (spelling, _) in KEYWORDS {
            let mut bytes = spelling.bytes();
            let first = bytes.next().expect("keyword must not be empty");
            assert!(first.is_ascii_alphabetic() || first == b'_');
            assert!(bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_'));
        }
    }

    #[test]
    fn vocabulary_tables_contain_the_right_fixed_token_categories() {
        // Keep this match exhaustive so a new variant needs an explicit category.
        fn table_for(token: &Token) -> Option<&'static [(&'static str, Token)]> {
            match token {
                Token::ColonColon
                | Token::Colon
                | Token::DotDot
                | Token::Dot
                | Token::Arrow
                | Token::Plus
                | Token::Minus
                | Token::Star
                | Token::Percent
                | Token::Caret
                | Token::AmpersandAmpersand
                | Token::PipePipe
                | Token::EqualsEquals
                | Token::BangEquals
                | Token::LessThanEquals
                | Token::GreaterThanEquals
                | Token::Slash
                | Token::Bang
                | Token::Ampersand
                | Token::Pipe
                | Token::Comma
                | Token::Semicolon
                | Token::OpenParen
                | Token::CloseParen
                | Token::OpenBrace
                | Token::CloseBrace
                | Token::OpenBracket
                | Token::CloseBracket
                | Token::Equals
                | Token::LessThan
                | Token::GreaterThan => Some(OPERATORS),
                Token::Def | Token::Let | Token::Type => Some(KEYWORDS),
                Token::Identifier(_)
                | Token::StringLiteral(_)
                | Token::NumericLiteral(_)
                | Token::Trivia(_)
                | Token::Invalid(_) => None,
            }
        }

        for table in [OPERATORS, KEYWORDS] {
            for entry in table {
                assert!(
                    table_for(&entry.1).is_some_and(|expected| expected.contains(entry)),
                    "token {:?} is in the wrong vocabulary table",
                    entry.1,
                );
            }
        }
    }

    #[test]
    fn operator_spellings_map_to_their_tokens() {
        let expected = [
            ("::", Token::ColonColon),
            (":", Token::Colon),
            ("..", Token::DotDot),
            (".", Token::Dot),
            ("->", Token::Arrow),
            ("+", Token::Plus),
            ("-", Token::Minus),
            ("*", Token::Star),
            ("%", Token::Percent),
            ("^", Token::Caret),
            ("&&", Token::AmpersandAmpersand),
            ("||", Token::PipePipe),
            ("==", Token::EqualsEquals),
            ("!=", Token::BangEquals),
            ("<=", Token::LessThanEquals),
            (">=", Token::GreaterThanEquals),
            ("/", Token::Slash),
            ("!", Token::Bang),
            ("&", Token::Ampersand),
            ("|", Token::Pipe),
            (",", Token::Comma),
            (";", Token::Semicolon),
            ("(", Token::OpenParen),
            (")", Token::CloseParen),
            ("{", Token::OpenBrace),
            ("}", Token::CloseBrace),
            ("[", Token::OpenBracket),
            ("]", Token::CloseBracket),
            ("=", Token::Equals),
            ("<", Token::LessThan),
            (">", Token::GreaterThan),
        ];
        for entry in &expected {
            assert!(OPERATORS.contains(entry), "missing operator {entry:?}");
        }
    }

    #[test]
    fn keyword_spellings_map_to_their_tokens() {
        for entry in [
            ("def", Token::Def),
            ("let", Token::Let),
            ("type", Token::Type),
        ] {
            assert!(KEYWORDS.contains(&entry), "missing keyword {entry:?}");
        }
    }
}
