//! Phay's tokens and fixed vocabulary.
//!
//! [`Token`] distinguishes fixed symbols and keywords from identifiers, literal
//! spellings, trivia (whitespace and comments), and unrecognized input.
//!
//! [`OPERATORS`] lists operators and delimiters longest-first, for first-match
//! scanning without runtime sorting. [`KEYWORDS`] lists complete identifier
//! spellings alphabetically; keyword lookup must follow identifier scanning so
//! names such as `type_name` remain identifiers.
//!
//! Payloads retain exact source spellings, rather than decoded literal values.
//! Token locations belong in the source-span side table, not in this enum.

/// A source token without its location.
///
/// String payloads preserve source text exactly. Constructing a token does not
/// validate its spelling. Recognizable but malformed literals and comments can
/// retain their category while separate diagnostics describe their errors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Token {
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
    /// The `type` keyword.
    Type,
    /// An identifier's original spelling.
    Identifier(String),
    /// A string literal, including any quotes and escape spellings present.
    StringLiteral(String),
    /// An integer literal, without numeric conversion or overflow checking.
    IntegerLiteral(String),
    /// A decimal literal, without numeric conversion or precision loss.
    DecimalLiteral(String),
    /// A whitespace run or one complete or unterminated comment.
    Trivia(String),
    /// Source text not recognized as another token category.
    Invalid(String),
}

/// Operators and delimiters in descending spelling byte length.
///
/// Scanners should select the first matching entry. Equal-length entries may
/// appear in any order. Comment openers must be recognized before matching `/`.
/// Entries contain only fixed tokens, never variants with string payloads.
///
/// To extend the vocabulary, add a token variant and its entry here. Unit tests
/// enforce ordering, nonempty spellings, and unique spellings and token variants.
pub const OPERATORS: &[(&str, Token)] = &[
    ("/", Token::Slash),
    ("!", Token::Bang),
    ("&", Token::Ampersand),
    ("|", Token::Pipe),
    (",", Token::Comma),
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
/// tokens, never variants with string payloads. Add new keyword variants and
/// entries here; unit tests enforce ordering and uniqueness.
pub const KEYWORDS: &[(&str, Token)] = &[("type", Token::Type)];

#[cfg(test)]
mod tests {
    use super::{KEYWORDS, OPERATORS, Token};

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
                Token::Slash
                | Token::Bang
                | Token::Ampersand
                | Token::Pipe
                | Token::Comma
                | Token::OpenParen
                | Token::CloseParen
                | Token::OpenBrace
                | Token::CloseBrace
                | Token::OpenBracket
                | Token::CloseBracket
                | Token::Equals
                | Token::LessThan
                | Token::GreaterThan => Some(OPERATORS),
                Token::Type => Some(KEYWORDS),
                Token::Identifier(_)
                | Token::StringLiteral(_)
                | Token::IntegerLiteral(_)
                | Token::DecimalLiteral(_)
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
    fn initial_operator_spellings_map_to_their_tokens() {
        let expected = [
            ("/", Token::Slash),
            ("!", Token::Bang),
            ("&", Token::Ampersand),
            ("|", Token::Pipe),
            (",", Token::Comma),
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
    fn type_is_a_keyword() {
        assert!(KEYWORDS.contains(&("type", Token::Type)));
    }
}
