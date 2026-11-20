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
        Token::Axiom,
        Token::Def,
        Token::Let,
        Token::Mod,
        Token::Ruleset,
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
            Token::Axiom | Token::Def | Token::Let | Token::Mod | Token::Ruleset | Token::Type => {
                Some(KEYWORDS)
            }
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
        ("axiom", Token::Axiom),
        ("def", Token::Def),
        ("let", Token::Let),
        ("mod", Token::Mod),
        ("ruleset", Token::Ruleset),
        ("type", Token::Type),
    ] {
        assert!(KEYWORDS.contains(&entry), "missing keyword {entry:?}");
    }
}
