//! Tokenizer output storage. Scanning and lexical recovery are not implemented.

use crate::source::{CstId, Source};
use crate::token::Token;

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
/// This container has no public constructor yet; the planned tokenizer will
/// populate it. Tokenization and lexical diagnostics are not implemented.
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

#[cfg(test)]
mod tests {
    use super::Lexed;
    use crate::source::{Source, Span};
    use crate::token::Token;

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
