//! Internal grammar parsing over a grouped CST.
//!
//! A cursor reads one root or group's direct children, treating nested groups as
//! single items. Lookahead ignores trivia; consumption records raw child positions
//! so callers can retain skipped trivia when constructing grammar nodes. Helpers
//! borrow the tree without allocating syntax IDs or changing existing diagnostics.
//!
//! Lists with grammar-controlled token delimiters, such as `<...>`, use
//! `delimited_nonempty`. Fixed delimiter groups instead get their own cursor;
//! their real opener and closer are outside that cursor's input range.
//!
//! The `types` module recognizes type references and records grammar boundaries
//! as a flat event stream. Constructing grammar CST nodes and reporting or
//! recovering from grammar errors belong to the entry-point integration.

use crate::cst::{Cst, CstKind};
use crate::source::{CstId, Span};
use crate::token::Token;

mod types;

/// One expectation, rather than an accumulated list of possible tokens. Item
/// labels name grammar categories, such as "type", not semantic constraints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Expected {
    /// A fixed token from the language vocabulary.
    Token(&'static Token),
    /// One grammar category whose parser must supply its own recognition rules.
    Item(&'static str),
}

/// A focused parsing failure. Ranges are UTF-8 bytes in the cursor's source and
/// allocate no CST identity. Reporting, merging, and recovery belong to grammar
/// entry points; these helpers return the first error without changing the tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ParseError {
    /// The single token or item category needed at this point.
    expected: Expected,
    /// The next token's span, a nested group's opener, or an empty boundary span.
    span: Span,
}

/// A parsed token-delimited list. Punctuation IDs refer only to real tokens;
/// trivia and separators remain available through the cursor's consumed range.
#[derive(Debug, PartialEq, Eq)]
struct Delimited<T> {
    /// The consumed opening token.
    opening: CstId,
    /// One or more successfully parsed items, in source order.
    items: Vec<T>,
    /// The consumed closing token; successful lists never synthesize one.
    closing: CstId,
}

/// Reads a root or group interior without flattening nested groups. Position is
/// a raw child index, not a count of significant items. It advances monotonically
/// only after consuming an item; lookahead and failed expectations do not move it.
struct Cursor<'a> {
    /// The immutable delimiter tree that owns all child IDs and source spans.
    cst: &'a Cst,
    /// Root children, or group children excluding its real delimiter tokens.
    children: &'a [CstId],
    /// First unconsumed raw child; never beyond `children.len()`.
    position: usize,
    /// Source position immediately before a real group closer, at an incomplete
    /// group's recovery boundary, or at EOF for the root.
    boundary: usize,
}

impl<'a> Cursor<'a> {
    /// Creates a cursor for a node from `cst`. Returns `None` for token or
    /// out-of-range IDs; as elsewhere, valid foreign indices cannot be detected.
    fn new(cst: &'a Cst, parent: CstId) -> Option<Self> {
        let node = cst.node(parent)?;
        let span = cst.source().span(parent).unwrap();
        let (children, boundary) = match node.kind() {
            CstKind::Root => (node.children(), span.end),
            CstKind::Group(_) => {
                let closing = node.closing_delimiter();
                let end = node.children().len() - usize::from(closing.is_some());
                let boundary = closing
                    .map(|id| cst.source().span(id).unwrap().start)
                    .unwrap_or(span.end);
                (&node.children()[1..end], boundary)
            }
        };
        Some(Self {
            cst,
            children,
            position: 0,
            boundary,
        })
    }

    /// Returns the next non-trivia child's raw index, without descending into
    /// groups or advancing the cursor. Only real trivia tokens are skipped.
    fn significant_index(&self) -> Option<usize> {
        self.children[self.position..]
            .iter()
            .position(|id| !matches!(self.cst.token(*id), Some(Token::Trivia(_))))
            .map(|offset| self.position + offset)
    }

    /// Returns the next significant token or group ID without consuming trivia.
    fn peek(&self) -> Option<CstId> {
        self.significant_index().map(|index| self.children[index])
    }

    /// Returns the next token, or `None` at a nested group or input boundary.
    /// Use `peek` to distinguish those cases.
    fn peek_token(&self) -> Option<&'a Token> {
        self.cst.token(self.peek()?)
    }

    /// Tests the next token without treating nested groups as their opener.
    fn at(&self, token: &Token) -> bool {
        self.peek_token() == Some(token)
    }

    /// Advances through preceding trivia and one significant child. At a boundary
    /// returns `None` without advancing past any trailing trivia.
    fn bump(&mut self) -> Option<CstId> {
        let index = self.significant_index()?;
        self.position = index + 1;
        Some(self.children[index])
    }

    /// Consumes a matching token and its preceding trivia, or leaves the cursor
    /// unchanged. This never enters a nested group.
    fn eat(&mut self, token: &Token) -> Option<CstId> {
        if self.at(token) { self.bump() } else { None }
    }

    /// Requires one fixed token. Failure points to the next significant token or
    /// group opener, or to the scope's insertion boundary, and consumes nothing.
    fn expect(&mut self, token: &'static Token) -> Result<CstId, ParseError> {
        self.eat(token)
            .ok_or_else(|| self.error(Expected::Token(token)))
    }

    /// Builds an error at the current significant item. Group errors highlight
    /// only the opener, not the whole group; boundary errors have an empty span.
    fn error(&self, expected: Expected) -> ParseError {
        let span = match self.peek() {
            Some(id) => {
                let focus = self
                    .cst
                    .node(id)
                    .and_then(|node| node.opening_delimiter())
                    .unwrap_or(id);
                self.cst.source().span(focus).unwrap()
            }
            None => Span {
                start: self.boundary,
                end: self.boundary,
            },
        };
        ParseError { expected, span }
    }

    /// Records a raw child position for subsequent `consumed_from` calls.
    fn position(&self) -> usize {
        self.position
    }

    /// Returns all raw children consumed since `start`, including trivia skipped
    /// by token consumption. `start` must be an earlier position from this cursor;
    /// a reversed or out-of-range start panics as an internal caller error.
    fn consumed_from(&self, start: usize) -> &'a [CstId] {
        &self.children[start..self.position]
    }

    /// Returns remaining raw children, including trailing trivia at a boundary.
    fn remaining(&self) -> &'a [CstId] {
        &self.children[self.position..]
    }

    /// Parses a nonempty list with token delimiters and a fixed separator.
    /// Intended for ungrouped delimiters such as angle brackets, not fixed groups.
    /// The callback must consume at least one significant child on success; a
    /// non-advancing success panics rather than permitting a stalled parser loop.
    ///
    /// Empty lists and trailing separators require an item. EOF or a scope
    /// boundary after an item requires the closer; another item without a
    /// separator requires the separator. Callback failures propagate unchanged.
    /// There is no rollback or recovery: already consumed input stays consumed.
    /// Helper errors leave the unexpected token unconsumed; callback errors and
    /// cursor state propagate exactly as returned by the callback.
    fn delimited_nonempty<T>(
        &mut self,
        opening: &'static Token,
        separator: &'static Token,
        closing: &'static Token,
        item_label: &'static str,
        mut parse_item: impl FnMut(&mut Self) -> Result<T, ParseError>,
    ) -> Result<Delimited<T>, ParseError> {
        let opening = self.expect(opening)?;
        let mut items = Vec::new();
        loop {
            if self.peek().is_none() || self.at(closing) {
                return Err(self.error(Expected::Item(item_label)));
            }
            let before = self.position;
            let item = parse_item(self)?;
            assert!(
                self.position > before,
                "list item parser must consume input on success"
            );
            items.push(item);

            if let Some(closing) = self.eat(closing) {
                return Ok(Delimited {
                    opening,
                    items,
                    closing,
                });
            }
            if self.peek().is_none() {
                return Err(self.error(Expected::Token(closing)));
            }
            self.expect(separator)?;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Cursor, Delimited, Expected, ParseError};
    use crate::source::{CstId, Source, Span};
    use crate::token::Token;
    use crate::{Cst, group, lex};

    /// Recognizes identifiers only, isolating list-helper tests from type grammar.
    fn identifier(cursor: &mut Cursor<'_>) -> Result<CstId, ParseError> {
        if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
            Ok(cursor.bump().unwrap())
        } else {
            Err(cursor.error(Expected::Item("identifier")))
        }
    }

    /// Exercises the list helper without implementing any language-level types.
    fn identifiers(cursor: &mut Cursor<'_>) -> Result<Delimited<CstId>, ParseError> {
        cursor.delimited_nonempty(
            &Token::LessThan,
            &Token::Comma,
            &Token::GreaterThan,
            "identifier",
            identifier,
        )
    }

    /// Reconstructs raw child ranges without flattening or dropping trivia.
    fn text(tree: &Cst, ids: &[CstId]) -> String {
        ids.iter()
            .map(|id| tree.source().slice(*id).unwrap())
            .collect()
    }

    #[test]
    fn lookahead_is_non_consuming_and_consumed_ranges_retain_trivia() {
        let source = " /* lead */ name \n :: /* trail */ ";
        let tree = group(lex(source));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let start = cursor.position();
        let name = cursor.peek().unwrap();
        assert_eq!(cursor.peek_token(), Some(&Token::Identifier("name".into())));
        assert_eq!(cursor.peek(), Some(name));
        assert_eq!(cursor.position(), start);
        assert_eq!(cursor.eat(&Token::Comma), None);
        assert_eq!(cursor.position(), start);
        assert_eq!(cursor.bump(), Some(name));
        assert_eq!(text(&tree, cursor.consumed_from(start)), " /* lead */ name");
        assert!(cursor.at(&Token::ColonColon));
        assert!(cursor.expect(&Token::ColonColon).is_ok());
        let end = cursor.position();
        assert_eq!(cursor.peek(), None);
        assert_eq!(cursor.bump(), None);
        assert_eq!(cursor.position(), end);
        assert_eq!(text(&tree, cursor.remaining()), " /* trail */ ");
        assert_eq!(
            text(&tree, cursor.consumed_from(start)) + &text(&tree, cursor.remaining()),
            source,
        );
    }

    #[test]
    fn nested_groups_are_single_items_and_errors_focus_on_their_openers() {
        let tree = group(lex(" /*é*/ (A, B) tail"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let group_id = cursor.peek().unwrap();
        assert!(tree.node(group_id).is_some());
        assert_eq!(cursor.peek_token(), None);
        assert!(!cursor.at(&Token::OpenParen));
        let start = cursor.position();
        assert_eq!(
            cursor.expect(&Token::LessThan),
            Err(ParseError {
                expected: Expected::Token(&Token::LessThan),
                span: Span { start: 8, end: 9 },
            })
        );
        assert_eq!(cursor.position(), start);
        assert_eq!(cursor.bump(), Some(group_id));
        assert_eq!(cursor.peek_token(), Some(&Token::Identifier("tail".into())));
    }

    #[test]
    fn complete_group_cursors_exclude_delimiters_and_stop_before_the_closer() {
        let tree = group(lex("( A /* tail */ ) next"));
        let group_id = tree.node(tree.root()).unwrap().children()[0];
        let mut cursor = Cursor::new(&tree, group_id).unwrap();
        let name = identifier(&mut cursor).unwrap();
        assert_eq!(tree.source().slice(name), Some("A"));
        assert_eq!(cursor.peek(), None);
        assert_eq!(text(&tree, cursor.remaining()), " /* tail */ ");
        assert_eq!(
            cursor.error(Expected::Item("type")),
            ParseError {
                expected: Expected::Item("type"),
                span: Span { start: 15, end: 15 },
            }
        );
        assert_eq!(cursor.bump(), None);
    }

    #[test]
    fn incomplete_group_boundaries_use_recovery_or_eof_positions() {
        for (source, expected) in [("([ A ) next", 5), ("([ A ", 5)] {
            let tree = group(lex(source));
            let parens = tree.node(tree.root()).unwrap().children()[0];
            let brackets = tree.node(parens).unwrap().children()[1];
            let mut cursor = Cursor::new(&tree, brackets).unwrap();
            identifier(&mut cursor).unwrap();
            assert_eq!(cursor.peek(), None);
            assert_eq!(
                cursor.error(Expected::Token(&Token::GreaterThan)).span,
                Span {
                    start: expected,
                    end: expected
                }
            );
            assert_eq!(text(&tree, cursor.remaining()), " ");
        }
    }

    #[test]
    fn empty_and_trivia_only_scopes_have_precise_insertion_boundaries() {
        for source in ["", " /*é*/\r\n"] {
            let tree = group(lex(source));
            let cursor = Cursor::new(&tree, tree.root()).unwrap();
            assert_eq!(cursor.peek(), None);
            assert_eq!(
                cursor.error(Expected::Item("type")).span,
                Span {
                    start: source.len(),
                    end: source.len()
                }
            );
            assert_eq!(text(&tree, cursor.remaining()), source);
        }
        let tree = group(lex("()"));
        let group_id = tree.node(tree.root()).unwrap().children()[0];
        let cursor = Cursor::new(&tree, group_id).unwrap();
        assert_eq!(cursor.peek(), None);
        assert_eq!(
            cursor.error(Expected::Item("type")).span,
            Span { start: 1, end: 1 }
        );
    }

    #[test]
    fn cursor_start_requires_a_node_from_the_delimiter_tree() {
        let tree = group(lex("x"));
        assert!(Cursor::new(&tree, tree.token_id(0).unwrap()).is_none());
        let mut other = Source::new("");
        for _ in 0..=tree.source().span_count() {
            other.alloc_span(Span { start: 0, end: 0 }).unwrap();
        }
        let out_of_range = other.id(tree.source().span_count()).unwrap();
        assert!(Cursor::new(&tree, out_of_range).is_none());
    }

    #[test]
    fn nonempty_lists_keep_real_punctuation_item_ids_and_consumed_trivia() {
        let source = " /* lead */ < A /* x */, B > tail";
        let tree = group(lex(source));
        let diagnostics = tree.diagnostics().to_vec();
        let span_count = tree.source().span_count();
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let start = cursor.position();
        let parsed = identifiers(&mut cursor).unwrap();
        assert_eq!(tree.token(parsed.opening), Some(&Token::LessThan));
        assert_eq!(tree.token(parsed.closing), Some(&Token::GreaterThan));
        assert_eq!(
            parsed
                .items
                .iter()
                .map(|id| tree.source().slice(*id).unwrap())
                .collect::<Vec<_>>(),
            ["A", "B"]
        );
        assert_eq!(
            text(&tree, cursor.consumed_from(start)),
            " /* lead */ < A /* x */, B >"
        );
        assert_eq!(text(&tree, cursor.remaining()), " tail");
        assert_eq!(tree.source().span_count(), span_count);
        assert_eq!(tree.diagnostics(), diagnostics);
    }

    /// Test-only recursive lists exercise delimiter ownership without defining
    /// type references or accepting this grammar as phay syntax.
    #[derive(Debug)]
    enum Item {
        Identifier(CstId),
        List(Delimited<Item>),
    }

    /// Parses the test grammar: an identifier or a recursively nested list.
    fn item(cursor: &mut Cursor<'_>) -> Result<Item, ParseError> {
        if cursor.at(&Token::LessThan) {
            cursor
                .delimited_nonempty(
                    &Token::LessThan,
                    &Token::Comma,
                    &Token::GreaterThan,
                    "item",
                    item,
                )
                .map(Item::List)
        } else {
            identifier(cursor).map(Item::Identifier)
        }
    }

    #[test]
    fn recursive_item_parsers_consume_only_their_own_list_closers() {
        let tree = group(lex("<A, <B, C>, D>> tail"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let Item::List(parsed) = item(&mut cursor).unwrap() else {
            panic!("expected list")
        };
        assert_eq!(parsed.items.len(), 3);
        let Item::List(inner) = &parsed.items[1] else {
            panic!("expected inner list")
        };
        assert_eq!(inner.items.len(), 2);
        let Item::Identifier(name) = inner.items[1] else {
            panic!("expected identifier")
        };
        assert_eq!(tree.source().slice(name), Some("C"));
        assert_ne!(inner.closing, parsed.closing);
        assert!(cursor.at(&Token::GreaterThan));
        assert_eq!(text(&tree, cursor.remaining()), "> tail");
    }

    #[test]
    fn a_nested_fixed_group_is_one_list_item_even_when_it_contains_commas() {
        let tree = group(lex("<(A, B), C>"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let parsed = cursor
            .delimited_nonempty(
                &Token::LessThan,
                &Token::Comma,
                &Token::GreaterThan,
                "item",
                |cursor| {
                    if cursor.peek().is_some_and(|id| tree.node(id).is_some()) {
                        Ok(cursor.bump().unwrap())
                    } else {
                        identifier(cursor)
                    }
                },
            )
            .unwrap();
        assert_eq!(parsed.items.len(), 2);
        assert_eq!(tree.source().slice(parsed.items[0]), Some("(A, B)"));
        assert_eq!(tree.source().slice(parsed.items[1]), Some("C"));
        assert_eq!(cursor.peek(), None);
    }

    #[test]
    fn helper_failures_leave_lexical_and_grouping_diagnostics_unchanged() {
        let source = "([<@ /* unterminated";
        let tree = group(lex(source));
        let diagnostics = tree.diagnostics().to_vec();
        let spans = tree.source().span_count();
        assert_eq!(diagnostics.len(), 4);
        let parens = tree.node(tree.root()).unwrap().children()[0];
        let brackets = tree.node(parens).unwrap().children()[1];
        let mut cursor = Cursor::new(&tree, brackets).unwrap();
        assert_eq!(
            identifiers(&mut cursor),
            Err(ParseError {
                expected: Expected::Item("identifier"),
                span: Span { start: 3, end: 4 },
            })
        );
        assert_eq!(text(&tree, cursor.remaining()), "@ /* unterminated");
        assert_eq!(tree.diagnostics(), diagnostics);
        assert_eq!(tree.source().span_count(), spans);
        assert_eq!(tree.source().text(), source);
    }

    #[test]
    fn malformed_lists_return_one_local_error_without_consuming_the_failure_token() {
        for (source, expected, span, remaining) in [
            (
                "name>",
                Expected::Token(&Token::LessThan),
                Span { start: 0, end: 4 },
                "name>",
            ),
            (
                "<>",
                Expected::Item("identifier"),
                Span { start: 1, end: 2 },
                ">",
            ),
            (
                "<A,>",
                Expected::Item("identifier"),
                Span { start: 3, end: 4 },
                ">",
            ),
            (
                "<A,,B>",
                Expected::Item("identifier"),
                Span { start: 3, end: 4 },
                ",B>",
            ),
            (
                "<A B>",
                Expected::Token(&Token::Comma),
                Span { start: 3, end: 4 },
                " B>",
            ),
            (
                "<",
                Expected::Item("identifier"),
                Span { start: 1, end: 1 },
                "",
            ),
            (
                "<A",
                Expected::Token(&Token::GreaterThan),
                Span { start: 2, end: 2 },
                "",
            ),
            (
                "<A,",
                Expected::Item("identifier"),
                Span { start: 3, end: 3 },
                "",
            ),
            (
                "<A /*é*/",
                Expected::Token(&Token::GreaterThan),
                Span { start: 9, end: 9 },
                " /*é*/",
            ),
        ] {
            let tree = group(lex(source));
            let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
            assert_eq!(identifiers(&mut cursor), Err(ParseError { expected, span }));
            assert_eq!(text(&tree, cursor.remaining()), remaining);
        }
    }

    #[test]
    fn missing_list_closer_does_not_escape_a_fixed_group_boundary() {
        let tree = group(lex("(<A) next"));
        let group_id = tree.node(tree.root()).unwrap().children()[0];
        let mut cursor = Cursor::new(&tree, group_id).unwrap();
        assert_eq!(
            identifiers(&mut cursor),
            Err(ParseError {
                expected: Expected::Token(&Token::GreaterThan),
                span: Span { start: 3, end: 3 },
            })
        );
        assert_eq!(cursor.peek(), None);
    }

    #[test]
    fn callback_errors_propagate_without_rewinding_or_replacing_the_expectation() {
        let tree = group(lex("<A B>"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let result: Result<Delimited<()>, _> = cursor.delimited_nonempty(
            &Token::LessThan,
            &Token::Comma,
            &Token::GreaterThan,
            "item",
            |cursor| {
                cursor.bump();
                Err(cursor.error(Expected::Item("custom item suffix")))
            },
        );
        assert_eq!(
            result,
            Err(ParseError {
                expected: Expected::Item("custom item suffix"),
                span: Span { start: 3, end: 4 },
            })
        );
        assert_eq!(text(&tree, cursor.remaining()), " B>");
    }

    #[test]
    #[should_panic(expected = "list item parser must consume input on success")]
    fn list_item_success_must_advance_the_cursor() {
        let tree = group(lex("<A>"));
        let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
        let _ = cursor.delimited_nonempty(
            &Token::LessThan,
            &Token::Comma,
            &Token::GreaterThan,
            "item",
            |_| Ok(()),
        );
    }
}
