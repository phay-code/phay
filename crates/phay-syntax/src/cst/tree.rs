//! Streaming, indented inspection of CST nodes and their original token text.
//!
//! Formatting uses borrowed child iterators rather than recursive calls or a
//! stack of all pending siblings. Token labels are separate from spelling:
//! source slices supply exact text, including malformed literals and trivia.

use std::{fmt, slice};

use super::{Cst, CstKind};
use crate::source::CstId;
use crate::token::{NumericLiteral, Token};

/// A borrowed tree view, returned by [`Cst::tree`].
///
/// Format with `{}` to inspect nodes and escaped token text in source order, or
/// use `.to_string()` for owned output. The view can start at the root, any
/// subtree, or a single token. See [`Cst::tree`] for the layout and
/// missing-closer annotations.
///
/// Formatting traverses iteratively and does not change the tree or allocate
/// syntax IDs. Its `Debug` implementation remains a compact description of the
/// view, without expanding the tree or exposing source text.
pub struct RenderedTree<'a> {
    /// Owns all IDs, child slices, and source text used during formatting.
    cst: &'a Cst,
    /// A validated node or token ID; descendants rely on the CST's invariants.
    start: CstId,
}

impl<'a> RenderedTree<'a> {
    /// Validates only the starting index; construction does not walk descendants
    /// or allocate traversal state. Valid foreign indices cannot be detected.
    pub(super) fn new(cst: &'a Cst, start: CstId) -> Option<Self> {
        if cst.node(start).is_none() && cst.token(start).is_none() {
            return None;
        }
        Some(Self { cst, start })
    }
}

impl fmt::Display for RenderedTree<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // The first iterator yields the starting ID at depth zero. Each later
        // iterator remembers one node's remaining children, not all descendants.
        let mut pending = vec![slice::from_ref(&self.start).iter()];
        let mut first = true;
        while let Some(children) = pending.last_mut() {
            let Some(&id) = children.next() else {
                pending.pop();
                continue;
            };
            if !first {
                f.write_str("\n")?;
            }
            first = false;
            for _ in 1..pending.len() {
                f.write_str("  ")?;
            }
            if let Some(node) = self.cst.node(id) {
                write!(f, "{:?}", node.kind())?;
                if matches!(
                    node.kind(),
                    CstKind::Group(_) | CstKind::GenericArguments | CstKind::TypeParameters
                ) && node.closing_delimiter().is_none()
                {
                    f.write_str(" (missing closer)")?;
                }
                pending.push(node.children().iter());
            } else {
                let token = self.cst.token(id).unwrap();
                let text = self.cst.source().slice(id).unwrap();
                write!(f, "{} {text:?}", token_name(token))?;
            }
        }
        Ok(())
    }
}

impl fmt::Debug for RenderedTree<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RenderedTree")
            .field("start", &self.start)
            .finish_non_exhaustive()
    }
}

/// Names a token's lexical category without formatting its spelling. Numeric
/// labels identify the inner variant. Keep both levels exhaustive so vocabulary
/// changes require choosing a corresponding label.
fn token_name(token: &Token) -> &'static str {
    match token {
        Token::ColonColon => "ColonColon",
        Token::Colon => "Colon",
        Token::DotDot => "DotDot",
        Token::Dot => "Dot",
        Token::Arrow => "Arrow",
        Token::Plus => "Plus",
        Token::Minus => "Minus",
        Token::Star => "Star",
        Token::Percent => "Percent",
        Token::Caret => "Caret",
        Token::AmpersandAmpersand => "AmpersandAmpersand",
        Token::PipePipe => "PipePipe",
        Token::EqualsEquals => "EqualsEquals",
        Token::BangEquals => "BangEquals",
        Token::LessThanEquals => "LessThanEquals",
        Token::GreaterThanEquals => "GreaterThanEquals",
        Token::Slash => "Slash",
        Token::Bang => "Bang",
        Token::Ampersand => "Ampersand",
        Token::Pipe => "Pipe",
        Token::Comma => "Comma",
        Token::Semicolon => "Semicolon",
        Token::OpenParen => "OpenParen",
        Token::CloseParen => "CloseParen",
        Token::OpenBrace => "OpenBrace",
        Token::CloseBrace => "CloseBrace",
        Token::OpenBracket => "OpenBracket",
        Token::CloseBracket => "CloseBracket",
        Token::Equals => "Equals",
        Token::LessThan => "LessThan",
        Token::GreaterThan => "GreaterThan",
        Token::Def => "Def",
        Token::Let => "Let",
        Token::Type => "Type",
        Token::Identifier(_) => "Identifier",
        Token::StringLiteral(_) => "StringLiteral",
        Token::NumericLiteral(NumericLiteral::Integer(_)) => "Integer",
        Token::NumericLiteral(NumericLiteral::Decimal(_)) => "Decimal",
        Token::Trivia(_) => "Trivia",
        Token::Invalid(_) => "Invalid",
    }
}

#[cfg(test)]
mod tests {
    use std::fmt::{self, Write};

    use crate::source::{Source, Span};
    use crate::{group, lex};

    #[test]
    fn whole_trees_show_nodes_tokens_and_trivia_in_source_order() {
        let cst = group(lex(" (A, [B])\n"));
        assert_eq!(
            cst.tree(cst.root()).unwrap().to_string(),
            concat!(
                "Root\n",
                "  Trivia \" \"\n",
                "  Group(Parenthesis)\n",
                "    OpenParen \"(\"\n",
                "    Identifier \"A\"\n",
                "    Comma \",\"\n",
                "    Trivia \" \"\n",
                "    Group(Bracket)\n",
                "      OpenBracket \"[\"\n",
                "      Identifier \"B\"\n",
                "      CloseBracket \"]\"\n",
                "    CloseParen \")\"\n",
                "  Trivia \"\\n\"",
            )
        );
    }

    #[test]
    fn subtree_and_token_views_start_at_depth_zero_without_adjacent_siblings() {
        let cst = group(lex(" (A) tail"));
        let parens = cst.node(cst.root()).unwrap().children()[1];
        assert_eq!(
            cst.tree(parens).unwrap().to_string(),
            concat!(
                "Group(Parenthesis)\n",
                "  OpenParen \"(\"\n",
                "  Identifier \"A\"\n",
                "  CloseParen \")\"",
            )
        );
        let name = cst.node(parens).unwrap().children()[1];
        assert_eq!(cst.tree(name).unwrap().to_string(), "Identifier \"A\"");
    }

    #[test]
    fn missing_closers_are_annotations_and_stray_closers_remain_leaves() {
        let cst = group(lex("([)]{"));
        assert_eq!(
            cst.tree(cst.root()).unwrap().to_string(),
            concat!(
                "Root\n",
                "  Group(Parenthesis)\n",
                "    OpenParen \"(\"\n",
                "    Group(Bracket) (missing closer)\n",
                "      OpenBracket \"[\"\n",
                "    CloseParen \")\"\n",
                "  CloseBracket \"]\"\n",
                "  Group(Brace) (missing closer)\n",
                "    OpenBrace \"{\"",
            )
        );
    }

    #[test]
    fn empty_and_trivia_only_roots_are_not_marked_as_incomplete() {
        let empty = group(lex(""));
        assert_eq!(empty.tree(empty.root()).unwrap().to_string(), "Root");
        let trivia = group(lex(" // café\r\n"));
        assert_eq!(
            trivia.tree(trivia.root()).unwrap().to_string(),
            concat!(
                "Root\n",
                "  Trivia \" \"\n",
                "  Trivia \"// café\"\n",
                "  Trivia \"\\r\\n\"",
            )
        );
    }

    #[test]
    fn unicode_is_readable_and_control_characters_cannot_split_token_lines() {
        let cst = group(lex("\"é🦀\" \t\r\n\u{1b}"));
        let rendered = cst.tree(cst.root()).unwrap().to_string();
        assert_eq!(
            rendered,
            r#"Root
  StringLiteral "\"é🦀\""
  Trivia " \t\r\n"
  Invalid "\u{1b}""#
        );
        assert_eq!(rendered.lines().count(), cst.tokens().len() + 1);
    }

    #[test]
    fn token_labels_cover_fixed_vocabulary_and_payload_categories() {
        for (source, expected) in [
            ("::", "ColonColon \"::\""),
            (":", "Colon \":\""),
            ("..", "DotDot \"..\""),
            (".", "Dot \".\""),
            ("->", "Arrow \"->\""),
            ("/", "Slash \"/\""),
            ("!", "Bang \"!\""),
            ("&", "Ampersand \"&\""),
            ("|", "Pipe \"|\""),
            (",", "Comma \",\""),
            (";", "Semicolon \";\""),
            ("(", "OpenParen \"(\""),
            (")", "CloseParen \")\""),
            ("{", "OpenBrace \"{\""),
            ("}", "CloseBrace \"}\""),
            ("[", "OpenBracket \"[\""),
            ("]", "CloseBracket \"]\""),
            ("=", "Equals \"=\""),
            ("<", "LessThan \"<\""),
            (">", "GreaterThan \">\""),
            ("def", "Def \"def\""),
            ("let", "Let \"let\""),
            ("type", "Type \"type\""),
            ("_A2", "Identifier \"_A2\""),
            (r#""a\n""#, r#"StringLiteral "\"a\\n\"""#),
            ("12", "Integer \"12\""),
            ("1.20", "Decimal \"1.20\""),
            ("+", "Plus \"+\""),
            ("-", "Minus \"-\""),
            ("*", "Star \"*\""),
            ("%", "Percent \"%\""),
            ("^", "Caret \"^\""),
            ("&&", "AmpersandAmpersand \"&&\""),
            ("||", "PipePipe \"||\""),
            ("==", "EqualsEquals \"==\""),
            ("!=", "BangEquals \"!=\""),
            ("<=", "LessThanEquals \"<=\""),
            (">=", "GreaterThanEquals \">=\""),
            ("/*x*/", "Trivia \"/*x*/\""),
            ("@", "Invalid \"@\""),
        ] {
            let cst = group(lex(source));
            assert_eq!(cst.tokens().len(), 1, "{source:?}");
            let token = cst.token_id(0).unwrap();
            assert_eq!(cst.tree(token).unwrap().to_string(), expected, "{source:?}");
        }
    }

    #[test]
    fn out_of_range_ids_are_rejected() {
        let cst = group(lex("(A)"));
        let mut other = Source::new("");
        let mut out_of_range = None;
        for _ in 0..=cst.source().span_count() {
            out_of_range = other.alloc_span(Span { start: 0, end: 0 });
        }
        assert!(cst.tree(out_of_range.unwrap()).is_none());
    }

    #[test]
    fn formatting_is_repeatable_and_does_not_change_source_ids_or_diagnostics() {
        let source = "(@ \"\\q\" /* unfinished";
        let cst = group(lex(source));
        let diagnostics = cst.diagnostics().to_vec();
        let span_count = cst.source().span_count();
        let ids = cst.node(cst.root()).unwrap().children().to_vec();
        let view = cst.tree(cst.root()).unwrap();
        let first = view.to_string();
        assert_eq!(view.to_string(), first);
        assert!(first.contains("Invalid \"@\""));
        assert!(first.contains("Trivia \"/* unfinished\""));
        assert!(first.contains("(missing closer)"));
        assert_eq!(cst.source().text(), source);
        assert_eq!(cst.source().span_count(), span_count);
        assert_eq!(cst.node(cst.root()).unwrap().children(), ids);
        assert_eq!(cst.diagnostics(), diagnostics);
    }

    /// Discards streamed output while counting bytes and actual line breaks.
    #[derive(Default)]
    struct Count {
        bytes: usize,
        newlines: usize,
    }

    impl Write for Count {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            self.bytes += text.len();
            self.newlines += text.bytes().filter(|byte| *byte == b'\n').count();
            Ok(())
        }
    }

    #[test]
    fn deep_complete_and_incomplete_trees_stream_without_recursive_traversal() {
        let depth = 4096;
        for source in [
            format!("{}A{}", "(".repeat(depth), ")".repeat(depth)),
            format!("{}A", "(".repeat(depth)),
        ] {
            let cst = group(lex(source));
            let mut output = Count::default();
            write!(&mut output, "{}", cst.tree(cst.root()).unwrap()).unwrap();
            let node_count = cst.source().span_count() - cst.tokens().len();
            assert_eq!(output.newlines + 1, node_count + cst.tokens().len());
            assert!(output.bytes > depth * depth);
        }
    }

    /// Fails on a chosen write call to verify immediate error propagation.
    struct FailAfter {
        allowed: usize,
        calls: usize,
    }

    impl Write for FailAfter {
        fn write_str(&mut self, _: &str) -> fmt::Result {
            self.calls += 1;
            if self.calls > self.allowed {
                Err(fmt::Error)
            } else {
                Ok(())
            }
        }
    }

    #[test]
    fn writer_errors_stop_formatting_immediately() {
        let cst = group(lex("(A [B]) tail"));
        for allowed in [0, 1, 5, 20] {
            let mut output = FailAfter { allowed, calls: 0 };
            assert!(write!(&mut output, "{}", cst.tree(cst.root()).unwrap()).is_err());
            assert_eq!(output.calls, allowed + 1);
        }
    }

    #[test]
    fn debug_output_remains_compact_and_does_not_expose_source_text() {
        let cst = group(lex("(private_source)"));
        let view = cst.tree(cst.root()).unwrap();
        for summary in [format!("{cst:?}"), format!("{view:?}")] {
            assert!(!summary.contains("private_source"));
            assert!(!summary.contains("Span"));
            assert!(!summary.contains("Group(Parenthesis)"));
        }
        assert!(format!("{view:?}").starts_with("RenderedTree { start: CstId("));
        assert!(view.to_string().contains("Identifier \"private_source\""));
    }
}
