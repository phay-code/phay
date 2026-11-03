//! Strict delimiter grouping with an explicit stack and bottom-up node allocation.
//!
//! Validate nesting before consuming lexical output: rejection must return its
//! original span table, without entries for partially constructed nodes.

use super::{Cst, CstKind, CstNode};
use crate::Lexed;
use crate::source::{CstId, Source, Span};
use crate::token::{Delimiter, Token};

/// Builds a lossless CST from well-nested parentheses, brackets, and braces.
///
/// Consumes the lexical result without cloning its source or tokens. Original
/// token IDs, spans, and lexical diagnostics are preserved. Groups include their
/// delimiter tokens and all intervening tokens, even trivia or invalid input.
/// No grammar parsing is performed; `<` and `>` remain ordinary operator leaves.
///
/// Construction uses an explicit stack, not recursion. The root covers the whole
/// source, including leading/trailing trivia and empty input. Node spans are
/// appended after token spans, with each complete group covering both delimiters.
///
/// # Errors
///
/// Returns the original [`Lexed`] unchanged if a closer has no matching innermost
/// opener or EOF leaves any group open. Lexical errors alone do not reject
/// grouping. Delimiter recovery and grouping diagnostic emission are not yet
/// implemented.
///
/// ```
/// use phay_syntax::{cst::CstKind, group, lex, token::Delimiter};
///
/// let tree = group(lex(" (Int | [Bool]) ")).unwrap();
/// let root = tree.node(tree.root()).unwrap();
/// let parens = root.children()[1]; // Leading whitespace is a separate child.
/// assert_eq!(tree.node(parens).unwrap().kind(), CstKind::Group(Delimiter::Parenthesis));
/// assert_eq!(tree.source().slice(parens), Some("(Int | [Bool])"));
/// assert_eq!(tree.source().slice(tree.root()), Some(" (Int | [Bool]) "));
///
/// let unbalanced = group(lex("([)]")).unwrap_err();
/// assert_eq!(unbalanced.source().text(), "([)]");
/// ```
pub fn group(lexed: Lexed) -> Result<Cst, Lexed> {
    if !is_balanced(lexed.tokens()) {
        return Err(lexed);
    }
    Ok(build_balanced(lexed))
}

/// Checks only real delimiter tokens, using the innermost opener for each closer.
/// No source/span entries are changed, including when nesting is malformed.
fn is_balanced(tokens: &[Token]) -> bool {
    let mut stack = Vec::new();
    for token in tokens {
        if let Some(delimiter) = Delimiter::from_opening(token) {
            stack.push(delimiter);
        } else if let Some(delimiter) = Delimiter::from_closing(token)
            && stack.pop() != Some(delimiter)
        {
            return false;
        }
    }
    stack.is_empty()
}

/// An open group. The first child is its real opener; completed nested groups
/// and ordinary tokens are appended in source order until its closer arrives.
struct Frame {
    /// The delimiter kind validated by `is_balanced`.
    delimiter: Delimiter,
    /// Direct token/node references, including the opener but not yet the closer.
    children: Vec<CstId>,
}

/// Builds an already-validated stream. Token storage is unchanged, and each
/// closed frame is allocated once before being attached to its parent.
fn build_balanced(lexed: Lexed) -> Cst {
    let (mut source, tokens, diagnostics) = lexed.into_parts();
    let token_count = tokens.len();
    let mut nodes = Vec::new();
    let mut frames = Vec::<Frame>::new();
    let mut root_children = Vec::new();

    for (index, token) in tokens.iter().enumerate() {
        let id = source.id(index).expect("each token must have a span");
        if let Some(delimiter) = Delimiter::from_opening(token) {
            frames.push(Frame {
                delimiter,
                children: vec![id],
            });
        } else if let Some(delimiter) = Delimiter::from_closing(token) {
            let mut frame = frames.pop().expect("nesting was validated before building");
            debug_assert_eq!(frame.delimiter, delimiter);
            let start = source.span(frame.children[0]).unwrap().start;
            let end = source.span(id).unwrap().end;
            frame.children.push(id);
            let group = append_node(
                &mut source,
                &mut nodes,
                token_count,
                CstNode {
                    kind: CstKind::Group(delimiter),
                    children: frame.children,
                    closing: Some(id),
                },
                Span { start, end },
            );
            append_child(&mut frames, &mut root_children, group);
        } else {
            append_child(&mut frames, &mut root_children, id);
        }
    }

    debug_assert!(frames.is_empty());
    let end = source.text().len();
    let root = append_node(
        &mut source,
        &mut nodes,
        token_count,
        CstNode {
            kind: CstKind::Root,
            children: root_children,
            closing: None,
        },
        Span { start: 0, end },
    );
    Cst {
        source,
        tokens,
        nodes,
        root,
        diagnostics,
    }
}

/// Attaches one source-ordered child to the innermost frame, or the root if none
/// is open. References are moved, never recursively nested or duplicated.
fn append_child(frames: &mut [Frame], root_children: &mut Vec<CstId>, child: CstId) {
    match frames.last_mut() {
        Some(frame) => frame.children.push(child),
        None => root_children.push(child),
    }
}

/// Appends exactly one node and its valid source span at the corresponding ID.
fn append_node(
    source: &mut Source,
    nodes: &mut Vec<CstNode>,
    token_count: usize,
    node: CstNode,
    span: Span,
) -> CstId {
    debug_assert_eq!(source.span_count(), token_count + nodes.len());
    let id = source
        .alloc_span(span)
        .expect("group and root spans must be valid UTF-8 ranges");
    nodes.push(node);
    id
}

#[cfg(test)]
mod tests {
    use super::group;
    use crate::cst::{Cst, CstKind};
    use crate::lex;
    use crate::source::Span;
    use crate::token::{Delimiter, Token};

    /// Walks the real root independently of the retained flat token vector.
    /// Also checks unique ownership, node extents, and complete delimiter metadata.
    fn assert_tree(tree: &Cst, text: &str) {
        assert_eq!(tree.source().text(), text);
        assert_eq!(
            tree.source().span(tree.root()),
            Some(Span {
                start: 0,
                end: text.len()
            }),
        );
        assert_eq!(tree.node(tree.root()).unwrap().kind(), CstKind::Root);
        assert_eq!(
            tree.source().span_count(),
            tree.tokens().len() + tree.nodes.len()
        );
        let mut seen = vec![false; tree.source().span_count()];
        let mut stack = vec![tree.root()];
        let mut leaves = Vec::new();
        let mut reconstructed = String::new();
        while let Some(id) = stack.pop() {
            assert!(!seen[id.index()], "repeated child or cycle at {id:?}");
            seen[id.index()] = true;
            let span = tree.source().span(id).unwrap();
            if let Some(node) = tree.node(id) {
                let mut end = span.start;
                for child in node.children() {
                    let child_span = tree.source().span(*child).unwrap();
                    assert_eq!(child_span.start, end);
                    end = child_span.end;
                }
                assert_eq!(end, span.end);
                match node.kind() {
                    CstKind::Root => {
                        assert_eq!(id, tree.root());
                        assert_eq!(node.opening_delimiter(), None);
                        assert_eq!(node.closing_delimiter(), None);
                    }
                    CstKind::Group(delimiter) => {
                        let opening = node.opening_delimiter().unwrap();
                        let closing = node.closing_delimiter().unwrap();
                        assert_eq!(tree.token(opening), Some(delimiter.opening_token()));
                        assert_eq!(tree.token(closing), Some(delimiter.closing_token()));
                        assert_eq!(node.children().last(), Some(&closing));
                    }
                }
                stack.extend(node.children().iter().rev().copied());
            } else {
                assert!(tree.token(id).is_some());
                leaves.push(id.index());
                reconstructed.push_str(tree.source().slice(id).unwrap());
            }
        }
        assert!(seen.into_iter().all(|visited| visited));
        assert_eq!(leaves, (0..tree.tokens().len()).collect::<Vec<_>>());
        assert_eq!(reconstructed, text);
    }

    #[test]
    fn empty_and_ungrouped_input_always_get_a_whole_source_root() {
        for text in ["", " \t// comment\r\n", "type A = Int < Bool >"] {
            let lexed = lex(text);
            let expected = lexed.tokens().to_vec();
            let tree = group(lexed).unwrap();
            assert_eq!(tree.tokens(), expected);
            assert_eq!(tree.nodes.len(), 1);
            assert_eq!(tree.root().index(), tree.tokens().len());
            assert_tree(&tree, text);
        }
    }

    #[test]
    fn adjacent_empty_groups_have_distinct_nodes_in_source_order() {
        let text = "()[]{}";
        let tree = group(lex(text)).unwrap();
        let root = tree.node(tree.root()).unwrap();
        assert_eq!(root.children().len(), 3);
        for (index, delimiter) in [Delimiter::Parenthesis, Delimiter::Bracket, Delimiter::Brace]
            .into_iter()
            .enumerate()
        {
            let id = root.children()[index];
            let node = tree.node(id).unwrap();
            assert_eq!(id.index(), 6 + index);
            assert_eq!(node.kind(), CstKind::Group(delimiter));
            assert_eq!(
                node.children(),
                [
                    tree.token_id(2 * index).unwrap(),
                    tree.token_id(2 * index + 1).unwrap()
                ],
            );
            assert_eq!(
                tree.source().span(id),
                Some(Span {
                    start: 2 * index,
                    end: 2 * index + 2
                })
            );
        }
        assert_eq!(tree.nodes.len(), 4);
        assert_tree(&tree, text);
    }

    #[test]
    fn mixed_nesting_allocates_complete_nodes_from_innermost_to_root() {
        let text = "{([x])}";
        let tree = group(lex(text)).unwrap();
        let bracket = tree.source().id(7).unwrap();
        let parens = tree.source().id(8).unwrap();
        let braces = tree.source().id(9).unwrap();
        assert_eq!(tree.root().index(), 10);
        assert_eq!(tree.node(tree.root()).unwrap().children(), [braces]);
        assert_eq!(
            tree.node(braces).unwrap().kind(),
            CstKind::Group(Delimiter::Brace)
        );
        assert_eq!(
            tree.node(parens).unwrap().kind(),
            CstKind::Group(Delimiter::Parenthesis)
        );
        assert_eq!(
            tree.node(bracket).unwrap().kind(),
            CstKind::Group(Delimiter::Bracket)
        );
        assert_eq!(tree.node(braces).unwrap().children()[1], parens);
        assert_eq!(tree.node(parens).unwrap().children()[1], bracket);
        assert_eq!(
            tree.token(tree.node(bracket).unwrap().children()[1]),
            Some(&Token::Identifier("x".into()))
        );
        assert_eq!(tree.source().slice(bracket), Some("[x]"));
        assert_eq!(tree.source().slice(parens), Some("([x])"));
        assert_eq!(tree.source().slice(braces), Some(text));
        assert_tree(&tree, text);
    }

    #[test]
    fn trivia_stays_inside_or_outside_groups_at_its_original_position() {
        let text = " // leading\n( /* inner */ x // trailing\n) // after\n";
        let tree = group(lex(text)).unwrap();
        let root = tree.node(tree.root()).unwrap();
        assert_eq!(root.children().len(), 7);
        let group_id = root.children()[3];
        assert_eq!(
            tree.source().slice(group_id),
            Some("( /* inner */ x // trailing\n)")
        );
        assert_eq!(
            tree.token(root.children()[1]),
            Some(&Token::Trivia("// leading".into()))
        );
        assert_eq!(
            tree.token(root.children()[5]),
            Some(&Token::Trivia("// after".into()))
        );
        assert_tree(&tree, text);
    }

    #[test]
    fn string_and_comment_delimiters_are_shielded_and_angles_remain_leaves() {
        let text = "([\"}])\" /* ([)] */ < >])";
        let tree = group(lex(text)).unwrap();
        assert_eq!(tree.nodes.len(), 3);
        assert!(
            tree.tokens()
                .contains(&Token::StringLiteral("\"}])\"".into()))
        );
        assert!(tree.tokens().contains(&Token::Trivia("/* ([)] */".into())));
        assert!(tree.tokens().contains(&Token::LessThan));
        assert!(tree.tokens().contains(&Token::GreaterThan));
        assert!(tree.diagnostics().is_empty());
        assert_tree(&tree, text);
    }

    #[test]
    fn lexical_errors_and_original_token_spans_survive_successful_grouping() {
        let text = "(@ \"\\q\")";
        let lexed = lex(text);
        let tokens = lexed.tokens().to_vec();
        let diagnostics = lexed.diagnostics().to_vec();
        let spans: Vec<_> = (0..tokens.len())
            .map(|index| {
                let id = lexed.token_id(index).unwrap();
                (id, lexed.source().span(id).unwrap())
            })
            .collect();
        let tree = group(lexed).unwrap();
        assert_eq!(diagnostics.len(), 2);
        assert_eq!(tree.tokens(), tokens);
        assert_eq!(tree.diagnostics(), diagnostics);
        for (id, span) in spans {
            assert_eq!(tree.token_id(id.index()), Some(id));
            assert_eq!(tree.source().span(id), Some(span));
        }
        assert_tree(&tree, text);
    }

    #[test]
    fn unbalanced_input_is_returned_without_discarding_or_allocating_lexical_data() {
        for text in ["(", ")", "(]", "([)]", "(x", "{ ()", "[] )", "(@]"] {
            let lexed = lex(text);
            let tokens = lexed.tokens().to_vec();
            let diagnostics = lexed.diagnostics().to_vec();
            let original_text = lexed.source().text().as_ptr();
            let spans: Vec<_> = (0..tokens.len())
                .map(|index| lexed.source().span(lexed.token_id(index).unwrap()).unwrap())
                .collect();
            let rejected = group(lexed).unwrap_err();
            assert_eq!(rejected.source().text(), text);
            assert_eq!(rejected.source().text().as_ptr(), original_text);
            assert_eq!(rejected.tokens(), tokens);
            assert_eq!(rejected.diagnostics(), diagnostics);
            assert_eq!(rejected.source().span_count(), tokens.len());
            for (index, span) in spans.into_iter().enumerate() {
                let id = rejected.token_id(index).unwrap();
                assert_eq!(id.index(), index);
                assert_eq!(rejected.source().span(id), Some(span));
            }
        }
    }

    #[test]
    fn deep_nesting_builds_and_drops_without_recursive_tree_ownership() {
        let depth = 4096;
        let text = format!("{}x{}", "(".repeat(depth), ")".repeat(depth));
        let tree = group(lex(text.clone())).unwrap();
        assert_eq!(tree.nodes.len(), depth + 1);
        let mut id = tree.node(tree.root()).unwrap().children()[0];
        let mut groups = 0;
        while let Some(node) = tree.node(id) {
            assert_eq!(node.kind(), CstKind::Group(Delimiter::Parenthesis));
            assert_eq!(node.children().len(), 3);
            assert!(node.closing_delimiter().is_some());
            groups += 1;
            id = node.children()[1];
        }
        assert_eq!(groups, depth);
        assert_eq!(tree.token(id), Some(&Token::Identifier("x".into())));
        assert_tree(&tree, &text);
        drop(tree);
    }
}
