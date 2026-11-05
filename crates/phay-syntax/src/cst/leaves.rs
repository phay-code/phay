//! Source-ordered leaf traversal using a stack of borrowed child iterators.
//!
//! Each frame remembers the unvisited siblings at one nesting level. Descending
//! borrows another child slice instead of copying all its IDs onto the stack.

use std::fmt;
use std::iter::FusedIterator;
use std::slice;

use super::Cst;
use crate::source::CstId;

/// Source-ordered token IDs for a tree, subtree, or token, from [`Cst::leaves`].
///
/// Includes real delimiter tokens, trivia, and invalid input, but never node IDs
/// or synthesized missing closers. Starting at a token yields that token once;
/// starting at an empty root yields nothing. Use [`Cst::token`] and
/// [`Cst::source`] to inspect each token and its original text or span.
///
/// Traversal is lazy and nonrecursive, with auxiliary storage proportional to
/// nesting depth, not the number of siblings. It borrows the tree without cloning
/// tokens or changing source spans. Dropping a partially consumed iterator does
/// not visit its remaining leaves. Once exhausted, it keeps returning `None`.
pub struct Leaves<'a> {
    /// The immutable tree; all pending child slices and yielded IDs belong here.
    cst: &'a Cst,
    /// Unvisited children at each active nesting level, outermost first. A child
    /// is consumed from its parent's iterator before its own children are pushed.
    pending: Vec<slice::Iter<'a, CstId>>,
    /// The one pending leaf when traversal starts at a token. Mutually exclusive
    /// with a nonempty child-iterator stack; taken on the first `next` call.
    token: Option<CstId>,
}

impl<'a> Leaves<'a> {
    /// Checks the starting index and borrows only its direct children. Descendant
    /// traversal is deferred to `next`; invalid starting indices return `None`.
    pub(super) fn new(cst: &'a Cst, id: CstId) -> Option<Self> {
        let (pending, token) = if let Some(node) = cst.node(id) {
            (vec![node.children().iter()], None)
        } else {
            cst.token(id)?;
            (Vec::new(), Some(id))
        };
        Some(Self {
            cst,
            pending,
            token,
        })
    }
}

impl Iterator for Leaves<'_> {
    type Item = CstId;

    fn next(&mut self) -> Option<Self::Item> {
        if let Some(token) = self.token.take() {
            return Some(token);
        }
        while let Some(children) = self.pending.last_mut() {
            let Some(&child) = children.next() else {
                self.pending.pop();
                continue;
            };
            if let Some(node) = self.cst.node(child) {
                self.pending.push(node.children().iter());
            } else {
                debug_assert!(self.cst.token(child).is_some());
                return Some(child);
            }
        }
        None
    }
}

impl FusedIterator for Leaves<'_> {}

impl fmt::Debug for Leaves<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Formatting child iterators would dump all remaining sibling IDs.
        f.debug_struct("Leaves")
            .field("depth", &self.pending.len())
            .field("token", &self.token)
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use std::iter::FusedIterator;

    use crate::cst::Cst;
    use crate::source::{CstId, Source, Span};
    use crate::{group, lex};

    /// Reconstructs one subtree through its leaves, not its enclosing span.
    fn reconstruct(tree: &Cst, id: CstId) -> String {
        tree.leaves(id)
            .unwrap()
            .map(|leaf| tree.source().slice(leaf).unwrap())
            .collect()
    }

    /// Checks small fixtures at every starting ID against original token IDs and
    /// spans. Also verifies traversal does not change diagnostics or allocate IDs.
    fn assert_traversals(text: &str) {
        let tree = group(lex(text));
        let span_count = tree.source().span_count();
        let diagnostics = tree.diagnostics().to_vec();
        let original_ids: Vec<_> = (0..tree.tokens().len())
            .map(|index| tree.token_id(index).unwrap())
            .collect();
        assert_eq!(
            tree.leaves(tree.root()).unwrap().collect::<Vec<_>>(),
            original_ids
        );
        for index in 0..span_count {
            let start = tree.source().id(index).unwrap();
            let span = tree.source().span(start).unwrap();
            let expected: Vec<_> = original_ids
                .iter()
                .copied()
                .filter(|id| {
                    let token_span = tree.source().span(*id).unwrap();
                    span.start <= token_span.start && token_span.end <= span.end
                })
                .collect();
            let leaves: Vec<_> = tree.leaves(start).unwrap().collect();
            assert_eq!(leaves, expected);
            assert!(leaves.iter().all(|id| tree.token(*id).is_some()));
            assert_eq!(
                reconstruct(&tree, start),
                tree.source().slice(start).unwrap()
            );
        }
        assert_eq!(reconstruct(&tree, tree.root()), text);
        assert_eq!(tree.source().span_count(), span_count);
        assert_eq!(tree.diagnostics(), diagnostics);
    }

    /// Checks the public fused-iterator guarantee for an already exhausted walk.
    fn assert_exhausted(mut leaves: impl FusedIterator<Item = CstId>) {
        assert_eq!(leaves.next(), None);
        assert_eq!(leaves.next(), None);
    }

    #[test]
    fn roots_and_subtrees_preserve_all_original_leaves_and_text() {
        for text in [
            "",
            " \t// café\r\n",
            "()[]{}",
            " (a [\"é🦀\"] /* comment */) tail\n",
            "([)]",
            " ([x) ] {é /* tail",
            "(@ \"\\q\"",
        ] {
            assert_traversals(text);
        }
    }

    #[test]
    fn nested_group_walks_exclude_parent_tokens_and_adjacent_siblings() {
        let tree = group(lex(" (a [b]) tail"));
        let root = tree.node(tree.root()).unwrap();
        let parens_id = root.children()[1];
        let parens = tree.node(parens_id).unwrap();
        let brackets_id = parens.children()[3];
        let spellings: Vec<_> = tree
            .leaves(parens_id)
            .unwrap()
            .map(|id| tree.source().slice(id).unwrap())
            .collect();
        assert_eq!(spellings, ["(", "a", " ", "[", "b", "]", ")"]);
        assert_eq!(reconstruct(&tree, brackets_id), "[b]");
    }

    #[test]
    fn incomplete_groups_yield_no_synthetic_closers() {
        let tree = group(lex(" ([x) ] {é /* tail"));
        let root = tree.node(tree.root()).unwrap();
        let parens_id = root.children()[1];
        let brackets_id = tree.node(parens_id).unwrap().children()[1];
        let braces_id = root.children()[5];
        assert_eq!(tree.node(brackets_id).unwrap().closing_delimiter(), None);
        assert_eq!(tree.node(braces_id).unwrap().closing_delimiter(), None);
        assert_eq!(reconstruct(&tree, brackets_id), "[x");
        assert_eq!(reconstruct(&tree, parens_id), "([x)");
        assert_eq!(reconstruct(&tree, root.children()[3]), "]");
        assert_eq!(reconstruct(&tree, braces_id), "{é /* tail");
    }

    #[test]
    fn each_token_is_a_single_leaf_and_empty_roots_are_exhausted() {
        let tree = group(lex("() @ \"é\""));
        for index in 0..tree.tokens().len() {
            let id = tree.token_id(index).unwrap();
            let mut leaves = tree.leaves(id).unwrap();
            assert_eq!(leaves.next(), Some(id));
            assert_exhausted(leaves);
        }
        let empty = group(lex(""));
        assert_exhausted(empty.leaves(empty.root()).unwrap());
        let mut all = tree.leaves(tree.root()).unwrap();
        assert_eq!(all.by_ref().count(), tree.tokens().len());
        assert_exhausted(all);
    }

    #[test]
    fn out_of_range_starting_ids_are_rejected() {
        let tree = group(lex("(x)"));
        // Foreign IDs are used only to manufacture an out-of-range index. Valid
        // foreign indices are deliberately not detected by the source-local API.
        let mut other = Source::new("");
        let mut out_of_range = None;
        for _ in 0..=tree.source().span_count() {
            out_of_range = other.alloc_span(Span { start: 0, end: 0 });
        }
        let out_of_range = out_of_range.unwrap();
        assert_eq!(out_of_range.index(), tree.source().span_count());
        assert!(tree.leaves(out_of_range).is_none());
        assert!(tree.leaves(tree.root()).is_some());
        assert!(tree.leaves(tree.token_id(0).unwrap()).is_some());
    }

    #[test]
    fn wide_nodes_keep_one_child_iterator_per_level_not_all_pending_ids() {
        for (text, depth) in [
            ("x ".repeat(4096), 1),
            (format!("({})", "x ".repeat(4096)), 2),
        ] {
            let tree = group(lex(text));
            let mut leaves = tree.leaves(tree.root()).unwrap();
            assert_eq!(leaves.pending.len(), 1);
            let mut count = 0;
            let mut peak_depth = 0;
            while let Some(id) = leaves.next() {
                assert_eq!(id.index(), count);
                assert!(leaves.pending.len() <= depth);
                peak_depth = peak_depth.max(leaves.pending.len());
                count += 1;
            }
            assert_eq!(count, tree.tokens().len());
            assert_eq!(peak_depth, depth);
            assert!(leaves.pending.is_empty());
            assert_exhausted(leaves);
        }
    }

    #[test]
    fn deep_complete_and_incomplete_trees_walk_and_drop_without_recursion() {
        let depth = 4096;
        for text in [
            format!("{}x{}", "(".repeat(depth), ")".repeat(depth)),
            format!("{}x", "(".repeat(depth)),
        ] {
            let tree = group(lex(text));
            let mut leaves = tree.leaves(tree.root()).unwrap();
            let mut count = 0;
            let mut peak_depth = 0;
            while let Some(id) = leaves.next() {
                assert_eq!(id.index(), count);
                count += 1;
                peak_depth = peak_depth.max(leaves.pending.len());
            }
            assert_eq!(count, tree.tokens().len());
            assert_eq!(peak_depth, depth + 1);
            assert_exhausted(leaves);

            let mut partial = tree.leaves(tree.root()).unwrap();
            assert_eq!(partial.nth(depth), tree.token_id(depth));
            assert_eq!(partial.pending.len(), depth + 1);
            drop(partial);
            drop(tree);
        }
    }

    #[test]
    fn debug_output_is_shallow_and_does_not_advance_traversal() {
        let tree = group(lex("(private_source)"));
        let mut leaves = tree.leaves(tree.root()).unwrap();
        let summary = format!("{leaves:?}");
        assert!(summary.contains("depth: 1"));
        assert!(!summary.contains("private_source"));
        assert!(!summary.contains("Span"));
        assert_eq!(leaves.next(), tree.token_id(0));
    }
}
