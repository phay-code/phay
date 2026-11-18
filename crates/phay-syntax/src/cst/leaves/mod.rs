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
mod tests;
