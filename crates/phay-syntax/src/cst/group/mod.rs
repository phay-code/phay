//! Recovering delimiter grouping with explicit stacks and bottom-up allocation.
//!
//! Per-kind opener indices locate matching ancestors without searching the whole
//! stack for each stray closer. Recovery preserves every real token as a leaf.

use super::{Cst, CstKind, CstNode};
use crate::Lexed;
use crate::diagnostic::{Diagnostic, DiagnosticKind, merge_diagnostics};
use crate::source::{CstId, Source, Span};
use crate::token::{DELIMITERS, Delimiter};

/// Builds a lossless CST by grouping parentheses, brackets, and braces.
///
/// Consumes the lexical result without cloning its source or tokens. Original
/// token IDs, spans, and lexical diagnostics are preserved. Groups include their
/// delimiter tokens and all intervening tokens, even trivia or invalid input.
/// No grammar parsing is performed; `<` and `>` remain ordinary operator leaves.
///
/// The root covers the whole source, including leading/trailing trivia and empty
/// input. Complete group spans include both delimiters. Building the tree does
/// not recurse through nesting.
///
/// # Recovery
///
/// Unbalanced input also produces a tree:
///
/// - A closer matching an outer group finishes intervening groups as incomplete
///   before closing the matching group. `([)` contains an incomplete bracket
///   group inside a complete parenthesis group.
/// - A closer with no matching open group stays a leaf in the current group or
///   root. In `([)]`, the final `]` is a stray root leaf.
/// - EOF finishes remaining groups as incomplete, retaining trailing trivia.
///
/// No source tokens are synthesized. Incomplete groups expose no closing token
/// through [`CstNode::closing_delimiter`].
///
/// Incomplete groups end just before the ancestor's closer, or at EOF. Each gets
/// a missing-closer diagnostic at that insertion position, referring to its
/// opener. Stray-closer diagnostics cover the real token. Recovery uses delimiter
/// nesting only, without indentation or guesses about the author's intent.
///
/// Read lexical and delimiter errors through [`Cst::diagnostics`], which defines
/// their source ordering. Lexical errors do not prevent grouping.
///
/// # Examples
///
/// ```
/// use phay_syntax::{cst::CstKind, group, lex, token::{Delimiter, Token}};
///
/// let tree = group(lex(" (Int | [Bool]) "));
/// let root = tree.node(tree.root()).unwrap();
/// let parens = root.children()[1]; // Leading whitespace is a separate child.
/// assert_eq!(
///     tree.node(parens).unwrap().kind(),
///     CstKind::Group(Delimiter::Parenthesis),
/// );
/// assert_eq!(tree.source().slice(parens), Some("(Int | [Bool])"));
/// assert_eq!(tree.source().slice(tree.root()), Some(" (Int | [Bool]) "));
///
/// let unbalanced = group(lex("([)"));
/// let parens = unbalanced.node(unbalanced.root()).unwrap().children()[0];
/// let brackets = unbalanced.node(parens).unwrap().children()[1];
/// assert_eq!(unbalanced.node(brackets).unwrap().closing_delimiter(), None);
/// assert_eq!(unbalanced.source().slice(brackets), Some("["));
/// assert_eq!(unbalanced.diagnostics().len(), 1);
///
/// let stray = group(lex("([)]"));
/// let last = *stray.node(stray.root()).unwrap().children().last().unwrap();
/// assert_eq!(stray.token(last), Some(&Token::CloseBracket));
/// assert_eq!(stray.diagnostics().len(), 2); // Missing ']' inside, then a stray ']'.
/// ```
pub fn group(lexed: Lexed) -> Cst {
    let (mut source, tokens, lexical_diagnostics) = lexed.into_parts();
    let token_count = tokens.len();
    let mut nodes = Vec::new();
    let mut open = OpenGroups::new();
    let mut root_children = Vec::new();
    let mut grouping_diagnostics = Vec::new();

    for (index, token) in tokens.iter().enumerate() {
        let id = source.id(index).expect("each token must have a span");
        if let Some(delimiter) = Delimiter::from_opening(token) {
            open.push(Frame {
                delimiter,
                children: vec![id],
            });
        } else if let Some(delimiter) = Delimiter::from_closing(token) {
            let span = source.span(id).unwrap();
            if let Some(index) = open.matching_index(delimiter) {
                while open.frames.len() > index + 1 {
                    let frame = open.pop().unwrap();
                    let group = finish_group(
                        &mut source,
                        &mut nodes,
                        &mut grouping_diagnostics,
                        token_count,
                        frame,
                        None,
                        span.start,
                    );
                    append_child(&mut open.frames, &mut root_children, group);
                }
                let frame = open.pop().unwrap();
                debug_assert_eq!(frame.delimiter, delimiter);
                let group = finish_group(
                    &mut source,
                    &mut nodes,
                    &mut grouping_diagnostics,
                    token_count,
                    frame,
                    Some(id),
                    span.end,
                );
                append_child(&mut open.frames, &mut root_children, group);
            } else {
                grouping_diagnostics.push(Diagnostic {
                    kind: DiagnosticKind::UnexpectedClosingDelimiter { delimiter },
                    span,
                });
                append_child(&mut open.frames, &mut root_children, id);
            }
        } else {
            append_child(&mut open.frames, &mut root_children, id);
        }
    }

    let end = source.text().len();
    while let Some(frame) = open.pop() {
        let group = finish_group(
            &mut source,
            &mut nodes,
            &mut grouping_diagnostics,
            token_count,
            frame,
            None,
            end,
        );
        append_child(&mut open.frames, &mut root_children, group);
    }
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
        diagnostics: merge_diagnostics(lexical_diagnostics, grouping_diagnostics),
    }
}

/// An open group. Its first child is the real opener; nested groups and ordinary
/// tokens accumulate in source order until completion or recovery.
struct Frame {
    /// The pair required to complete this frame.
    delimiter: Delimiter,
    /// Direct token/node IDs, including the opener but not yet a closer.
    children: Vec<CstId>,
}

/// Open frames plus per-kind indices into that stack. The last index for a kind
/// is its innermost opener; all indices are removed as their frames are popped.
/// This avoids repeated full-stack searches on deeply nested malformed input.
struct OpenGroups {
    /// Open groups in nesting order, outermost first.
    frames: Vec<Frame>,
    /// One index stack per fixed pair, derived from the delimiter table.
    indices: Vec<(Delimiter, Vec<usize>)>,
}

impl OpenGroups {
    /// Starts with no open groups and an empty index stack for each fixed pair.
    fn new() -> Self {
        Self {
            frames: Vec::new(),
            indices: DELIMITERS
                .iter()
                .map(|(kind, _, _)| (*kind, Vec::new()))
                .collect(),
        }
    }

    /// Records an opener in both nesting order and its per-kind index stack.
    fn push(&mut self, frame: Frame) {
        let (_, indices) = self
            .indices
            .iter_mut()
            .find(|(kind, _)| *kind == frame.delimiter)
            .unwrap();
        indices.push(self.frames.len());
        self.frames.push(frame);
    }

    /// Removes the innermost frame and its per-kind index, if any frame is open.
    fn pop(&mut self) -> Option<Frame> {
        let frame = self.frames.pop()?;
        let (_, indices) = self
            .indices
            .iter_mut()
            .find(|(kind, _)| *kind == frame.delimiter)
            .unwrap();
        let index = indices.pop();
        debug_assert_eq!(index, Some(self.frames.len()));
        Some(frame)
    }

    /// Finds the innermost matching opener, or `None` for a stray closer.
    fn matching_index(&self, delimiter: Delimiter) -> Option<usize> {
        self.indices
            .iter()
            .find(|(kind, _)| *kind == delimiter)
            .unwrap()
            .1
            .last()
            .copied()
    }
}

/// Finishes one popped frame at `end`, attaching only a real closing token.
/// Without a closer, emits one missing-closer diagnostic at the insertion point.
/// The end is the closer's end, an ancestor closer's start, or EOF. Existing
/// children end at the closer's start or at the incomplete-group boundary.
fn finish_group(
    source: &mut Source,
    nodes: &mut Vec<CstNode>,
    diagnostics: &mut Vec<Diagnostic>,
    token_count: usize,
    mut frame: Frame,
    closing: Option<CstId>,
    end: usize,
) -> CstId {
    let opening = source.span(frame.children[0]).unwrap();
    if let Some(closing) = closing {
        frame.children.push(closing);
    } else {
        diagnostics.push(Diagnostic {
            kind: DiagnosticKind::MissingClosingDelimiter {
                delimiter: frame.delimiter,
                opening,
            },
            span: Span { start: end, end },
        });
    }
    debug_assert_eq!(
        source.span(*frame.children.last().unwrap()).unwrap().end,
        end
    );
    append_node(
        source,
        nodes,
        token_count,
        CstNode {
            kind: CstKind::Group(frame.delimiter),
            children: frame.children,
            closing,
        },
        Span {
            start: opening.start,
            end,
        },
    )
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
mod tests;
