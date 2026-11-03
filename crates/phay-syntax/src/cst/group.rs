//! Recovering delimiter grouping with explicit stacks and bottom-up allocation.
//!
//! Per-kind opener indices locate matching ancestors without searching the whole
//! stack for each stray closer. Recovery preserves every real token as a leaf.

use super::{Cst, CstKind, CstNode};
use crate::Lexed;
use crate::diagnostic::{Diagnostic, DiagnosticKind};
use crate::source::{CstId, Source, Span};
use crate::token::{DELIMITERS, Delimiter};

/// Builds a lossless CST by grouping parentheses, brackets, and braces.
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
/// Unbalanced input also produces a tree. A closer matching an outer group first
/// finishes intervening groups without closing tokens. A closer with no matching
/// open group stays a leaf in the current group (or root). EOF finishes all
/// remaining groups without closers. No source tokens are synthesized.
///
/// Incomplete groups end just before the ancestor's closer, or at EOF. Each gets
/// a missing-closer diagnostic at that insertion position, referring to its
/// opener. Stray-closer diagnostics cover the real token. Recovery uses delimiter
/// nesting only, without indentation or guesses about the author's intent.
///
/// Diagnostics are ordered by their primary span's starting byte. At the same
/// position, lexical errors come first; grouping errors keep recovery order
/// (innermost first when several groups finish together). Lexical error data and
/// the relative order of lexical errors are unchanged.
///
/// ```
/// use phay_syntax::{cst::CstKind, group, lex, token::Delimiter};
///
/// let tree = group(lex(" (Int | [Bool]) "));
/// let root = tree.node(tree.root()).unwrap();
/// let parens = root.children()[1]; // Leading whitespace is a separate child.
/// assert_eq!(tree.node(parens).unwrap().kind(), CstKind::Group(Delimiter::Parenthesis));
/// assert_eq!(tree.source().slice(parens), Some("(Int | [Bool])"));
/// assert_eq!(tree.source().slice(tree.root()), Some(" (Int | [Bool]) "));
///
/// let unbalanced = group(lex("([)"));
/// let parens = unbalanced.node(unbalanced.root()).unwrap().children()[0];
/// let brackets = unbalanced.node(parens).unwrap().children()[1];
/// assert_eq!(unbalanced.node(brackets).unwrap().closing_delimiter(), None);
/// assert_eq!(unbalanced.source().slice(brackets), Some("["));
/// assert_eq!(unbalanced.diagnostics().len(), 1);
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

/// Stably merges streams ordered by primary start byte, choosing lexical errors
/// first on ties. Scanning and recovery each emit nondecreasing positions, so no
/// sort is needed. Consumes both streams without changing diagnostic data or
/// allocating syntax IDs; when either is empty, reuses the other vector.
fn merge_diagnostics(lexical: Vec<Diagnostic>, grouping: Vec<Diagnostic>) -> Vec<Diagnostic> {
    debug_assert!(
        lexical
            .windows(2)
            .all(|pair| pair[0].span.start <= pair[1].span.start)
    );
    debug_assert!(
        grouping
            .windows(2)
            .all(|pair| pair[0].span.start <= pair[1].span.start)
    );
    if lexical.is_empty() {
        return grouping;
    }
    if grouping.is_empty() {
        return lexical;
    }

    let mut merged = Vec::with_capacity(lexical.len() + grouping.len());
    let mut lexical = lexical.into_iter().peekable();
    let mut grouping = grouping.into_iter().peekable();
    while let (Some(left), Some(right)) = (lexical.peek(), grouping.peek()) {
        if left.span.start <= right.span.start {
            merged.push(lexical.next().unwrap());
        } else {
            merged.push(grouping.next().unwrap());
        }
    }
    merged.extend(lexical);
    merged.extend(grouping);
    merged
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
mod tests {
    use proptest::prelude::*;

    use super::group;
    use crate::cst::{Cst, CstKind};
    use crate::diagnostic::{Diagnostic, DiagnosticKind};
    use crate::lex;
    use crate::source::Span;
    use crate::token::{Delimiter, Token};

    /// Walks the real root independently of the retained flat token vector.
    /// Also checks unique ownership, node extents, delimiter metadata, and
    /// diagnostic source order and byte boundaries; cross-checks public traversal.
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
            assert!(text.get(span.range()).is_some());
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
                        assert_eq!(span.start, tree.source().span(opening).unwrap().start);
                        assert!(span.start < span.end);
                        assert_eq!(tree.token(opening), Some(delimiter.opening_token()));
                        if let Some(closing) = node.closing_delimiter() {
                            assert_eq!(tree.token(closing), Some(delimiter.closing_token()));
                            assert_eq!(node.children().last(), Some(&closing));
                        }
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
        let walked: Vec<_> = tree
            .leaves(tree.root())
            .unwrap()
            .map(|id| id.index())
            .collect();
        assert_eq!(walked, leaves);
        for pair in tree.diagnostics().windows(2) {
            assert!(pair[0].span.start <= pair[1].span.start);
        }
        for diagnostic in tree.diagnostics() {
            assert!(text.get(diagnostic.span.range()).is_some());
            match diagnostic.kind {
                DiagnosticKind::MissingClosingDelimiter { delimiter, opening } => {
                    assert_eq!(
                        text.get(opening.range()),
                        Some(delimiter.opening_spelling())
                    );
                    assert!(opening.end <= diagnostic.span.start);
                    assert_eq!(diagnostic.span.start, diagnostic.span.end);
                }
                DiagnosticKind::UnexpectedClosingDelimiter { delimiter } => {
                    assert_eq!(
                        text.get(diagnostic.span.range()),
                        Some(delimiter.closing_spelling())
                    );
                }
                DiagnosticKind::UnterminatedString { opening }
                | DiagnosticKind::UnterminatedBlockComment { opening } => {
                    assert!(text.get(opening.range()).is_some());
                    assert!(opening.end <= diagnostic.span.start);
                }
                DiagnosticKind::UnrecognizedCharacter { .. }
                | DiagnosticKind::UnsupportedEscape { .. } => {}
            }
        }
    }

    /// Distinguishes grouping errors when checking preservation of lexical data.
    fn is_grouping_error(diagnostic: &Diagnostic) -> bool {
        matches!(
            diagnostic.kind,
            DiagnosticKind::MissingClosingDelimiter { .. }
                | DiagnosticKind::UnexpectedClosingDelimiter { .. }
        )
    }

    /// Checks grouping against the lexical data it consumes. Expected grouping
    /// errors are reconstructed from incomplete nodes and unclaimed closer leaves;
    /// stable sorting here is independent of the production diagnostic merge.
    fn assert_preserved(text: &str) -> Cst {
        let lexed = lex(text);
        let tokens = lexed.tokens().to_vec();
        let mut expected_diagnostics = lexed.diagnostics().to_vec();
        let spans: Vec<_> = (0..tokens.len())
            .map(|index| {
                let id = lexed.token_id(index).unwrap();
                (id, lexed.source().span(id).unwrap())
            })
            .collect();
        let text_pointer = lexed.source().text().as_ptr();
        let token_pointer = lexed.tokens().as_ptr();
        let tree = group(lexed);
        assert_eq!(tree.source().text().as_ptr(), text_pointer);
        assert_eq!(tree.tokens().as_ptr(), token_pointer);
        assert_eq!(tree.tokens(), tokens);
        for (id, span) in spans {
            assert_eq!(tree.token_id(id.index()), Some(id));
            assert_eq!(tree.source().span(id), Some(span));
        }
        assert_tree(&tree, text);

        let mut real_closers = vec![false; tokens.len()];
        let mut grouping_errors = Vec::new();
        for (index, node) in tree.nodes.iter().enumerate() {
            let id = tree.source().id(tokens.len() + index).unwrap();
            let span = tree.source().span(id).unwrap();
            let expected_leaves: Vec<_> = (0..tokens.len())
                .filter(|index| {
                    let token_span = tree.source().span(tree.token_id(*index).unwrap()).unwrap();
                    span.start <= token_span.start && token_span.end <= span.end
                })
                .collect();
            let actual_leaves: Vec<_> = tree.leaves(id).unwrap().map(|id| id.index()).collect();
            assert_eq!(actual_leaves, expected_leaves);
            let CstKind::Group(delimiter) = node.kind() else {
                continue;
            };
            if let Some(closing) = node.closing_delimiter() {
                assert!(!real_closers[closing.index()]);
                real_closers[closing.index()] = true;
            } else {
                let opening = tree
                    .source()
                    .span(node.opening_delimiter().unwrap())
                    .unwrap();
                grouping_errors.push(Diagnostic {
                    kind: DiagnosticKind::MissingClosingDelimiter { delimiter, opening },
                    span: Span {
                        start: span.end,
                        end: span.end,
                    },
                });
            }
        }
        for (index, token) in tokens.iter().enumerate() {
            if let Some(delimiter) = Delimiter::from_closing(token)
                && !real_closers[index]
            {
                grouping_errors.push(Diagnostic {
                    kind: DiagnosticKind::UnexpectedClosingDelimiter { delimiter },
                    span: tree.source().span(tree.token_id(index).unwrap()).unwrap(),
                });
            }
        }
        // At a shared boundary, incomplete groups finish innermost first. Use
        // opener positions rather than relying on arena or traversal order.
        grouping_errors.sort_by_key(|diagnostic| {
            let opening = match diagnostic.kind {
                DiagnosticKind::MissingClosingDelimiter { opening, .. } => opening.start,
                _ => 0,
            };
            (diagnostic.span.start, std::cmp::Reverse(opening))
        });
        expected_diagnostics.extend(grouping_errors);
        expected_diagnostics.sort_by_key(|diagnostic| diagnostic.span.start);
        assert_eq!(tree.diagnostics(), expected_diagnostics);
        tree
    }

    /// Literal test vocabulary, independent of production delimiter classifiers.
    const REFERENCE_PAIRS: [(u8, u8, Delimiter); 3] = [
        (b'(', b')', Delimiter::Parenthesis),
        (b'[', b']', Delimiter::Bracket),
        (b'{', b'}', Delimiter::Brace),
    ];

    /// Expected group extents and completion, in bottom-up allocation order.
    #[derive(Debug, PartialEq, Eq)]
    struct ExpectedGroup {
        delimiter: Delimiter,
        span: Span,
        closing: Option<Span>,
    }

    /// Projects only observable group metadata, without inferring expected groups
    /// from token classification or the production recovery stack.
    fn observed_groups(tree: &Cst) -> Vec<ExpectedGroup> {
        tree.nodes
            .iter()
            .enumerate()
            .filter_map(|(index, node)| {
                let CstKind::Group(delimiter) = node.kind() else {
                    return None;
                };
                let id = tree.source().id(tree.tokens().len() + index).unwrap();
                Some(ExpectedGroup {
                    delimiter,
                    span: tree.source().span(id).unwrap(),
                    closing: node
                        .closing_delimiter()
                        .map(|id| tree.source().span(id).unwrap()),
                })
            })
            .collect()
    }

    /// Recursive reference for delimiter-only input. A level returns before any
    /// ancestor's closer; the caller consumes its own closer or reports it missing.
    /// Unlike production, it has no frame arena or per-kind opener index. Use only
    /// on short bounded input, since recursion and ancestor searches are deliberate.
    fn reference_sequence(
        input: &[u8],
        cursor: &mut usize,
        ancestors: &[u8],
        groups: &mut Vec<ExpectedGroup>,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        while let Some(&byte) = input.get(*cursor) {
            if let Some(&(_, closing, delimiter)) = REFERENCE_PAIRS
                .iter()
                .find(|(opening, _, _)| *opening == byte)
            {
                let start = *cursor;
                *cursor += 1;
                let mut nested = ancestors.to_vec();
                nested.push(closing);
                reference_sequence(input, cursor, &nested, groups, diagnostics);
                let closing_span = if input.get(*cursor) == Some(&closing) {
                    let span = Span {
                        start: *cursor,
                        end: *cursor + 1,
                    };
                    *cursor += 1;
                    Some(span)
                } else {
                    diagnostics.push(missing(delimiter, start, *cursor));
                    None
                };
                groups.push(ExpectedGroup {
                    delimiter,
                    span: Span {
                        start,
                        end: *cursor,
                    },
                    closing: closing_span,
                });
            } else if ancestors.contains(&byte) {
                return;
            } else {
                let &(_, _, delimiter) = REFERENCE_PAIRS
                    .iter()
                    .find(|(_, closing, _)| *closing == byte)
                    .unwrap();
                diagnostics.push(unexpected(delimiter, *cursor));
                *cursor += 1;
            }
        }
    }

    /// Bounded spelling recipe. Delimiters in leaf strings/comments must not
    /// become groups; real groups are described independently of scanner output.
    #[derive(Clone, Debug)]
    enum BalancedInput {
        Leaf(&'static str),
        Group {
            pair: usize,
            children: Vec<BalancedInput>,
        },
    }

    impl BalancedInput {
        /// Emits source and expected group spans together. Newline separators
        /// prevent lexical merging, including after line-comment leaves.
        fn render(&self, text: &mut String, groups: &mut Vec<ExpectedGroup>) {
            match self {
                Self::Leaf(spelling) => text.push_str(spelling),
                Self::Group { pair, children } => {
                    let (opening, closing, delimiter) = REFERENCE_PAIRS[*pair];
                    let start = text.len();
                    text.push(char::from(opening));
                    for child in children {
                        child.render(text, groups);
                        text.push('\n');
                    }
                    let closing_start = text.len();
                    text.push(char::from(closing));
                    groups.push(ExpectedGroup {
                        delimiter,
                        span: Span {
                            start,
                            end: text.len(),
                        },
                        closing: Some(Span {
                            start: closing_start,
                            end: text.len(),
                        }),
                    });
                }
            }
        }
    }

    /// Limits recipe recursion and size while retaining empty groups, mixed
    /// nesting, sibling groups, UTF-8 literals, and delimiter shielding.
    fn balanced_input() -> impl Strategy<Value = BalancedInput> {
        prop::sample::select(vec![
            "name",
            "type",
            "0",
            "001.25",
            "<",
            ">",
            "\"é🦀 ([{}])\"",
            "/* ([)] /* nested */ */",
            "// ([)]\n",
            " ",
        ])
        .prop_map(BalancedInput::Leaf)
        .prop_recursive(4, 64, 4, |inner| {
            (0usize..3, prop::collection::vec(inner, 0..=4))
                .prop_map(|(pair, children)| BalancedInput::Group { pair, children })
        })
    }

    /// Includes arbitrary scalars, but biases toward delimiters and lexical
    /// transitions that can hide or expose them. Fragments are not expected tokens.
    fn malformed_source() -> impl Strategy<Value = String> {
        let fragment = prop_oneof![
            4 => prop::sample::select(vec![
                "(", ")", "[", "]", "{", "}", "([)]", "({[)", "name", "<", ">",
                "\"", "\\", "\\q", "\\\"", "\"é🦀\"", "//", "/*", "*/",
                "@", "é", "🦀", " ", "\t", "\r", "\n", "\r\n", "\0",
            ]).prop_map(str::to_owned),
            1 => any::<char>().prop_map(|character| character.to_string()),
        ];
        prop::collection::vec(fragment, 0..=64).prop_map(|fragments| fragments.concat())
    }

    proptest! {
        #[test]
        fn arbitrary_utf8_grouping_preserves_storage_diagnostics_and_leaves(
            characters in prop::collection::vec(any::<char>(), 0..=192),
        ) {
            let text: String = characters.into_iter().collect();
            assert_preserved(&text);
        }

        #[test]
        fn malformed_fragment_combinations_preserve_storage_diagnostics_and_leaves(
            text in malformed_source(),
        ) {
            assert_preserved(&text);
        }

        #[test]
        fn generated_balanced_groups_match_spelling_recipes(
            entries in prop::collection::vec(balanced_input(), 0..=8),
        ) {
            let mut text = String::new();
            let mut expected = Vec::new();
            for entry in entries {
                entry.render(&mut text, &mut expected);
                text.push('\n');
            }
            let tree = assert_preserved(&text);
            prop_assert!(tree.diagnostics().is_empty());
            prop_assert_eq!(observed_groups(&tree), expected);
        }

        #[test]
        fn repeated_grouping_is_deterministic(text in malformed_source()) {
            let first = assert_preserved(&text);
            let second = group(lex(text.as_str()));
            prop_assert_eq!(first.tokens(), second.tokens());
            prop_assert_eq!(first.diagnostics(), second.diagnostics());
            prop_assert_eq!(first.root(), second.root());
            prop_assert_eq!(first.source().span_count(), second.source().span_count());
            for index in 0..first.source().span_count() {
                let id = first.source().id(index).unwrap();
                prop_assert_eq!(first.source().span(id), second.source().span(id));
            }
            prop_assert_eq!(first.nodes.len(), second.nodes.len());
            for (left, right) in first.nodes.iter().zip(&second.nodes) {
                prop_assert_eq!(left.kind(), right.kind());
                prop_assert_eq!(left.children(), right.children());
                prop_assert_eq!(left.opening_delimiter(), right.opening_delimiter());
                prop_assert_eq!(left.closing_delimiter(), right.closing_delimiter());
            }
        }
    }

    #[test]
    fn all_delimiter_sequences_up_to_five_tokens_match_recursive_reference() {
        let alphabet = b"()[]{}";
        let mut cases = 0;
        for length in 0..=5 {
            for mut code in 0..alphabet.len().pow(length) {
                let mut text = String::new();
                for _ in 0..length {
                    text.push(char::from(alphabet[code % alphabet.len()]));
                    code /= alphabet.len();
                }
                let mut cursor = 0;
                let mut expected_groups = Vec::new();
                let mut expected_diagnostics = Vec::new();
                reference_sequence(
                    text.as_bytes(),
                    &mut cursor,
                    &[],
                    &mut expected_groups,
                    &mut expected_diagnostics,
                );
                assert_eq!(cursor, text.len());
                let tree = assert_preserved(&text);
                assert_eq!(
                    observed_groups(&tree),
                    expected_groups,
                    "groups for {text:?}"
                );
                assert_eq!(
                    tree.diagnostics(),
                    expected_diagnostics,
                    "errors for {text:?}"
                );
                cases += 1;
            }
        }
        assert_eq!(cases, 9331);
    }

    #[test]
    fn every_utf8_boundary_prefix_of_grouping_fixtures_is_lossless() {
        for text in [
            "type A = ({[\"é🦀\"] /* tail */}) // after\r\n",
            " ({[x) ] } @ [\"bad\\q\\\r\n(next)",
            "([{ /* nested /* 🦀 */ still open",
            "([\"escaped \\\" ) ]\" // ] )\r\n])",
            ")@]$({\"unfinished",
        ] {
            for end in text
                .char_indices()
                .map(|(index, _)| index)
                .chain(std::iter::once(text.len()))
            {
                assert_preserved(&text[..end]);
            }
        }
    }

    #[test]
    fn empty_and_ungrouped_input_always_get_a_whole_source_root() {
        for text in [
            "",
            " \t// comment\r\n",
            "/*é🦀*/\r\n",
            "type A = Int < Bool >",
        ] {
            let lexed = lex(text);
            let expected = lexed.tokens().to_vec();
            let tree = group(lexed);
            assert_eq!(tree.tokens(), expected);
            assert_eq!(tree.nodes.len(), 1);
            assert_eq!(tree.root().index(), tree.tokens().len());
            assert_tree(&tree, text);
        }
    }

    #[test]
    fn adjacent_empty_groups_have_distinct_nodes_in_source_order() {
        let text = "()[]{}";
        let tree = group(lex(text));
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
        let tree = group(lex(text));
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
        let tree = group(lex(text));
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
        let tree = group(lex(text));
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
        let tree = group(lexed);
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
    fn unbalanced_input_retains_original_source_tokens_spans_and_lexical_errors() {
        for text in [
            "(",
            ")",
            "(]",
            "([)]",
            "(x",
            "{ ()",
            "[] )",
            "(@]",
            "(é] \"\\q\"",
        ] {
            let lexed = lex(text);
            let tokens = lexed.tokens().to_vec();
            let diagnostics = lexed.diagnostics().to_vec();
            let original_text = lexed.source().text().as_ptr();
            let spans: Vec<_> = (0..tokens.len())
                .map(|index| lexed.source().span(lexed.token_id(index).unwrap()).unwrap())
                .collect();
            let tree = group(lexed);
            assert_eq!(tree.source().text().as_ptr(), original_text);
            assert_eq!(tree.tokens(), tokens);
            let retained: Vec<_> = tree
                .diagnostics()
                .iter()
                .filter(|diagnostic| !is_grouping_error(diagnostic))
                .copied()
                .collect();
            assert_eq!(retained, diagnostics);
            assert!(tree.diagnostics().len() > diagnostics.len());
            for (index, span) in spans.into_iter().enumerate() {
                let id = tree.token_id(index).unwrap();
                assert_eq!(id.index(), index);
                assert_eq!(tree.source().span(id), Some(span));
            }
            assert_tree(&tree, text);
        }
    }

    /// Expected missing-closer data for a one-byte fixed opener.
    fn missing(delimiter: Delimiter, opening: usize, position: usize) -> Diagnostic {
        Diagnostic {
            kind: DiagnosticKind::MissingClosingDelimiter {
                delimiter,
                opening: Span {
                    start: opening,
                    end: opening + 1,
                },
            },
            span: Span {
                start: position,
                end: position,
            },
        }
    }

    /// Expected unexpected-closer data for a one-byte fixed token.
    fn unexpected(delimiter: Delimiter, position: usize) -> Diagnostic {
        Diagnostic {
            kind: DiagnosticKind::UnexpectedClosingDelimiter { delimiter },
            span: Span {
                start: position,
                end: position + 1,
            },
        }
    }

    #[test]
    fn stray_closers_remain_root_leaves_with_one_diagnostic_each() {
        let text = ")] }";
        let tree = group(lex(text));
        assert_eq!(tree.nodes.len(), 1);
        assert_eq!(
            tree.diagnostics(),
            &[
                unexpected(Delimiter::Parenthesis, 0),
                unexpected(Delimiter::Bracket, 1),
                unexpected(Delimiter::Brace, 3),
            ],
        );
        assert_tree(&tree, text);
    }

    #[test]
    fn unmatched_closer_does_not_finish_the_current_group() {
        let text = "(]x)";
        let tree = group(lex(text));
        let group_id = tree.node(tree.root()).unwrap().children()[0];
        let node = tree.node(group_id).unwrap();
        assert_eq!(node.children().len(), 4);
        assert_eq!(tree.token(node.children()[1]), Some(&Token::CloseBracket));
        assert_eq!(node.closing_delimiter(), tree.token_id(3));
        assert_eq!(tree.source().slice(group_id), Some(text));
        assert_eq!(tree.diagnostics(), &[unexpected(Delimiter::Bracket, 1)]);
        assert_tree(&tree, text);
    }

    #[test]
    fn ancestor_closer_finishes_all_intervening_groups_before_its_token() {
        let text = "({[x)";
        let tree = group(lex(text));
        let parens_id = tree.node(tree.root()).unwrap().children()[0];
        let parens = tree.node(parens_id).unwrap();
        let braces_id = parens.children()[1];
        let braces = tree.node(braces_id).unwrap();
        let brackets_id = braces.children()[1];
        let brackets = tree.node(brackets_id).unwrap();
        assert_eq!(tree.source().slice(parens_id), Some(text));
        assert_eq!(tree.source().slice(braces_id), Some("{[x"));
        assert_eq!(tree.source().slice(brackets_id), Some("[x"));
        assert_eq!(parens.closing_delimiter(), tree.token_id(4));
        assert_eq!(braces.closing_delimiter(), None);
        assert_eq!(brackets.closing_delimiter(), None);
        assert_eq!(
            tree.diagnostics(),
            &[
                missing(Delimiter::Bracket, 2, 4),
                missing(Delimiter::Brace, 1, 4),
            ]
        );
        assert_tree(&tree, text);
    }

    #[test]
    fn recovery_uses_the_nearest_matching_opener_and_keeps_outer_groups_open() {
        let text = "([([x) y])";
        let tree = group(lex(text));
        let outer = tree
            .node(tree.node(tree.root()).unwrap().children()[0])
            .unwrap();
        let bracket = tree.node(outer.children()[1]).unwrap();
        let inner_id = bracket.children()[1];
        let inner = tree.node(inner_id).unwrap();
        let incomplete_id = inner.children()[1];
        assert!(outer.closing_delimiter().is_some());
        assert!(bracket.closing_delimiter().is_some());
        assert!(inner.closing_delimiter().is_some());
        assert_eq!(tree.node(incomplete_id).unwrap().closing_delimiter(), None);
        assert_eq!(tree.source().slice(inner_id), Some("([x)"));
        assert_eq!(tree.source().slice(incomplete_id), Some("[x"));
        assert_eq!(tree.diagnostics(), &[missing(Delimiter::Bracket, 3, 5)]);
        assert_tree(&tree, text);
    }

    #[test]
    fn crossed_closers_preserve_the_later_stray_closer_without_reopening_groups() {
        let text = "([)]";
        let tree = group(lex(text));
        let root = tree.node(tree.root()).unwrap();
        assert_eq!(root.children().len(), 2);
        assert_eq!(tree.source().slice(root.children()[0]), Some("([)"));
        assert_eq!(tree.token(root.children()[1]), Some(&Token::CloseBracket));
        assert_eq!(
            tree.diagnostics(),
            &[
                missing(Delimiter::Bracket, 1, 2),
                unexpected(Delimiter::Bracket, 3),
            ]
        );
        assert_tree(&tree, text);
    }

    #[test]
    fn eof_finishes_nested_groups_including_trailing_trivia_without_synthetic_leaves() {
        let text = "([x \n";
        let tree = group(lex(text));
        let parens_id = tree.node(tree.root()).unwrap().children()[0];
        let parens = tree.node(parens_id).unwrap();
        let brackets_id = parens.children()[1];
        assert_eq!(parens.closing_delimiter(), None);
        assert_eq!(tree.node(brackets_id).unwrap().closing_delimiter(), None);
        assert_eq!(tree.source().slice(parens_id), Some(text));
        assert_eq!(tree.source().slice(brackets_id), Some("[x \n"));
        assert_eq!(tree.tokens().len(), 4);
        assert_eq!(
            tree.diagnostics(),
            &[
                missing(Delimiter::Bracket, 1, text.len()),
                missing(Delimiter::Parenthesis, 0, text.len()),
            ]
        );
        assert_tree(&tree, text);
    }

    #[test]
    fn recovery_ignores_indentation_and_shields_broken_strings_and_comments() {
        for (text, expected) in [
            ("(\n  [x\n)", vec![missing(Delimiter::Bracket, 4, 7)]),
            ("(\"[\n)", vec![]),
            ("(/* ]", vec![missing(Delimiter::Parenthesis, 0, 5)]),
        ] {
            let lexed = lex(text);
            let lexical = lexed.diagnostics().to_vec();
            let tree = group(lexed);
            let retained: Vec<_> = tree
                .diagnostics()
                .iter()
                .filter(|diagnostic| !is_grouping_error(diagnostic))
                .copied()
                .collect();
            let grouping: Vec<_> = tree
                .diagnostics()
                .iter()
                .filter(|diagnostic| is_grouping_error(diagnostic))
                .copied()
                .collect();
            assert_eq!(retained, lexical);
            assert_eq!(grouping, expected);
            assert_tree(&tree, text);
        }
    }

    #[test]
    fn lexical_and_grouping_diagnostics_interleave_by_primary_start() {
        let text = ")@]$(";
        let lexed = lex(text);
        let lexical = lexed.diagnostics().to_vec();
        let tree = group(lexed);
        assert_eq!(lexical.len(), 2);
        assert_eq!(
            tree.diagnostics(),
            &[
                unexpected(Delimiter::Parenthesis, 0),
                lexical[0],
                unexpected(Delimiter::Bracket, 2),
                lexical[1],
                missing(Delimiter::Parenthesis, 4, 5),
            ]
        );
        assert_tree(&tree, text);
    }

    #[test]
    fn lexical_subtoken_spans_merge_between_closer_errors_and_before_eof_errors() {
        let text = "(]\"\\q\"}";
        let lexed = lex(text);
        let lexical = lexed.diagnostics().to_vec();
        let tree = group(lexed);
        assert_eq!(lexical.len(), 1);
        assert_eq!(lexical[0].span, Span { start: 3, end: 5 });
        assert_eq!(
            tree.diagnostics(),
            &[
                unexpected(Delimiter::Bracket, 1),
                lexical[0],
                unexpected(Delimiter::Brace, 6),
                missing(Delimiter::Parenthesis, 0, 7),
            ]
        );
        assert_tree(&tree, text);
    }

    #[test]
    fn eof_ties_put_lexical_errors_before_innermost_first_grouping_errors() {
        for text in ["([{ \"oops", "([{ /*oops"] {
            let lexed = lex(text);
            let lexical = lexed.diagnostics().to_vec();
            let tree = group(lexed);
            let end = text.len();
            assert_eq!(lexical.len(), 1);
            assert_eq!(lexical[0].span, Span { start: end, end });
            assert_eq!(
                tree.diagnostics(),
                &[
                    lexical[0],
                    missing(Delimiter::Brace, 2, end),
                    missing(Delimiter::Bracket, 1, end),
                    missing(Delimiter::Parenthesis, 0, end),
                ]
            );
            assert_tree(&tree, text);
        }
    }

    #[test]
    fn complete_group_spans_include_delimiters_and_internal_but_not_external_trivia() {
        let text = " \t([\"é🦀\"] )\r\n";
        let tree = group(lex(text));
        let root = tree.node(tree.root()).unwrap();
        let parens_id = root.children()[1];
        let parens = tree.node(parens_id).unwrap();
        let brackets_id = parens.children()[1];
        let brackets = tree.node(brackets_id).unwrap();
        assert_eq!(
            tree.source().span(tree.root()),
            Some(Span { start: 0, end: 17 })
        );
        assert_eq!(
            tree.source().span(parens_id),
            Some(Span { start: 2, end: 15 })
        );
        assert_eq!(
            tree.source().span(brackets_id),
            Some(Span { start: 3, end: 13 })
        );
        assert_eq!(
            tree.source().span(brackets.children()[1]),
            Some(Span { start: 4, end: 12 })
        );
        assert_eq!(tree.source().slice(parens_id), Some("([\"é🦀\"] )"));
        assert_eq!(tree.source().slice(brackets_id), Some("[\"é🦀\"]"));
        assert_eq!(tree.source().slice(root.children()[0]), Some(" \t"));
        assert_eq!(tree.source().slice(root.children()[2]), Some("\r\n"));
        assert!(tree.diagnostics().is_empty());
        assert_tree(&tree, text);
    }

    #[test]
    fn recovered_spans_keep_utf8_and_trivia_but_exclude_the_ancestor_closer() {
        let text = " ({[é] /*🦀*/ ) x";
        let tree = group(lex(text));
        let root = tree.node(tree.root()).unwrap();
        let parens_id = root.children()[1];
        let parens = tree.node(parens_id).unwrap();
        let braces_id = parens.children()[1];
        let braces = tree.node(braces_id).unwrap();
        let brackets_id = braces.children()[1];
        assert_eq!(
            tree.source().span(tree.root()),
            Some(Span { start: 0, end: 20 })
        );
        assert_eq!(
            tree.source().span(parens_id),
            Some(Span { start: 1, end: 18 })
        );
        assert_eq!(
            tree.source().span(braces_id),
            Some(Span { start: 2, end: 17 })
        );
        assert_eq!(
            tree.source().span(brackets_id),
            Some(Span { start: 3, end: 7 })
        );
        assert_eq!(tree.source().slice(braces_id), Some("{[é] /*🦀*/ "));
        assert_eq!(braces.closing_delimiter(), None);
        assert_eq!(
            tree.source().slice(parens.closing_delimiter().unwrap()),
            Some(")")
        );
        assert_eq!(
            tree.diagnostics(),
            &[
                Diagnostic {
                    kind: DiagnosticKind::UnrecognizedCharacter { character: 'é' },
                    span: Span { start: 4, end: 6 },
                },
                missing(Delimiter::Brace, 2, 17),
            ]
        );
        assert_tree(&tree, text);
    }

    #[test]
    fn eof_group_spans_include_multibyte_content_and_trailing_line_comment_trivia() {
        let text = "([\"é🦀\" // tail\r\n";
        let tree = group(lex(text));
        let parens_id = tree.node(tree.root()).unwrap().children()[0];
        let parens = tree.node(parens_id).unwrap();
        let brackets_id = parens.children()[1];
        let brackets = tree.node(brackets_id).unwrap();
        assert_eq!(
            tree.source().span(parens_id),
            Some(Span {
                start: 0,
                end: text.len()
            })
        );
        assert_eq!(
            tree.source().span(brackets_id),
            Some(Span {
                start: 1,
                end: text.len()
            })
        );
        assert_eq!(
            tree.source().slice(*brackets.children().last().unwrap()),
            Some("\r\n")
        );
        assert_eq!(parens.closing_delimiter(), None);
        assert_eq!(brackets.closing_delimiter(), None);
        assert_eq!(
            tree.diagnostics(),
            &[
                missing(Delimiter::Bracket, 1, text.len()),
                missing(Delimiter::Parenthesis, 0, text.len()),
            ]
        );
        assert_tree(&tree, text);
    }

    #[test]
    fn deep_malformed_input_recovers_iteratively_at_ancestors_and_eof() {
        let depth = 4096;
        for (text, diagnostic_count) in [
            (
                format!(
                    "{}{}{}",
                    "(".repeat(depth),
                    "[".repeat(depth),
                    ")".repeat(depth)
                ),
                depth,
            ),
            (
                format!("{}{}", "(".repeat(depth), "]".repeat(depth)),
                depth * 2,
            ),
        ] {
            let tree = group(lex(text.clone()));
            assert_eq!(tree.diagnostics().len(), diagnostic_count);
            assert_tree(&tree, &text);
            drop(tree);
        }
    }

    #[test]
    fn deep_nesting_builds_and_drops_without_recursive_tree_ownership() {
        let depth = 4096;
        let text = format!("{}x{}", "(".repeat(depth), ")".repeat(depth));
        let tree = group(lex(text.clone()));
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
