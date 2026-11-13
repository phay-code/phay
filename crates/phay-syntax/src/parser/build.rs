//! Iterative construction of grammar nodes from balanced boundary events.
//!
//! Events refer to the delimiter root's original children. Each gap between
//! events is moved into exactly one parent, so punctuation, trivia, and existing
//! delimiter subtrees remain reachable once. The original root ID is retained.

use super::grammar::{Event, GrammarKind};
use crate::cst::{Cst, CstKind};
use crate::diagnostic::Diagnostic;
use crate::source::CstId;

/// A started grammar node. Children are completed node IDs or untouched raw
/// children, never overlapping source occurrences or recursively owned nodes.
struct Frame {
    /// A grammar kind, never another root or fixed delimiter group.
    kind: CstKind,
    /// Source-ordered, disjoint children accumulated before the finish event.
    children: Vec<CstId>,
}

/// Applies balanced, position-ordered events from the current root scope. Every
/// finished grammar node must consume at least one child. The tree is borrowed
/// immutably during recognition and mutated only here, after all cursors drop.
pub(super) fn apply(cst: &mut Cst, events: &[Event], diagnostics: Vec<Diagnostic>) {
    let input = cst.node(cst.root()).unwrap().children().to_vec();
    let mut frames: Vec<Frame> = Vec::new();
    let mut root = Vec::new();
    let mut position = 0;
    for event in events {
        let end = match *event {
            Event::Start { position, .. } | Event::Finish { position } => position,
        };
        let children = frames
            .last_mut()
            .map(|frame| &mut frame.children)
            .unwrap_or(&mut root);
        children.extend_from_slice(&input[position..end]);
        position = end;
        match *event {
            Event::Start { kind, .. } => {
                let kind = match kind {
                    GrammarKind::TypeDefinition => CstKind::TypeDefinition,
                    GrammarKind::TypeParameters => CstKind::TypeParameters,
                    GrammarKind::Type => CstKind::Type,
                    GrammarKind::TypeRef => CstKind::TypeRef,
                    GrammarKind::TypeSegment => CstKind::TypeSegment,
                    GrammarKind::GenericArguments => CstKind::GenericArguments,
                    GrammarKind::Error => CstKind::Error,
                };
                frames.push(Frame {
                    kind,
                    children: Vec::new(),
                });
            }
            Event::Finish { .. } => {
                let frame = frames
                    .pop()
                    .expect("finish must match a started grammar node");
                let id = cst.append_grammar_node(frame.kind, frame.children);
                frames
                    .last_mut()
                    .map(|frame| &mut frame.children)
                    .unwrap_or(&mut root)
                    .push(id);
            }
        }
    }
    assert!(frames.is_empty(), "grammar output must be balanced");
    root.extend_from_slice(&input[position..]);
    cst.finish_parse(root, diagnostics);
}
