//! Iterative construction from flat grammar and group-scope events.
//!
//! Each scope retains its original raw children. Gaps between boundaries attach
//! to one parent only; entering a group preserves its identity and real delimiters
//! while new grammar nodes replace only its interior edges.

use super::grammar::{Event, GrammarKind};
use crate::cst::{Cst, CstKind};
use crate::diagnostic::Diagnostic;
use crate::source::CstId;

/// One started grammar node with disjoint source-ordered child occurrences.
struct Frame {
    kind: CstKind,
    children: Vec<CstId>,
}

/// A root or parsed group interior. Group children start with their real opener;
/// the closer is held separately until all remaining interior trivia is attached.
/// All ownership is flat: scopes and frames contain IDs, never nested nodes.
struct Scope {
    /// Original direct children, excluding a group's own real delimiters.
    input: Vec<CstId>,
    /// First raw child not yet attached or consumed by entering a group.
    position: usize,
    /// Open grammar nodes within this scope only; no frame crosses GroupEnd.
    frames: Vec<Frame>,
    /// Completed direct children, prefixed by the real opener for a group scope.
    children: Vec<CstId>,
    /// Original group identity, or None for the root scope.
    group: Option<CstId>,
    /// Original real closer, appended after all interior children are attached.
    closing: Option<CstId>,
}

impl Scope {
    /// Attaches each raw gap once to its currently active grammar node or scope.
    fn advance(&mut self, end: usize) {
        let children = self
            .frames
            .last_mut()
            .map(|frame| &mut frame.children)
            .unwrap_or(&mut self.children);
        children.extend_from_slice(&self.input[self.position..end]);
        self.position = end;
    }

    /// Attaches a completed grammar node or original group to one parent only.
    fn attach(&mut self, id: CstId) {
        self.frames
            .last_mut()
            .map(|frame| &mut frame.children)
            .unwrap_or(&mut self.children)
            .push(id);
    }
}

/// Materializes boundaries and wraps, with consumed positions ordered within each scope.
/// Every grammar node consumes children, and group scopes cannot finish with an
/// open grammar frame. Construction starts only after recognition cursors drop.
pub(super) fn apply(cst: &mut Cst, events: &[Event], diagnostics: Vec<Diagnostic>) {
    let mut scopes = vec![Scope {
        input: cst.node(cst.root()).unwrap().children().to_vec(),
        position: 0,
        frames: Vec::new(),
        children: Vec::new(),
        group: None,
        closing: None,
    }];
    for event in events {
        let scope = scopes.last_mut().unwrap();
        match *event {
            Event::Placeholder => {}
            Event::Start { kind, position } => {
                scope.advance(position);
                let kind = match kind {
                    GrammarKind::Definition => CstKind::Definition,
                    GrammarKind::LetBinding => CstKind::LetBinding,
                    GrammarKind::Expression => CstKind::Expression,
                    GrammarKind::UnaryExpression => CstKind::UnaryExpression,
                    GrammarKind::BinaryExpression => CstKind::BinaryExpression,
                    GrammarKind::StringLiteralExpression => CstKind::StringLiteralExpression,
                    GrammarKind::NumericLiteralExpression => CstKind::NumericLiteralExpression,
                    GrammarKind::IdentifierExpression => CstKind::IdentifierExpression,
                    GrammarKind::NamePathExpression => CstKind::NamePathExpression,
                    GrammarKind::NameSegment => CstKind::NameSegment,
                    GrammarKind::ParenthesizedExpression => CstKind::ParenthesizedExpression,
                    GrammarKind::TupleExpression => CstKind::TupleExpression,
                    GrammarKind::FunctionExpression => CstKind::FunctionExpression,
                    GrammarKind::FunctionParameters => CstKind::FunctionParameters,
                    GrammarKind::FunctionParameter => CstKind::FunctionParameter,
                    GrammarKind::NamePattern => CstKind::NamePattern,
                    GrammarKind::WildcardPattern => CstKind::WildcardPattern,
                    GrammarKind::ParenthesizedPattern => CstKind::ParenthesizedPattern,
                    GrammarKind::TuplePattern => CstKind::TuplePattern,
                    GrammarKind::RecordPattern => CstKind::RecordPattern,
                    GrammarKind::RecordPatternField => CstKind::RecordPatternField,
                    GrammarKind::RecordExpression => CstKind::RecordExpression,
                    GrammarKind::Block => CstKind::Block,
                    GrammarKind::StatementList => CstKind::StatementList,
                    GrammarKind::Module => CstKind::Module,
                    GrammarKind::Ruleset => CstKind::Ruleset,
                    GrammarKind::Axiom => CstKind::Axiom,
                    GrammarKind::RecordField => CstKind::RecordField,
                    GrammarKind::PostfixExpression => CstKind::PostfixExpression,
                    GrammarKind::ProjectionSuffix => CstKind::ProjectionSuffix,
                    GrammarKind::CallSuffix => CstKind::CallSuffix,
                    GrammarKind::TypeDefinition => CstKind::TypeDefinition,
                    GrammarKind::TypeAnnotation => CstKind::TypeAnnotation,
                    GrammarKind::TypeParameters => CstKind::TypeParameters,
                    GrammarKind::Type => CstKind::Type,
                    GrammarKind::StringLiteralType => CstKind::StringLiteralType,
                    GrammarKind::NumericLiteralType => CstKind::NumericLiteralType,
                    GrammarKind::Tuple => CstKind::Tuple,
                    GrammarKind::FunctionType => CstKind::FunctionType,
                    GrammarKind::Record => CstKind::Record,
                    GrammarKind::RecordProperty => CstKind::RecordProperty,
                    GrammarKind::Union => CstKind::Union,
                    GrammarKind::Intersection => CstKind::Intersection,
                    GrammarKind::TypeRef => CstKind::TypeRef,
                    GrammarKind::TypeSegment => CstKind::TypeSegment,
                    GrammarKind::GenericArguments => CstKind::GenericArguments,
                    GrammarKind::Error => CstKind::Error,
                };
                scope.frames.push(Frame {
                    kind,
                    children: Vec::new(),
                });
            }
            Event::Finish { position } => {
                scope.advance(position);
                let frame = scope
                    .frames
                    .pop()
                    .expect("finish must match a grammar start in this scope");
                let id = cst.append_grammar_node(frame.kind, frame.children);
                scope.attach(id);
            }
            Event::Wrap {
                kind,
                start,
                position,
            } => {
                debug_assert!(start < position);
                scope.advance(position);
                let start = cst.source().span(scope.input[start]).unwrap().start;
                let children = scope
                    .frames
                    .last_mut()
                    .map(|frame| &mut frame.children)
                    .unwrap_or(&mut scope.children);
                let mut wrapped = Vec::new();
                while children
                    .last()
                    .is_some_and(|id| cst.source().span(*id).unwrap().start >= start)
                {
                    wrapped.push(children.pop().unwrap());
                }
                debug_assert!(!wrapped.is_empty());
                debug_assert!(
                    children
                        .last()
                        .is_none_or(|id| cst.source().span(*id).unwrap().end <= start)
                );
                wrapped.reverse();
                let kind = match kind {
                    GrammarKind::UnaryExpression => CstKind::UnaryExpression,
                    GrammarKind::BinaryExpression => CstKind::BinaryExpression,
                    _ => unreachable!("only operator forms wrap completed operands"),
                };
                let id = cst.append_grammar_node(kind, wrapped);
                scope.attach(id);
            }
            Event::GroupStart { position } => {
                scope.advance(position);
                let id = scope.input[position];
                scope.position += 1;
                let node = cst.node(id).unwrap();
                let closing = node.closing_delimiter();
                let end = node.children().len() - usize::from(closing.is_some());
                scopes.push(Scope {
                    input: node.children()[1..end].to_vec(),
                    position: 0,
                    frames: Vec::new(),
                    children: vec![node.opening_delimiter().unwrap()],
                    group: Some(id),
                    closing,
                });
            }
            Event::GroupEnd => {
                let mut group = scopes.pop().unwrap();
                assert!(group.frames.is_empty(), "group events must balance locally");
                group.advance(group.input.len());
                if let Some(closing) = group.closing {
                    group.children.push(closing);
                }
                let id = group.group.expect("root scope cannot finish as a group");
                cst.finish_group_parse(id, group.children);
                scopes.last_mut().unwrap().attach(id);
            }
        }
    }
    assert_eq!(scopes.len(), 1, "group scopes must be balanced");
    let mut root = scopes.pop().unwrap();
    assert!(root.frames.is_empty(), "grammar output must be balanced");
    root.advance(root.input.len());
    cst.finish_parse(root.children, diagnostics);
}
