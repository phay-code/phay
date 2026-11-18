use super::{Cst, CstKind, CstNode};
use crate::diagnostic::{Diagnostic, DiagnosticKind};
use crate::lex;
use crate::source::{Source, Span};
use crate::token::{Delimiter, Token};

/// Assembles a root-only fixture without classifying or matching delimiters.
fn flat_tree(text: &str) -> Cst {
    let lexed = lex(text);
    let children = (0..lexed.tokens().len())
        .map(|index| lexed.token_id(index).unwrap())
        .collect();
    let (mut source, tokens, diagnostics) = lexed.into_parts();
    let root = source
        .alloc_span(Span {
            start: 0,
            end: text.len(),
        })
        .unwrap();
    Cst {
        source,
        tokens,
        nodes: vec![CstNode {
            kind: CstKind::Root,
            children,
            closing: None,
        }],
        root,
        diagnostics,
    }
}

/// Assembles a known complete group with trivia outside it; not a grouper.
fn complete_group_tree() -> Cst {
    let lexed = lex(" (x) ");
    let ids: Vec<_> = (0..lexed.tokens().len())
        .map(|index| lexed.token_id(index).unwrap())
        .collect();
    let (mut source, tokens, diagnostics) = lexed.into_parts();
    let group = source.alloc_span(Span { start: 1, end: 4 }).unwrap();
    let root = source.alloc_span(Span { start: 0, end: 5 }).unwrap();
    Cst {
        source,
        tokens,
        nodes: vec![
            CstNode {
                kind: CstKind::Group(Delimiter::Parenthesis),
                children: vec![ids[1], ids[2], ids[3]],
                closing: Some(ids[3]),
            },
            CstNode {
                kind: CstKind::Root,
                children: vec![ids[0], group, ids[4]],
                closing: None,
            },
        ],
        root,
        diagnostics,
    }
}

#[test]
fn empty_source_has_a_root_but_no_source_or_eof_tokens() {
    let tree = flat_tree("");
    let root = tree.root();
    let node = tree.node(root).unwrap();
    assert_eq!(root.index(), 0);
    assert_eq!(node.kind(), CstKind::Root);
    assert!(node.children().is_empty());
    assert_eq!(node.opening_delimiter(), None);
    assert_eq!(node.closing_delimiter(), None);
    assert!(tree.tokens().is_empty());
    assert_eq!(tree.token_id(0), None);
    assert_eq!(tree.token(root), None);
    assert_eq!(tree.source().span_count(), 1);
    assert_eq!(tree.source().span(root), Some(Span { start: 0, end: 0 }));
    assert_eq!(tree.source().slice(root), Some(""));
}

#[test]
fn complete_group_keeps_delimiter_leaves_and_surrounding_trivia_in_order() {
    let tree = complete_group_tree();
    let root = tree.node(tree.root()).unwrap();
    assert_eq!(root.kind(), CstKind::Root);
    assert_eq!(root.opening_delimiter(), None);
    assert_eq!(root.closing_delimiter(), None);
    assert_eq!(root.children().len(), 3);
    assert_eq!(
        tree.token(root.children()[0]),
        Some(&Token::Trivia(" ".into()))
    );
    assert_eq!(
        tree.token(root.children()[2]),
        Some(&Token::Trivia(" ".into()))
    );

    let group_id = root.children()[1];
    let group = tree.node(group_id).unwrap();
    assert_eq!(group.kind(), CstKind::Group(Delimiter::Parenthesis));
    let expected: Vec<_> = (1..=3).map(|index| tree.token_id(index).unwrap()).collect();
    assert_eq!(group.children(), expected);
    assert_eq!(group.opening_delimiter(), Some(expected[0]));
    assert_eq!(group.closing_delimiter(), Some(expected[2]));
    assert_eq!(tree.token(expected[0]), Some(&Token::OpenParen));
    assert_eq!(tree.token(expected[2]), Some(&Token::CloseParen));
    assert_eq!(
        tree.source().span(group_id),
        Some(Span { start: 1, end: 4 })
    );
    assert_eq!(tree.source().slice(group_id), Some("(x)"));
    assert_eq!(tree.source().slice(tree.root()), Some(" (x) "));
}

#[test]
fn token_and_node_id_ranges_are_disjoint_and_out_of_range_lookups_are_safe() {
    let tree = complete_group_tree();
    for index in 0..tree.tokens().len() {
        let id = tree.token_id(index).unwrap();
        assert_eq!(id.index(), index);
        assert_eq!(tree.token(id), Some(&tree.tokens()[index]));
        assert!(tree.node(id).is_none());
    }
    let group = tree.node(tree.root()).unwrap().children()[1];
    assert_eq!(group.index(), tree.tokens().len());
    assert_eq!(tree.root().index(), tree.tokens().len() + 1);
    assert_eq!(tree.token(group), None);
    assert_eq!(tree.token(tree.root()), None);
    assert_eq!(tree.token_id(tree.tokens().len()), None);
    assert_eq!(tree.token_id(usize::MAX), None);

    // Manufacture only an out-of-range index, not an ownership-check fixture:
    // foreign IDs with in-range indices are deliberately not detected.
    let mut other = Source::new("");
    for _ in 0..=tree.source().span_count() {
        other.alloc_span(Span { start: 0, end: 0 }).unwrap();
    }
    let out_of_range = other.id(tree.source().span_count()).unwrap();
    assert_eq!(tree.token(out_of_range), None);
    assert!(tree.node(out_of_range).is_none());
    assert_eq!(tree.source().span(out_of_range), None);
}

#[test]
fn original_tokens_diagnostics_and_token_spans_survive_node_allocation() {
    let tree = flat_tree("@name");
    assert_eq!(tree.source().text(), "@name");
    assert_eq!(
        tree.tokens(),
        &[Token::Invalid("@".into()), Token::Identifier("name".into())],
    );
    let invalid = tree.token_id(0).unwrap();
    let name = tree.token_id(1).unwrap();
    assert_eq!(tree.source().span(invalid), Some(Span { start: 0, end: 1 }));
    assert_eq!(tree.source().span(name), Some(Span { start: 1, end: 5 }));
    assert_eq!(tree.source().slice(name), Some("name"));
    assert_eq!(tree.source().span_count(), 3);
    assert_eq!(
        tree.diagnostics(),
        &[Diagnostic {
            kind: DiagnosticKind::UnrecognizedCharacter { character: '@' },
            span: Span { start: 0, end: 1 },
        }],
    );
}

#[test]
fn incomplete_group_metadata_adds_no_synthetic_source_token() {
    let lexed = lex("(x");
    let opening = lexed.token_id(0).unwrap();
    let name = lexed.token_id(1).unwrap();
    let (mut source, tokens, mut diagnostics) = lexed.into_parts();
    let group = source.alloc_span(Span { start: 0, end: 2 }).unwrap();
    let root = source.alloc_span(Span { start: 0, end: 2 }).unwrap();
    diagnostics.push(Diagnostic {
        kind: DiagnosticKind::MissingClosingDelimiter {
            delimiter: Delimiter::Parenthesis,
            opening: Span { start: 0, end: 1 },
        },
        span: Span { start: 2, end: 2 },
    });
    let tree = Cst {
        source,
        tokens,
        nodes: vec![
            CstNode {
                kind: CstKind::Group(Delimiter::Parenthesis),
                children: vec![opening, name],
                closing: None,
            },
            CstNode {
                kind: CstKind::Root,
                children: vec![group],
                closing: None,
            },
        ],
        root,
        diagnostics,
    };
    let node = tree.node(group).unwrap();
    assert_eq!(node.kind(), CstKind::Group(Delimiter::Parenthesis));
    assert_eq!(node.opening_delimiter(), Some(opening));
    assert_eq!(node.closing_delimiter(), None);
    assert_eq!(node.children(), [opening, name]);
    assert_eq!(tree.tokens().len(), 2);
    assert_eq!(tree.source().span_count(), 4);
    assert_eq!(tree.source().slice(group), Some("(x"));
    assert_eq!(tree.diagnostics().len(), 1);
    assert_eq!(tree.diagnostics()[0].span, Span { start: 2, end: 2 });
}

#[test]
fn nested_nodes_are_arena_references_not_recursively_owned_children() {
    let lexed = lex("([])");
    let ids: Vec<_> = (0..lexed.tokens().len())
        .map(|index| lexed.token_id(index).unwrap())
        .collect();
    let (mut source, tokens, diagnostics) = lexed.into_parts();
    let inner = source.alloc_span(Span { start: 1, end: 3 }).unwrap();
    let outer = source.alloc_span(Span { start: 0, end: 4 }).unwrap();
    let root = source.alloc_span(Span { start: 0, end: 4 }).unwrap();
    let tree = Cst {
        source,
        tokens,
        nodes: vec![
            CstNode {
                kind: CstKind::Group(Delimiter::Bracket),
                children: vec![ids[1], ids[2]],
                closing: Some(ids[2]),
            },
            CstNode {
                kind: CstKind::Group(Delimiter::Parenthesis),
                children: vec![ids[0], inner, ids[3]],
                closing: Some(ids[3]),
            },
            CstNode {
                kind: CstKind::Root,
                children: vec![outer],
                closing: None,
            },
        ],
        root,
        diagnostics,
    };
    assert_eq!(tree.node(root).unwrap().children(), [outer]);
    assert_eq!(
        tree.node(outer).unwrap().children(),
        [ids[0], inner, ids[3]]
    );
    assert_eq!(tree.node(inner).unwrap().children(), [ids[1], ids[2]]);
    assert_eq!(tree.source().slice(inner), Some("[]"));
    assert_eq!(tree.source().slice(outer), Some("([])"));
    assert_eq!(tree.source().span_count(), 7);
}

#[test]
fn token_and_root_spans_share_the_original_utf8_byte_coordinates() {
    let tree = flat_tree("\"é\"");
    let token = tree.token_id(0).unwrap();
    assert_ne!(token, tree.root());
    assert_eq!(tree.source().span(token), Some(Span { start: 0, end: 4 }));
    assert_eq!(tree.source().span(tree.root()), tree.source().span(token));
    assert_eq!(tree.source().slice(tree.root()), Some("\"é\""));
    assert_eq!(
        tree.token(token),
        Some(&Token::StringLiteral("\"é\"".into()))
    );
}

#[test]
fn debug_output_summarizes_the_tree_and_keeps_node_children_id_based() {
    let tree = complete_group_tree();
    let summary = format!("{tree:?}");
    assert!(summary.contains("root: CstId("));
    assert!(summary.contains("token_count: 5"));
    assert!(summary.contains("node_count: 2"));
    assert!(!summary.contains(" (x) "));
    assert!(!summary.contains("Span"));
    let group = tree.node(tree.root()).unwrap().children()[1];
    let node = format!("{:?}", tree.node(group).unwrap());
    assert!(node.contains("Group(Parenthesis)"));
    assert!(node.contains("CstId("));
    assert!(!node.contains("Span"));
    assert!(!node.contains("Identifier"));
}
