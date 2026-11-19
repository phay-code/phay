use super::{Cursor, Delimited, Expected, ParseError};
use crate::cst::CstKind;
use crate::diagnostic::DiagnosticKind;
use crate::source::{CstId, Source, Span};
use crate::token::Token;
use crate::{Cst, group, lex};
use proptest::prelude::*;

/// Checks the public parser against lexical output and independent structural
/// invariants, without depending on event construction or recovery internals.
fn assert_parse(source: &str) -> Cst {
    assert_parse_with(source, super::parse_type)
}

/// Shared end-to-end invariants for parser entry points.
pub(super) fn assert_parse_with(source: &str, parse: fn(crate::Lexed) -> Cst) -> Cst {
    let lexed = lex(source);
    let tokens = lexed.tokens().to_vec();
    let spans: Vec<_> = (0..tokens.len())
        .map(|index| lexed.source().span(lexed.token_id(index).unwrap()).unwrap())
        .collect();
    let grouped = group(lex(source));
    let cst = parse(lexed);
    assert_eq!(cst.tokens(), tokens);
    assert_eq!(cst.source().text(), source);
    for (index, span) in spans.iter().enumerate() {
        assert_eq!(cst.source().span(cst.token_id(index).unwrap()), Some(*span));
    }
    // Previously allocated group/root IDs and spans remain source-local and
    // valid even though the root receives new edges to grammar nodes.
    for index in tokens.len()..grouped.source().span_count() {
        let id = grouped.source().id(index).unwrap();
        assert_eq!(cst.source().span(id), grouped.source().span(id));
        assert_eq!(
            cst.node(id).unwrap().kind(),
            grouped.node(id).unwrap().kind()
        );
    }
    let mut seen = vec![false; cst.source().span_count()];
    let mut stack = vec![cst.root()];
    let mut leaves = Vec::new();
    let mut roots = 0;
    while let Some(id) = stack.pop() {
        assert!(!seen[id.index()], "repeated source occurrence or cycle");
        seen[id.index()] = true;
        let span = cst.source().span(id).unwrap();
        assert!(source.get(span.range()).is_some());
        if let Some(node) = cst.node(id) {
            let mut end = span.start;
            for child in node.children() {
                let span = cst.source().span(*child).unwrap();
                assert_eq!(span.start, end, "child ranges must be contiguous");
                end = span.end;
            }
            assert_eq!(end, span.end);
            if node.kind() == CstKind::Root {
                roots += 1;
                assert_eq!(id, cst.root());
                assert_eq!(
                    span,
                    Span {
                        start: 0,
                        end: source.len()
                    }
                );
            } else {
                assert!(!node.children().is_empty());
                assert!(span.start < span.end);
            }
            match node.kind() {
                CstKind::Group(delimiter) => {
                    assert_eq!(
                        cst.token(node.opening_delimiter().unwrap()),
                        Some(delimiter.opening_token())
                    );
                    if let Some(closing) = node.closing_delimiter() {
                        assert_eq!(cst.token(closing), Some(delimiter.closing_token()));
                        assert_eq!(node.children().last(), Some(&closing));
                    }
                }
                CstKind::GenericArguments | CstKind::TypeParameters => {
                    assert_eq!(
                        cst.token(node.opening_delimiter().unwrap()),
                        Some(&Token::LessThan)
                    );
                    if let Some(closing) = node.closing_delimiter() {
                        assert_eq!(cst.token(closing), Some(&Token::GreaterThan));
                        assert_eq!(node.children().last(), Some(&closing));
                    }
                }
                _ => {
                    assert_eq!(node.opening_delimiter(), None);
                    assert_eq!(node.closing_delimiter(), None);
                }
            }
            if node.kind() == CstKind::Type {
                let constructs: Vec<_> = node
                    .children()
                    .iter()
                    .filter_map(|id| {
                        if let Some(node) = cst.node(*id) {
                            Some(node.kind())
                        } else {
                            assert!(matches!(cst.token(*id), Some(Token::Trivia(_))));
                            None
                        }
                    })
                    .collect();
                assert_eq!(constructs.len(), 1);
                assert!(matches!(
                    constructs[0],
                    CstKind::TypeRef
                        | CstKind::StringLiteralType
                        | CstKind::NumericLiteralType
                        | CstKind::Union
                        | CstKind::Intersection
                        | CstKind::TypeDefinition
                        | CstKind::Tuple
                        | CstKind::Collection
                        | CstKind::FunctionType
                        | CstKind::Record
                        | CstKind::Error
                ));
            }
            if node.kind() == CstKind::TypeAnnotation {
                let mut parameters = 0;
                let mut types = 0;
                for child in node.children() {
                    match cst.node(*child).map(|node| node.kind()) {
                        Some(CstKind::TypeParameters) => {
                            assert_eq!(types, 0);
                            parameters += 1;
                        }
                        Some(CstKind::Type) => types += 1,
                        Some(CstKind::Error) => {}
                        None => assert!(matches!(cst.token(*child), Some(Token::Trivia(_)))),
                        kind => panic!("unexpected annotation child: {kind:?}"),
                    }
                }
                assert!(parameters <= 1 && types <= 1);
                assert!(parameters + types > 0);
            }
            if matches!(node.kind(), CstKind::Definition | CstKind::LetBinding) {
                let mut annotation = false;
                let mut expression = false;
                let mut tokens = Vec::new();
                for child in node.children() {
                    match cst.node(*child).map(|node| node.kind()) {
                        Some(CstKind::TypeAnnotation) => {
                            assert!(!annotation && !expression);
                            annotation = true;
                        }
                        Some(CstKind::Expression) => {
                            assert!(!expression);
                            expression = true;
                        }
                        Some(CstKind::Error) => assert!(!expression),
                        None => {
                            assert!(!expression);
                            if !matches!(cst.token(*child), Some(Token::Trivia(_))) {
                                tokens.push(cst.token(*child).unwrap());
                            }
                        }
                        other => panic!("unexpected declaration child: {other:?}"),
                    }
                }
                assert_eq!(
                    tokens[0],
                    if node.kind() == CstKind::Definition {
                        &Token::Def
                    } else {
                        &Token::Let
                    }
                );
                let mut rest = tokens[1..].iter().copied().peekable();
                if matches!(rest.peek(), Some(Token::Identifier(_))) {
                    rest.next();
                }
                if rest.peek() == Some(&&Token::Colon) {
                    rest.next();
                }
                if rest.peek() == Some(&&Token::Equals) {
                    rest.next();
                }
                assert!(rest.next().is_none());
            }
            if node.kind() == CstKind::RecordField {
                let mut name = false;
                let mut colon = false;
                let mut value = false;
                for child in node.children() {
                    match cst.node(*child).map(|node| node.kind()) {
                        Some(CstKind::Expression) => {
                            assert!(!value);
                            value = true;
                        }
                        Some(CstKind::Error) => assert!(!value),
                        None => match cst.token(*child).unwrap() {
                            Token::Trivia(_) => {}
                            Token::Identifier(_) => {
                                assert!(!name && !colon && !value);
                                name = true;
                            }
                            Token::Colon => {
                                assert!(!colon && !value);
                                colon = true;
                            }
                            token => panic!("unexpected record-field token: {token:?}"),
                        },
                        kind => panic!("unexpected record-field child: {kind:?}"),
                    }
                }
                assert!(name || colon);
            }
            if node.kind() == CstKind::Expression {
                let forms: Vec<_> = node
                    .children()
                    .iter()
                    .filter_map(|id| {
                        if let Some(node) = cst.node(*id) {
                            Some(node.kind())
                        } else {
                            assert!(matches!(cst.token(*id), Some(Token::Trivia(_))));
                            None
                        }
                    })
                    .collect();
                assert_eq!(forms.len(), 1);
                assert!(matches!(
                    forms[0],
                    CstKind::StringLiteralExpression
                        | CstKind::NumericLiteralExpression
                        | CstKind::IdentifierExpression
                        | CstKind::ParenthesizedExpression
                        | CstKind::TupleExpression
                        | CstKind::CollectionExpression
                        | CstKind::RecordExpression
                        | CstKind::Block
                        | CstKind::PostfixExpression
                        | CstKind::UnaryExpression
                        | CstKind::BinaryExpression
                        | CstKind::Error
                ));
            }
            if matches!(
                node.kind(),
                CstKind::StringLiteralType
                    | CstKind::StringLiteralExpression
                    | CstKind::NumericLiteralExpression
                    | CstKind::IdentifierExpression
            ) {
                let significant: Vec<_> = node
                    .children()
                    .iter()
                    .filter(|id| !matches!(cst.token(**id), Some(Token::Trivia(_))))
                    .collect();
                assert_eq!(significant.len(), 1);
                assert!(matches!(
                    (node.kind(), cst.token(*significant[0])),
                    (
                        CstKind::StringLiteralType | CstKind::StringLiteralExpression,
                        Some(Token::StringLiteral(_))
                    ) | (
                        CstKind::NumericLiteralExpression,
                        Some(Token::NumericLiteral(_))
                    ) | (CstKind::IdentifierExpression, Some(Token::Identifier(_)))
                ));
            }
            if node.kind() == CstKind::NumericLiteralType {
                let tokens: Vec<_> = node
                    .children()
                    .iter()
                    .map(|id| {
                        cst.token(*id)
                            .expect("numeric singleton children are tokens")
                    })
                    .filter(|token| !matches!(token, Token::Trivia(_)))
                    .collect();
                let unsigned = if tokens.first() == Some(&&Token::Minus) {
                    &tokens[1..]
                } else {
                    assert!(!tokens.is_empty());
                    &tokens[..]
                };
                assert!(matches!(
                    unsigned,
                    [] | [Token::NumericLiteral(_)]
                        | [
                            Token::NumericLiteral(crate::token::NumericLiteral::Integer(_)),
                            Token::Slash
                        ]
                        | [
                            Token::NumericLiteral(crate::token::NumericLiteral::Integer(_)),
                            Token::Slash,
                            Token::NumericLiteral(crate::token::NumericLiteral::Integer(_))
                        ]
                ));
            }
            if node.kind() == CstKind::PostfixExpression {
                let forms: Vec<_> = node
                    .children()
                    .iter()
                    .filter_map(|id| {
                        if let Some(node) = cst.node(*id) {
                            Some(node.kind())
                        } else {
                            assert!(matches!(cst.token(*id), Some(Token::Trivia(_))));
                            None
                        }
                    })
                    .collect();
                assert!(forms.len() >= 2);
                assert!(matches!(
                    forms[0],
                    CstKind::StringLiteralExpression
                        | CstKind::NumericLiteralExpression
                        | CstKind::IdentifierExpression
                        | CstKind::ParenthesizedExpression
                        | CstKind::TupleExpression
                        | CstKind::CollectionExpression
                        | CstKind::RecordExpression
                        | CstKind::Block
                        | CstKind::Error
                ));
                assert!(forms[1..].iter().all(|kind| matches!(
                    kind,
                    CstKind::ProjectionSuffix
                        | CstKind::CallSuffix
                        | CstKind::IndexSuffix
                        | CstKind::Error
                )));
            }
            if matches!(
                node.kind(),
                CstKind::Tuple
                    | CstKind::Collection
                    | CstKind::Record
                    | CstKind::ParenthesizedExpression
                    | CstKind::TupleExpression
                    | CstKind::CollectionExpression
                    | CstKind::RecordExpression
                    | CstKind::Block
                    | CstKind::CallSuffix
                    | CstKind::IndexSuffix
            ) {
                assert_eq!(node.children().len(), 1);
                let group = node.children()[0];
                assert_eq!(
                    cst.node(group).unwrap().kind(),
                    CstKind::Group(match node.kind() {
                        CstKind::Tuple
                        | CstKind::ParenthesizedExpression
                        | CstKind::TupleExpression
                        | CstKind::CallSuffix => crate::token::Delimiter::Parenthesis,
                        CstKind::Collection
                        | CstKind::CollectionExpression
                        | CstKind::IndexSuffix => crate::token::Delimiter::Bracket,
                        CstKind::Record | CstKind::RecordExpression | CstKind::Block =>
                            crate::token::Delimiter::Brace,
                        _ => unreachable!(),
                    })
                );
                assert_eq!(cst.source().span(group), Some(span));
            }
            if node.kind() == CstKind::StatementList {
                for child in node.children() {
                    if let Some(item) = cst.node(*child) {
                        assert!(matches!(
                            item.kind(),
                            CstKind::TypeDefinition
                                | CstKind::Definition
                                | CstKind::LetBinding
                                | CstKind::Module
                                | CstKind::Expression
                                | CstKind::Error
                        ));
                    } else {
                        assert!(matches!(
                            cst.token(*child),
                            Some(Token::Semicolon | Token::Trivia(_))
                        ));
                    }
                }
            }
            if node.kind() == CstKind::Module {
                let mut parts = node
                    .children()
                    .iter()
                    .copied()
                    .filter(|id| !matches!(cst.token(*id), Some(Token::Trivia(_))));
                assert_eq!(cst.token(parts.next().unwrap()), Some(&Token::Mod));
                let mut seen_name = false;
                let mut seen_body = false;
                for part in parts {
                    assert!(!seen_body);
                    match cst.token(part) {
                        Some(Token::Identifier(_)) => {
                            assert!(!seen_name);
                            seen_name = true;
                        }
                        None => match cst.node(part).unwrap().kind() {
                            CstKind::Block => seen_body = true,
                            CstKind::Error => {}
                            kind => panic!("unexpected module child: {kind:?}"),
                        },
                        token => panic!("unexpected module token: {token:?}"),
                    }
                }
            }
            if node.kind() == CstKind::FunctionType {
                let mut significant = node
                    .children()
                    .iter()
                    .copied()
                    .filter(|id| !matches!(cst.token(*id), Some(Token::Trivia(_))));
                let parameters = significant.next().unwrap();
                assert!(matches!(
                    cst.node(parameters).unwrap().kind(),
                    CstKind::Tuple | CstKind::Error
                ));
                assert_eq!(cst.token(significant.next().unwrap()), Some(&Token::Arrow));
                for returned in significant {
                    assert!(matches!(
                        cst.node(returned).unwrap().kind(),
                        CstKind::Type | CstKind::Error
                    ));
                }
            }
            stack.extend(node.children().iter().rev().copied());
        } else {
            assert!(cst.token(id).is_some());
            leaves.push(id);
        }
    }
    assert_eq!(roots, 1);
    assert!(
        seen.into_iter().all(|seen| seen),
        "no detached arena entries"
    );
    let expected: Vec<_> = (0..tokens.len())
        .map(|index| cst.token_id(index).unwrap())
        .collect();
    assert_eq!(leaves, expected);
    assert_eq!(
        cst.leaves(cst.root()).unwrap().collect::<Vec<_>>(),
        expected
    );
    let reconstructed: String = leaves
        .iter()
        .map(|id| cst.source().slice(*id).unwrap())
        .collect();
    assert_eq!(reconstructed, source);
    assert!(
        cst.diagnostics()
            .windows(2)
            .all(|pair| pair[0].span.start <= pair[1].span.start)
    );
    for diagnostic in cst.diagnostics() {
        assert!(source.get(diagnostic.span.range()).is_some());
        assert!(diagnostic.to_string().chars().all(|ch| !ch.is_control()));
    }
    let retained: Vec<_> = cst
        .diagnostics()
        .iter()
        .filter(|diagnostic| {
            !matches!(
                diagnostic.kind,
                DiagnosticKind::ExpectedSyntax { .. }
                    | DiagnosticKind::TypeNestingLimitExceeded { .. }
                    | DiagnosticKind::ExpressionNestingLimitExceeded { .. }
            )
        })
        .copied()
        .collect();
    assert_eq!(retained, grouped.diagnostics());
    cst
}

/// Selects grammar nodes in source preorder, independently of arena order.
fn grammar_nodes(cst: &Cst) -> Vec<CstId> {
    let mut result = Vec::new();
    let mut stack = vec![cst.root()];
    while let Some(id) = stack.pop() {
        if let Some(node) = cst.node(id) {
            if !matches!(node.kind(), CstKind::Root | CstKind::Group(_)) {
                result.push(id);
            }
            stack.extend(node.children().iter().rev().copied());
        }
    }
    result
}

#[test]
fn public_type_parsing_builds_flat_paths_and_real_generic_delimiters() {
    let cst = assert_parse(" /*é*/ module::Outer<A, B<C>>::Inner<D> //tail");
    assert!(cst.diagnostics().is_empty());
    let root = cst.node(cst.root()).unwrap();
    assert_eq!(root.children().len(), 3); // Type, whitespace, line comment.
    let reference = cst
        .node(cst.node(root.children()[0]).unwrap().children()[0])
        .unwrap();
    let segments: Vec<_> = reference
        .children()
        .iter()
        .filter_map(|id| {
            (cst.node(*id)
                .is_some_and(|node| node.kind() == CstKind::TypeSegment))
            .then_some(cst.source().slice(*id).unwrap())
        })
        .collect();
    assert_eq!(segments, [" /*é*/ module", "Outer<A, B<C>>", "Inner<D>"]);
    let dump = cst.tree(cst.root()).unwrap().to_string();
    assert!(dump.contains("GenericArguments"));
    assert!(!dump.contains("missing closer"));
}

#[test]
fn argument_recovery_retains_later_items_without_cascading() {
    for (source, expected, item_names) in [
        ("A<>", Expected::Item("type"), vec![]),
        ("A<B,,>", Expected::Item("type"), vec!["B"]),
        ("A<B,,C,D>", Expected::Item("type"), vec!["B", "C", "D"]),
        (
            "A<B C,D>",
            Expected::Token(&Token::Comma),
            vec!["B", " C", "D"],
        ),
        (
            "A<B [C, D], E>",
            Expected::Token(&Token::Comma),
            vec!["B", " [C, D]", " E"],
        ),
        (
            "A<B = <X,Y>, C>",
            Expected::Token(&Token::Comma),
            vec!["B", " C"],
        ),
        ("A<::B,C>", Expected::Item("type"), vec!["B", "C"]),
        (
            "A<,[\"x,y>\"],B>",
            Expected::Item("type"),
            vec!["[\"x,y>\"]", "B"],
        ),
    ] {
        let cst = assert_parse(source);
        assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
        assert_eq!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::ExpectedSyntax { expected }
        );
        let list = grammar_nodes(&cst)
            .into_iter()
            .find(|id| cst.node(*id).unwrap().kind() == CstKind::GenericArguments)
            .unwrap();
        let arguments: Vec<_> = cst
            .node(list)
            .unwrap()
            .children()
            .iter()
            .filter_map(|id| {
                (cst.node(*id)
                    .is_some_and(|node| node.kind() == CstKind::Type))
                .then_some(cst.source().slice(*id).unwrap())
            })
            .collect();
        assert_eq!(arguments, item_names, "{source:?}");
        assert!(cst.node(list).unwrap().closing_delimiter().is_some());
    }
}

#[test]
fn path_recovery_and_extra_input_do_not_parse_a_second_root_type() {
    for source in [
        "A::",
        "A::::B",
        "A::, B",
        "A B<C>",
        "@ A::B",
        "A<B<C,,>,D>",
        "A<B /*tail*/",
        "",
        " /*é*/ ",
    ] {
        let cst = assert_parse(source);
        assert!(!cst.diagnostics().is_empty(), "{source:?}");
    }
    let cst = assert_parse("A B<C>");
    assert_eq!(cst.diagnostics().len(), 1);
    assert_eq!(
        cst.diagnostics()[0].kind,
        DiagnosticKind::ExpectedSyntax {
            expected: Expected::EndOfInput
        }
    );
    let root = cst.node(cst.root()).unwrap();
    assert_eq!(cst.node(root.children()[1]).unwrap().kind(), CstKind::Error);
    assert_eq!(cst.source().slice(root.children()[1]), Some(" B<C>"));
    let cst = assert_parse("A::, B");
    assert_eq!(cst.diagnostics().len(), 1); // Missing segment already explains the comma.
    let cst = assert_parse("A<B /*tail*/");
    assert!(
        cst.tree(cst.root())
            .unwrap()
            .to_string()
            .contains("GenericArguments (missing closer)")
    );
}

#[test]
fn earlier_stage_diagnostics_win_ties_without_losing_duplicates() {
    let cst = assert_parse("A<@>");
    assert!(matches!(
        cst.diagnostics()[0].kind,
        DiagnosticKind::UnrecognizedCharacter { .. }
    ));
    assert!(matches!(
        cst.diagnostics()[1].kind,
        DiagnosticKind::ExpectedSyntax { .. }
    ));
    assert_eq!(cst.diagnostics()[0].span, cst.diagnostics()[1].span);
    let cst = assert_parse("]");
    assert!(matches!(
        cst.diagnostics()[0].kind,
        DiagnosticKind::UnexpectedClosingDelimiter { .. }
    ));
    assert!(matches!(
        cst.diagnostics()[1].kind,
        DiagnosticKind::ExpectedSyntax { .. }
    ));
    let cst = assert_parse("A<B<C");
    assert_eq!(cst.diagnostics().len(), 2);
    assert_eq!(cst.diagnostics()[0], cst.diagnostics()[1]);
    let cst = assert_parse("A<B<( /*");
    let at_eof: Vec<_> = cst
        .diagnostics()
        .iter()
        .filter(|diagnostic| diagnostic.span.start == cst.source().text().len())
        .collect();
    assert_eq!(at_eof.len(), 4);
    assert!(matches!(
        at_eof[0].kind,
        DiagnosticKind::UnterminatedBlockComment { .. }
    ));
    assert!(matches!(
        at_eof[1].kind,
        DiagnosticKind::MissingClosingDelimiter { .. }
    ));
    assert!(matches!(
        at_eof[2].kind,
        DiagnosticKind::ExpectedSyntax { .. }
    ));
    assert!(
        at_eof[2..]
            .iter()
            .all(|diagnostic| matches!(diagnostic.kind, DiagnosticKind::ExpectedSyntax { .. }))
    );
}

#[test]
fn the_nesting_guard_skips_rejected_lists_and_restores_its_budget() {
    for nesting in [
        super::MAX_TYPE_NESTING - 1,
        super::MAX_TYPE_NESTING,
        super::MAX_TYPE_NESTING + 1,
        4096,
    ] {
        let source = format!("{}X{}", "A<".repeat(nesting), ">".repeat(nesting));
        let cst = assert_parse(&source);
        if nesting <= super::MAX_TYPE_NESTING {
            assert!(cst.diagnostics().is_empty());
        } else {
            assert_eq!(cst.diagnostics().len(), 1);
            assert_eq!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::TypeNestingLimitExceeded {
                    limit: super::MAX_TYPE_NESTING
                }
            );
        }
    }
    let chain = format!(
        "{}X{}",
        "A<".repeat(super::MAX_TYPE_NESTING),
        ">".repeat(super::MAX_TYPE_NESTING)
    );
    let cst = assert_parse(&format!("Root<{chain}, {chain}>"));
    assert_eq!(cst.diagnostics().len(), 2);
    assert!(cst.diagnostics().iter().all(|diagnostic| matches!(
        diagnostic.kind,
        DiagnosticKind::TypeNestingLimitExceeded { .. }
    )));
    let rejected = 2 * (super::MAX_TYPE_NESTING - 1) + 1;
    assert_eq!(cst.diagnostics()[0].span.start, "Root<".len() + rejected);
    assert_eq!(
        cst.diagnostics()[1].span.start,
        "Root<".len() + chain.len() + 2 + rejected
    );
    let incomplete = assert_parse(&format!("{}X", "A<".repeat(4096)));
    assert_eq!(incomplete.diagnostics().len(), super::MAX_TYPE_NESTING + 1);
    assert!(matches!(
        incomplete.diagnostics()[0].kind,
        DiagnosticKind::TypeNestingLimitExceeded { .. }
    ));
}

#[test]
fn wide_paths_and_argument_lists_materialize_without_recursive_ownership() {
    let path = std::iter::repeat_n("A", 4096)
        .collect::<Vec<_>>()
        .join("::");
    let arguments = std::iter::repeat_n("A", 4096).collect::<Vec<_>>().join(",");
    for source in [path, format!("Outer<{arguments}>")] {
        let cst = assert_parse(&source);
        assert!(cst.diagnostics().is_empty());
        drop(cst);
    }
}

#[test]
fn every_utf8_truncation_of_representative_inputs_stays_lossless() {
    for source in [
        " /*é🦀*/ Outer<A::B<C>, D>::Tail //end\r\n",
        "A<B,,[C), D<@>>::E /*unterminated",
        "@ \"broken\\q\" A<B<C>>::D extra",
        ":: :: (",
        "type Name< = ( = Body<T>",
    ] {
        for end in 0..=source.len() {
            if source.is_char_boundary(end) {
                assert_parse(&source[..end]);
            }
        }
    }
}

/// Bounded independent recognizer for an alphabet of identifiers and type
/// punctuation. It has no recovery and accepts only a complete input sequence.
fn reference_type(tokens: &[&str], position: &mut usize) -> bool {
    loop {
        if tokens.get(*position) != Some(&"A") {
            return false;
        }
        *position += 1;
        if tokens.get(*position) == Some(&"<") {
            *position += 1;
            if !reference_type(tokens, position) {
                return false;
            }
            while tokens.get(*position) == Some(&",") {
                *position += 1;
                if tokens.get(*position) == Some(&">") {
                    break;
                }
                if !reference_type(tokens, position) {
                    return false;
                }
            }
            if tokens.get(*position) != Some(&">") {
                return false;
            }
            *position += 1;
        }
        if tokens.get(*position) != Some(&"::") {
            return true;
        }
        *position += 1;
    }
}

#[test]
fn all_short_punctuation_sequences_agree_with_an_independent_recognizer() {
    let alphabet = ["A", "::", "<", ">", ","];
    for length in 0..=5 {
        for mut code in 0..5usize.pow(length) {
            let tokens: Vec<_> = (0..length)
                .map(|_| {
                    let token = alphabet[code % 5];
                    code /= 5;
                    token
                })
                .collect();
            let mut position = 0;
            let valid = reference_type(&tokens, &mut position) && position == tokens.len();
            let source = tokens.join(" ");
            let cst = assert_parse(&source);
            assert_eq!(cst.diagnostics().is_empty(), valid, "{source:?}");
        }
    }
}

/// A bounded test recipe supplies expected grammar independently of parsing.
#[derive(Clone, Debug)]
struct TypeRecipe(Vec<(String, Option<Vec<TypeRecipe>>)>);

impl TypeRecipe {
    fn source(&self) -> String {
        self.0
            .iter()
            .map(|(name, arguments)| match arguments {
                Some(arguments) => format!(
                    "{name} /*é*/ < {} >",
                    arguments
                        .iter()
                        .map(Self::source)
                        .collect::<Vec<_>>()
                        .join(" , ")
                ),
                None => name.clone(),
            })
            .collect::<Vec<_>>()
            .join(" :: ")
    }

    fn outline(&self, output: &mut Vec<(CstKind, Option<String>)>) {
        output.push((CstKind::Type, None));
        output.push((CstKind::TypeRef, None));
        for (name, arguments) in &self.0 {
            output.push((CstKind::TypeSegment, Some(name.clone())));
            if let Some(arguments) = arguments {
                output.push((CstKind::GenericArguments, None));
                for argument in arguments {
                    argument.outline(output);
                }
            }
        }
    }
}

fn type_recipes() -> BoxedStrategy<TypeRecipe> {
    let name = prop::sample::select(vec!["A", "B", "_X", "module", "Type"]).prop_map(str::to_owned);
    prop::collection::vec(name.clone().prop_map(|name| (name, None)), 1..4)
        .prop_map(TypeRecipe)
        .prop_recursive(3, 48, 6, move |inner| {
            prop::collection::vec(
                (
                    name.clone(),
                    prop::option::of(prop::collection::vec(inner, 1..4)),
                ),
                1..4,
            )
            .prop_map(TypeRecipe)
        })
        .boxed()
}

proptest! {
    #[test]
    fn generated_type_recipes_preserve_their_grammar(recipe in type_recipes()) {
        let source = recipe.source();
        let cst = assert_parse(&source);
        prop_assert!(cst.diagnostics().is_empty());
        let mut expected = Vec::new();
        recipe.outline(&mut expected);
        let actual: Vec<_> = grammar_nodes(&cst).into_iter().map(|id| {
            let node = cst.node(id).unwrap();
            let name = if node.kind() == CstKind::TypeSegment {
                node.children().iter().find_map(|id| match cst.token(*id) {
                    Some(Token::Identifier(name)) => Some(name.clone()), _ => None,
                })
            } else { None };
            (node.kind(), name)
        }).collect();
        prop_assert_eq!(actual, expected);
    }

    #[test]
    fn arbitrary_utf8_parsing_preserves_every_source_occurrence(chars in prop::collection::vec(any::<char>(), 0..128)) {
        assert_parse(&chars.into_iter().collect::<String>());
    }

    #[test]
    fn malformed_fragment_streams_recover_without_losing_text(parts in prop::collection::vec(
        prop::sample::select(vec!["A", "::", "<", ">", ",", "(", ")", "[", "]", "{", "}", "/*é*/", "\n", "@", "\"x\"", "type"]), 0..80)) {
        assert_parse(&parts.join(" "));
    }
}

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
fn one_trailing_separator_consumes_the_closer_without_calling_the_item_parser_again() {
    let tree = group(lex("<A, B, /*é*/ >> tail"));
    let mut cursor = Cursor::new(&tree, tree.root()).unwrap();
    let mut calls = 0;
    let parsed = cursor
        .delimited_nonempty(
            &Token::LessThan,
            &Token::Comma,
            &Token::GreaterThan,
            "identifier",
            |cursor| {
                calls += 1;
                identifier(cursor)
            },
        )
        .unwrap();
    assert_eq!(calls, 2);
    assert_eq!(parsed.items.len(), 2);
    assert_eq!(tree.token(parsed.closing), Some(&Token::GreaterThan));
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
            "<,>",
            Expected::Item("identifier"),
            Span { start: 1, end: 2 },
            ",>",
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
            Expected::Token(&Token::GreaterThan),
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
