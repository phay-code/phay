//! Brace disambiguation and sequences of value statements.

use super::expressions::{parse_expression_until, starts_expression};
use super::grammar::{Event, GrammarKind, Recovery, parse_group, record_error, skip_to};
use super::{
    Cursor, Expected, MAX_EXPRESSION_NESTING, ParseError, declarations, record_expressions,
};
use crate::token::Token;

/// Selects a record or block before entering the group, without backtracking.
/// At the depth limit the shared group parser rejects the entire group; its
/// interior does not need classification.
pub(super) fn parse_braced_expression(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if recovery.expression_depth < MAX_EXPRESSION_NESTING {
        let interior = Cursor::new(cursor.cst, cursor.peek().unwrap()).unwrap();
        if record_expressions::starts_record(&interior) {
            return record_expressions::parse_record(cursor, events, recovery);
        }
    }
    parse_group(
        GrammarKind::BlockExpression,
        cursor,
        events,
        recovery,
        parse_statements,
        starts_statement,
    )
}

fn starts_statement(cursor: &Cursor<'_>) -> bool {
    starts_expression(cursor) || matches!(cursor.peek_token(), Some(Token::Def | Token::Let))
}

/// Ends a statement at this block's depth, even during skipped angle text.
pub(super) fn statement_marker(token: &Token) -> bool {
    matches!(token, Token::Semicolon | Token::Def | Token::Let)
}

fn at_statement_marker(cursor: &Cursor<'_>) -> bool {
    cursor.peek_token().is_some_and(statement_marker)
}

/// Runs in one brace scope. Normal expression parsing decides how far a
/// statement extends; punctuation or a token that cannot continue it ends it.
/// A single semicolon may follow a statement, or stand alone as the empty
/// block marker. The group owns these tokens, not the statement nodes.
fn parse_statements(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    // A lone semicolon denotes an empty block. All other leading or repeated
    // semicolons are diagnosed by the statement loop.
    if cursor.at(&Token::Semicolon)
        && cursor
            .remaining()
            .iter()
            .filter(|id| !matches!(cursor.cst.token(**id), Some(Token::Trivia(_))))
            .take(2)
            .count()
            == 1
    {
        cursor.bump();
        return Ok(());
    }
    while cursor.peek().is_some() {
        match cursor.peek_token() {
            Some(Token::Def) => {
                declarations::parse_block_declaration(cursor, events, recovery, &Token::Def)?;
            }
            Some(Token::Let) => {
                declarations::parse_block_declaration(cursor, events, recovery, &Token::Let)?;
            }
            _ if starts_expression(cursor) => {
                parse_expression_until(cursor, events, recovery, at_statement_marker)?;
            }
            _ => {
                recovery.report_once(cursor.error(Expected::Item("statement")));
                if cursor.at(&Token::Semicolon) {
                    let start = cursor.position();
                    cursor.bump();
                    record_error(cursor, events, start);
                } else {
                    skip_to(cursor, events, starts_statement, at_statement_marker);
                    cursor.eat(&Token::Semicolon);
                }
                continue;
            }
        }
        cursor.eat(&Token::Semicolon);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::cst::{Cst, CstKind};
    use crate::diagnostic::{DiagnosticKind, ExpectedSyntax};
    use crate::parser::tests::assert_parse_with;
    use crate::source::CstId;
    use crate::token::{Delimiter, Token};
    use crate::{group, lex, parse_definition, parse_expression, parse_let_binding, parse_type};
    use proptest::prelude::*;

    fn form(cst: &Cst) -> CstId {
        let expr = cst.node(cst.root()).unwrap().children()[0];
        cst.node(expr).unwrap().children()[0]
    }

    fn statements(cst: &Cst) -> Vec<(CstKind, &str)> {
        let block = cst.node(form(cst)).unwrap();
        assert_eq!(block.kind(), CstKind::BlockExpression);
        cst.node(block.children()[0])
            .unwrap()
            .children()
            .iter()
            .filter_map(|id| Some((cst.node(*id)?.kind(), cst.source().slice(*id)?.trim())))
            .collect()
    }

    #[test]
    fn braces_choose_records_or_blocks_from_their_direct_children() {
        for (source, kind) in [
            ("{}", CstKind::RecordExpression),
            ("{/* empty */}", CstKind::RecordExpression),
            ("{;}", CstKind::BlockExpression),
            ("{ /*é*/ ; //tail\n }", CstKind::BlockExpression),
            ("{a /* gap */ : 1}", CstKind::RecordExpression),
            ("{a}", CstKind::BlockExpression),
            ("{{a: 1}}", CstKind::BlockExpression),
        ] {
            let before = group(lex(source));
            let cst = assert_parse_with(source, parse_expression);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            let wrapper = cst.node(form(&cst)).unwrap();
            assert_eq!(wrapper.kind(), kind);
            let id = wrapper.children()[0];
            let braces = cst.node(id).unwrap();
            assert_eq!(braces.kind(), CstKind::Group(Delimiter::Brace));
            assert_eq!(
                braces.opening_delimiter(),
                before.node(id).unwrap().opening_delimiter()
            );
            assert_eq!(
                braces.closing_delimiter(),
                before.node(id).unwrap().closing_delimiter()
            );
            if source.contains(';') {
                assert!(statements(&cst).is_empty());
                assert!(
                    braces
                        .children()
                        .iter()
                        .any(|id| cst.token(*id) == Some(&Token::Semicolon))
                );
            }
        }
    }

    #[test]
    fn blocks_keep_declarations_expressions_and_real_terminators_in_order() {
        let source = "{ def f: N = g let x = f(1); x + 1; }";
        let cst = assert_parse_with(source, parse_expression);
        assert!(cst.diagnostics().is_empty());
        assert_eq!(
            statements(&cst),
            [
                (CstKind::Definition, "def f: N = g"),
                (CstKind::LetBinding, "let x = f(1)"),
                (CstKind::Expression, "x + 1"),
            ],
        );
        let group = cst.node(form(&cst)).unwrap().children()[0];
        assert_eq!(
            cst.node(group)
                .unwrap()
                .children()
                .iter()
                .filter(|id| cst.token(**id) == Some(&Token::Semicolon))
                .count(),
            2,
        );
    }

    #[test]
    fn semicolons_end_statements_but_newlines_do_not() {
        for (source, expected) in [
            ("{ f(x) g(y) }", vec!["f(x)", "g(y)"]),
            ("{ f\n(x) }", vec!["f\n(x)"]),
            ("{ f; (x) }", vec!["f", "(x)"]),
            ("{ a - b }", vec!["a - b"]),
            ("{ a; -b }", vec!["a", "-b"]),
        ] {
            let cst = assert_parse_with(source, parse_expression);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            assert_eq!(
                statements(&cst)
                    .into_iter()
                    .map(|(_, text)| text)
                    .collect::<Vec<_>>(),
                expected
            );
        }
    }

    #[test]
    fn standalone_terminators_stay_outside_the_value_node() {
        for (source, parser, expected) in [
            (
                "x",
                parse_expression as fn(crate::Lexed) -> Cst,
                CstKind::Expression,
            ),
            ("def x = y", parse_definition, CstKind::Definition),
            ("let x = y", parse_let_binding, CstKind::LetBinding),
        ] {
            let terminated = format!("{source} /* gap */ ; //tail");
            let cst = assert_parse_with(&terminated, parser);
            assert!(cst.diagnostics().is_empty(), "{terminated:?}");
            let root = cst.node(cst.root()).unwrap();
            let value = root.children()[0];
            assert_eq!(cst.node(value).unwrap().kind(), expected);
            assert_eq!(cst.source().slice(value), Some(source));
            assert!(
                root.children()
                    .iter()
                    .any(|id| cst.token(*id) == Some(&Token::Semicolon))
            );
            assert!(
                !assert_parse_with(&format!("{source};;"), parser)
                    .diagnostics()
                    .is_empty()
            );
        }
        assert!(!assert_parse_with("T;", parse_type).diagnostics().is_empty());
    }

    #[test]
    fn blocks_fit_expression_slots_but_bare_terminators_do_not() {
        for source in ["f({x;})[{;}]", "{x: {1;}}", "{f}.call() + {2}", "({x;},)"] {
            assert!(
                assert_parse_with(source, parse_expression)
                    .diagnostics()
                    .is_empty(),
                "{source:?}"
            );
        }
        for source in [
            "f(x;)", "f[x;]", "(x;)", "(x;,)", "[x;]", "{x: 1;}", "{;;}", ";",
        ] {
            let cst = assert_parse_with(source, parse_expression);
            assert!(!cst.diagnostics().is_empty(), "{source:?}");
            if source == "{x: 1;}" {
                assert_eq!(
                    cst.node(form(&cst)).unwrap().kind(),
                    CstKind::RecordExpression
                );
            }
        }
    }

    #[test]
    fn nested_block_initializers_share_the_expression_group_limit() {
        let limit = crate::MAX_EXPRESSION_NESTING;
        for depth in [limit, limit + 1] {
            let source = format!("{}x{}", "{let x = ".repeat(depth), "}".repeat(depth));
            let cst = assert_parse_with(&source, parse_expression);
            assert_eq!(cst.diagnostics().len(), usize::from(depth > limit));
        }
    }

    #[test]
    fn incomplete_expressions_preserve_direct_statement_markers() {
        for (source, error, focus, expected) in [
            (
                "{ f. let x = 1; x }",
                ExpectedSyntax::Item("identifier"),
                "let",
                vec![
                    (CstKind::Expression, "f."),
                    (CstKind::LetBinding, "let x = 1"),
                    (CstKind::Expression, "x"),
                ],
            ),
            (
                "{ x + * def f = 1 }",
                ExpectedSyntax::Item("expression"),
                "*",
                vec![
                    (CstKind::Expression, "x + *"),
                    (CstKind::Definition, "def f = 1"),
                ],
            ),
            (
                "{ x + /*é*/ ; -y }",
                ExpectedSyntax::Item("expression"),
                ";",
                vec![(CstKind::Expression, "x +"), (CstKind::Expression, "-y")],
            ),
        ] {
            let cst = assert_parse_with(source, parse_expression);
            assert_eq!(statements(&cst), expected, "{source:?}");
            let [diagnostic] = cst.diagnostics() else {
                panic!("{source:?}: {:?}", cst.diagnostics())
            };
            assert_eq!(
                diagnostic.kind,
                DiagnosticKind::ExpectedSyntax { expected: error }
            );
            assert_eq!(&source[diagnostic.span.range()], focus);
        }
    }

    #[test]
    fn malformed_declarations_leave_terminators_and_later_statements() {
        for (first, next, expected_error) in [
            ("let", "let y = 2", ExpectedSyntax::Item("identifier")),
            (
                "def = <bad",
                "let y = 2",
                ExpectedSyntax::Item("identifier"),
            ),
            ("let x =", "; y", ExpectedSyntax::Item("expression")),
            (
                "let x = f.",
                "def y = 2",
                ExpectedSyntax::Item("identifier"),
            ),
            ("let x = <bad", "; y", ExpectedSyntax::Item("expression")),
            (
                "let x: Box<A",
                "def y = 2",
                ExpectedSyntax::Token(&Token::GreaterThan),
            ),
            (
                "let x: <T",
                "let y = 2",
                ExpectedSyntax::Token(&Token::GreaterThan),
            ),
            ("def x: A | <Bad", "; y", ExpectedSyntax::Item("type")),
            ("let x: [A] |", "; y", ExpectedSyntax::Item("type")),
        ] {
            let source = format!("{{ {first} /* gap */ {next} }}");
            let cst = assert_parse_with(&source, parse_expression);
            let expected = match next {
                "; y" => (CstKind::Expression, "y"),
                "let y = 2" => (CstKind::LetBinding, next),
                "def y = 2" => (CstKind::Definition, next),
                _ => unreachable!(),
            };
            let items = statements(&cst);
            assert_eq!(items.len(), 2, "{source:?}");
            let (kind, prefix) = items[0];
            assert_eq!(
                kind,
                if first.starts_with("def") {
                    CstKind::Definition
                } else {
                    CstKind::LetBinding
                }
            );
            assert_eq!(
                prefix.strip_suffix(" /* gap */").unwrap_or(prefix),
                first,
                "{source:?}"
            );
            let (kind, text) = items[1];
            assert_eq!(
                (kind, text.strip_prefix("/* gap */ ").unwrap_or(text)),
                expected,
                "{source:?}",
            );
            assert_eq!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::ExpectedSyntax {
                    expected: expected_error
                },
                "{source:?}",
            );
            if next.starts_with(';') {
                let group = cst.node(form(&cst)).unwrap().children()[0];
                assert!(
                    cst.node(group)
                        .unwrap()
                        .children()
                        .iter()
                        .any(|id| { cst.token(*id) == Some(&Token::Semicolon) }),
                    "{source:?}"
                );
            }
        }
    }

    #[test]
    fn block_recovery_skips_angle_text_but_stops_at_visible_statement_markers() {
        for (source, expected) in [
            (
                "{ <hidden, [nested]> next }",
                vec![
                    (CstKind::Error, "<hidden, [nested]>"),
                    (CstKind::Expression, "next"),
                ],
            ),
            (
                "{ <hidden; next }",
                vec![(CstKind::Error, "<hidden"), (CstKind::Expression, "next")],
            ),
            (
                "{ <hidden def x = 2 }",
                vec![
                    (CstKind::Error, "<hidden"),
                    (CstKind::Definition, "def x = 2"),
                ],
            ),
        ] {
            let cst = assert_parse_with(source, parse_expression);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert_eq!(statements(&cst), expected, "{source:?}");
        }
    }

    #[test]
    fn inner_statement_markers_and_errors_stay_in_their_groups() {
        let source = "{ let x: Box<A> = f({let y = ; def z = 1; z}) ; def after = 2; x }";
        let cst = assert_parse_with(source, parse_expression);
        assert_eq!(
            statements(&cst),
            [
                (
                    CstKind::LetBinding,
                    "let x: Box<A> = f({let y = ; def z = 1; z})"
                ),
                (CstKind::Definition, "def after = 2"),
                (CstKind::Expression, "x"),
            ],
        );
        assert_eq!(cst.diagnostics().len(), 1);
        let position = source.find("; def z").unwrap();
        assert_eq!(cst.diagnostics()[0].span.range(), position..position);
    }

    #[test]
    fn standalone_declarations_keep_block_initializers_and_outer_terminators() {
        for (start, parse) in [
            ("def", parse_definition as fn(crate::Lexed) -> Cst),
            ("let", parse_let_binding),
        ] {
            let initializer = "{ def f: Box<N> = {x: 1}; let x = f.x; x + 1 }";
            let source = format!("{start} answer: N = {initializer};");
            let cst = assert_parse_with(&source, parse);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            let root = cst.node(cst.root()).unwrap();
            assert_eq!(
                cst.token(*root.children().last().unwrap()),
                Some(&Token::Semicolon)
            );
            let declaration = cst.node(root.children()[0]).unwrap();
            let expr = declaration
                .children()
                .iter()
                .find_map(|id| {
                    cst.node(*id)
                        .filter(|node| node.kind() == CstKind::Expression)
                })
                .unwrap();
            let block = expr
                .children()
                .iter()
                .find(|id| {
                    cst.node(**id)
                        .is_some_and(|node| node.kind() == CstKind::BlockExpression)
                })
                .unwrap();
            assert_eq!(cst.source().slice(*block), Some(initializer));

            let source = format!("{start} answer = /* gap */;");
            let cst = assert_parse_with(&source, parse);
            let root = cst.node(cst.root()).unwrap();
            assert_eq!(cst.diagnostics().len(), 1);
            assert_eq!(
                cst.token(*root.children().last().unwrap()),
                Some(&Token::Semicolon)
            );
            assert_eq!(
                cst.source().slice(root.children()[0]),
                Some(format!("{start} answer =").as_str())
            );
        }
    }

    #[test]
    fn rejected_blocks_preserve_groups_and_leave_depth_for_a_sibling_statement() {
        let limit = crate::MAX_EXPRESSION_NESTING;
        let rejected = "{let bad = ; def broken;}";
        let source = format!(
            "{{ {}{rejected}{}; {{let good = 1; good}} }}",
            "(".repeat(limit - 1),
            ")".repeat(limit - 1),
        );
        let before = group(lex(&source));
        let cst = assert_parse_with(&source, parse_expression);
        let [diagnostic] = cst.diagnostics() else {
            panic!("{:?}", cst.diagnostics())
        };
        assert_eq!(
            diagnostic.kind,
            DiagnosticKind::ExpressionNestingLimitExceeded { limit }
        );
        let id = (before.tokens().len()..before.source().span_count())
            .filter_map(|index| before.source().id(index))
            .find(|id| before.source().slice(*id) == Some(rejected))
            .unwrap();
        assert_eq!(
            cst.node(id).unwrap().children(),
            before.node(id).unwrap().children()
        );
        assert_eq!(
            statements(&cst)[1],
            (CstKind::Expression, "{let good = 1; good}")
        );
    }

    #[test]
    fn wide_blocks_keep_statements_and_terminators_flat() {
        let repetitions = 4096;
        let source = format!("{{ {} }}", "def f = 1 let x = f; f x; ".repeat(repetitions));
        let cst = assert_parse_with(&source, parse_expression);
        assert!(cst.diagnostics().is_empty());
        let group = cst.node(form(&cst)).unwrap().children()[0];
        let significant: Vec<_> = cst
            .node(group)
            .unwrap()
            .children()
            .iter()
            .copied()
            .filter(|id| !matches!(cst.token(*id), Some(Token::Trivia(_))))
            .collect();
        let interior = &significant[1..significant.len() - 1];
        assert_eq!(interior.len(), 6 * repetitions);
        for items in interior.as_chunks::<6>().0 {
            assert_eq!(cst.node(items[0]).unwrap().kind(), CstKind::Definition);
            assert_eq!(cst.node(items[1]).unwrap().kind(), CstKind::LetBinding);
            assert_eq!(cst.token(items[2]), Some(&Token::Semicolon));
            assert_eq!(cst.node(items[3]).unwrap().kind(), CstKind::Expression);
            assert_eq!(cst.node(items[4]).unwrap().kind(), CstKind::Expression);
            assert_eq!(cst.token(items[5]), Some(&Token::Semicolon));
        }
    }

    #[test]
    fn very_deep_blocks_are_only_parsed_to_the_expression_limit() {
        let depth = 4096;
        let source = format!("{}x{}", "{ let x = ".repeat(depth), "; }".repeat(depth));
        let grouped = group(lex(&source));
        let cst = assert_parse_with(&source, parse_expression);
        let limit = crate::MAX_EXPRESSION_NESTING;
        let [error] = cst.diagnostics() else {
            panic!("{:?}", cst.diagnostics())
        };
        assert_eq!(
            error.kind,
            DiagnosticKind::ExpressionNestingLimitExceeded { limit }
        );
        assert_eq!(error.span.start, "{ let x = ".len() * limit);
        let mut blocks = 0;
        for index in cst.tokens().len()..cst.source().span_count() {
            let id = cst.source().id(index).unwrap();
            let node = cst.node(id).unwrap();
            match node.kind() {
                CstKind::BlockExpression => blocks += 1,
                CstKind::Error => {
                    let group = *node.children().last().unwrap();
                    let original = grouped.node(group).unwrap();
                    assert_eq!(original.kind(), CstKind::Group(Delimiter::Brace));
                    assert_eq!(cst.node(group).unwrap().children(), original.children());
                }
                _ => {}
            }
        }
        assert_eq!(blocks, limit);
    }

    #[test]
    fn block_truncations_preserve_utf8_and_group_delimiters() {
        for source in [
            "{ /*é*/ def f: Box<N> = {value: \"🦀\"}; let x = f; x }",
            "{ let x: Box<Broken /*é*/; def next = f({;}); next }",
            "{ broken + /*🦀*/ ; ({_value: { \"é\"; }}).field }",
        ] {
            for (end, _) in source.char_indices().chain([(source.len(), '\0')]) {
                let prefix = &source[..end];
                let grouped = group(lex(prefix));
                let cst = assert_parse_with(prefix, parse_expression);
                for index in grouped.tokens().len()..grouped.source().span_count() {
                    let id = grouped.source().id(index).unwrap();
                    let original = grouped.node(id).unwrap();
                    let parsed = cst.node(id).unwrap();
                    assert_eq!(parsed.opening_delimiter(), original.opening_delimiter());
                    assert_eq!(parsed.closing_delimiter(), original.closing_delimiter());
                }
            }
        }
    }

    proptest! {
        #[test]
        fn malformed_annotations_cannot_hide_a_later_direct_statement(
            opens in 1usize..24,
            bad_keyword in prop::sample::select(vec!["let", "def"]),
            next_keyword in prop::sample::select(vec!["let", "def"]),
            gap in prop::sample::select(vec![" ", " /*é; let def*/ ", " //🦀;\r\n"]),
            terminated in any::<bool>(),
        ) {
            let bad = format!("{bad_keyword} bad: {}N", "Box<".repeat(opens));
            let next = format!("{next_keyword} good: Box<N> = {{item: {{f; (x)}}}}");
            let boundary = if terminated { format!(";{gap}") } else { String::new() };
            let source = format!("{{{bad}{gap}{boundary}{next}; good}}");
            let cst = assert_parse_with(&source, parse_expression);
            prop_assert!(!cst.diagnostics().is_empty());
            let marker = bad.len() + gap.len() + 1;
            for diagnostic in cst.diagnostics() {
                prop_assert!(diagnostic.span.end <= marker, "{:?}", source);
            }
            let kind = |keyword| if keyword == "let" { CstKind::LetBinding } else { CstKind::Definition };
            let block = cst.node(form(&cst)).unwrap();
            let group = cst.node(block.children()[0]).unwrap();
            let statements: Vec<_> = group.children().iter().filter_map(|id| cst.node(*id)).collect();
            prop_assert_eq!(statements.iter().map(|node| node.kind()).collect::<Vec<_>>(),
                [kind(bad_keyword), kind(next_keyword), CstKind::Expression]);
            let initializer = statements[1].children().iter().copied().find(|id|
                cst.node(*id).is_some_and(|node| node.kind() == CstKind::Expression)).unwrap();
            prop_assert_eq!(cst.source().slice(initializer), Some(" {item: {f; (x)}}"));
            let semicolons = group.children().iter().filter(|id| cst.token(**id) == Some(&Token::Semicolon)).count();
            prop_assert_eq!(semicolons, 1 + usize::from(terminated));
        }

        #[test]
        fn only_a_nested_block_can_own_a_terminator_inside_an_expression_slot(
            slot in prop::sample::select(vec![
                ("(", ")"), ("f(", ", tail)"), ("f[", "]"), ("(", ",)"),
                ("[", ", tail]"), ("{value: ", ", next: 0}"),
            ]),
            value in prop::sample::select(vec!["x", "f(y)", "-x^2", "\"é;🦀\""]),
            trivia in prop::sample::select(vec!["", " /*é;*/ ", " //gap;\r\n"]),
        ) {
            let (open, close) = slot;
            let valid = format!("{open}{{{value}{trivia};}}{close}");
            let invalid = format!("{open}{value}{trivia};{close}");
            for (source, accepted) in [(valid, true), (invalid, false)] {
                let cst = assert_parse_with(&source, parse_expression);
                prop_assert_eq!(cst.diagnostics().is_empty(), accepted, "{:?}", source);
                let semicolons: Vec<_> = cst.leaves(cst.root()).unwrap()
                    .filter(|id| cst.token(*id) == Some(&Token::Semicolon)).collect();
                prop_assert_eq!(semicolons.len(), 1);
                let block_owns_terminator = (cst.tokens().len()..cst.source().span_count())
                    .filter_map(|index| cst.source().id(index))
                    .filter_map(|id| cst.node(id))
                    .filter(|node| node.kind() == CstKind::BlockExpression)
                    .any(|node| cst.node(node.children()[0]).unwrap().children().contains(&semicolons[0]));
                prop_assert_eq!(block_owns_terminator, accepted);
            }
        }
    }
}
