//! Brace disambiguation and sequences of value statements.

use super::expressions::{parse_expression, starts_expression};
use super::grammar::{Event, GrammarKind, Recovery, parse_group, record_error};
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

/// Runs in one brace scope. Normal expression parsing decides how far a
/// statement extends; punctuation or a token that cannot continue it ends it.
/// A single semicolon may follow a statement, or stand alone as the empty
/// block marker. The group owns these tokens, not the statement nodes.
fn parse_statements(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if cursor.at(&Token::Semicolon) {
        let start = cursor.position();
        let error = cursor.error(Expected::Item("statement"));
        cursor.bump();
        if cursor.peek().is_none() {
            return Ok(());
        }
        recovery.report_once(error);
        record_error(cursor, events, start);
    }
    while cursor.peek().is_some() {
        match cursor.peek_token() {
            Some(Token::Def) => {
                declarations::parse_declaration(cursor, events, recovery, &Token::Def)?;
            }
            Some(Token::Let) => {
                declarations::parse_declaration(cursor, events, recovery, &Token::Let)?;
            }
            _ if starts_expression(cursor) => parse_expression(cursor, events, recovery)?,
            _ => {
                recovery.report_once(cursor.error(Expected::Item("statement")));
                let start = cursor.position();
                cursor.bump();
                record_error(cursor, events, start);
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
    use crate::parser::tests::assert_parse_with;
    use crate::source::CstId;
    use crate::token::{Delimiter, Token};
    use crate::{group, lex, parse_definition, parse_expression, parse_let_binding, parse_type};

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
}
