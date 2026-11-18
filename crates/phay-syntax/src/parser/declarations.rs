//! Shared `def`/`let` headers followed by one expression initializer.
//!
//! Only the keyword and resulting CST kind differ. Type annotations use their
//! existing full-type rule; initializers use the supported expression grammar.
//! Binding, visibility, recursion, and polymorphism checks do not occur here.

use super::grammar::{Event, GrammarKind, Recovery, parse_node, skip_to};
use super::{Cursor, Expected, ParseError, annotations, expressions};
use crate::token::Token;

/// Parses `keyword Identifier [ ":" TypeAnnotation ] "=" Expression`.
/// `keyword` must be `Def` or `Let`. Initial failure consumes nothing and emits
/// no events; a recognized keyword commits even if the entire header is missing.
/// Name recovery preserves `:` and `=` even inside skipped unbalanced angle text.
/// Missing `=` is diagnosed without discarding a possible initializer; the
/// initializer uses expression recognition, recovering at the next expression
/// start if needed. Extra significant input remains for the enclosing scope.
/// A direct semicolon ends recovery, leaving the terminator to the caller.
/// Missing fields never create synthetic tokens or empty placeholder nodes.
pub(super) fn parse_declaration(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    keyword: &'static Token,
) -> Result<(), ParseError> {
    parse_declaration_before(cursor, events, recovery, keyword, |token| {
        token == &Token::Semicolon
    })
}

/// Uses the same declaration grammar as at the root, but leaves the next
/// statement marker outside all header, annotation, and initializer recovery.
pub(super) fn parse_block_declaration(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    keyword: &'static Token,
) -> Result<(), ParseError> {
    parse_declaration_before(
        cursor,
        events,
        recovery,
        keyword,
        super::blocks::statement_marker,
    )
}

fn parse_declaration_before(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    keyword: &'static Token,
    stop: impl Fn(&Token) -> bool,
) -> Result<(), ParseError> {
    let kind = match keyword {
        Token::Def => GrammarKind::Definition,
        Token::Let => GrammarKind::LetBinding,
        _ => unreachable!("value declarations must start with def or let"),
    };
    if !cursor.at(keyword) {
        return Err(cursor.error(Expected::Token(keyword)));
    }
    parse_node(kind, cursor, events, |cursor, events| {
        cursor.bump();
        // Only declarations need this lookahead. A block declaration never
        // scans past the next declaration's keyword.
        cursor.parse_before(stop, |cursor| {
            parse_header_and_initializer(cursor, events, recovery)
        })
    })
}

/// Parses the remainder after a committed keyword. The cursor's end already
/// excludes any statement marker, including from annotation-local recovery.
fn parse_header_and_initializer(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
        recovery.report_once(cursor.error(Expected::Item("identifier")));
        skip_to(
            cursor,
            events,
            |cursor| {
                matches!(cursor.peek_token(), Some(Token::Identifier(_))) || header_marker(cursor)
            },
            header_marker,
        );
    }
    if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
        cursor.bump();
    }
    if cursor.eat(&Token::Colon).is_some() {
        if !annotations::starts_annotation(cursor) {
            recovery.report_once(cursor.error(Expected::Item("type annotation")));
            skip_to(
                cursor,
                events,
                |cursor| annotations::starts_annotation(cursor) || cursor.at(&Token::Equals),
                |cursor| cursor.at(&Token::Equals),
            );
        }
        if annotations::starts_annotation(cursor) {
            annotations::parse_annotation(cursor, events, recovery)?;
        }
    }
    if cursor.eat(&Token::Equals).is_none() {
        recovery.report_once(cursor.error(Expected::Token(&Token::Equals)));
    }
    if let Err(error) = expressions::parse_expression(cursor, events, recovery) {
        recovery.report_once(error);
        skip_to(cursor, events, expressions::starts_expression, |_| false);
        if expressions::starts_expression(cursor) {
            expressions::parse_expression(cursor, events, recovery)?;
        }
    }
    Ok(())
}

/// Header punctuation that cannot belong to a declaration name.
fn header_marker(cursor: &Cursor<'_>) -> bool {
    matches!(cursor.peek_token(), Some(Token::Colon | Token::Equals))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cst::{Cst, CstKind};
    use crate::diagnostic::DiagnosticKind;
    use crate::parser::tests::assert_parse_with;
    use crate::source::{CstId, Span};
    use crate::token::Delimiter;
    use crate::{MAX_TYPE_NESTING, group, lex, parse_definition, parse_let_binding};
    use proptest::prelude::*;

    fn checked(source: &str, keyword: &str) -> Cst {
        assert_parse_with(
            source,
            match keyword {
                "def" => parse_definition,
                "let" => parse_let_binding,
                _ => unreachable!(),
            },
        )
    }

    fn kind(keyword: &str) -> CstKind {
        match keyword {
            "def" => CstKind::Definition,
            "let" => CstKind::LetBinding,
            _ => unreachable!(),
        }
    }

    fn child(cst: &Cst, parent: CstId, kind: CstKind) -> Option<CstId> {
        cst.node(parent)?
            .children()
            .iter()
            .copied()
            .find(|id| cst.node(*id).is_some_and(|node| node.kind() == kind))
    }

    fn declaration(cst: &Cst, keyword: &str) -> CstId {
        child(cst, cst.root(), kind(keyword)).unwrap()
    }

    /// Grammar expectations only; lexical/grouping errors have their own checks.
    fn expectations(cst: &Cst) -> Vec<Expected> {
        cst.diagnostics()
            .iter()
            .filter_map(|diagnostic| match diagnostic.kind {
                DiagnosticKind::ExpectedSyntax { expected } => Some(expected),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn both_declarations_preserve_every_literal_form_and_distinguish_literal_types() {
        for keyword in ["def", "let"] {
            for text in [
                r#""""#,
                r#""é🦀\"\\\n\r\t\0""#,
                "000",
                "-0",
                "001.0200",
                "-0.000",
                "1/0",
                "-002/004",
            ] {
                let same_annotation = format!(": {text}");
                for annotation in ["", ": Different", same_annotation.as_str()] {
                    let prefix = format!(" /*lead*/ {keyword} x{annotation} = /*init*/ ");
                    let source = format!("{prefix}{text} //tail\r\n");
                    let lexed = lex(&source);
                    let index = (0..lexed.tokens().len())
                        .find(|index| {
                            lexed
                                .source()
                                .span(lexed.token_id(*index).unwrap())
                                .unwrap()
                                .start
                                == prefix.len()
                        })
                        .unwrap();
                    let original = lexed.token_id(index).unwrap();
                    let cst = checked(&source, keyword);
                    assert!(cst.diagnostics().is_empty(), "{source:?}");
                    let declaration = declaration(&cst, keyword);
                    let expression = child(&cst, declaration, CstKind::Expression).unwrap();
                    let value = cst.node(expression).unwrap().children()[0];
                    let string = text.starts_with('"');
                    assert_eq!(
                        cst.node(value).unwrap().kind(),
                        if string {
                            CstKind::StringLiteralExpression
                        } else if text.contains('/') {
                            CstKind::BinaryExpression
                        } else if text.starts_with('-') {
                            CstKind::UnaryExpression
                        } else {
                            CstKind::NumericLiteralExpression
                        }
                    );
                    assert_eq!(
                        cst.leaves(value)
                            .unwrap()
                            .find(|id| !matches!(cst.token(*id), Some(Token::Trivia(_))))
                            .unwrap(),
                        original
                    );
                    assert_eq!(cst.token(original), Some(&lexed.tokens()[index]));
                    assert_eq!(
                        cst.source().span(original),
                        Some(Span {
                            start: prefix.len(),
                            end: prefix.len() + lexed.source().slice(original).unwrap().len(),
                        })
                    );
                    assert_eq!(
                        cst.source().slice(expression),
                        Some(format!(" /*init*/ {text}").as_str())
                    );
                    assert_eq!(
                        cst.source().slice(declaration),
                        Some(format!("{prefix}{text}").as_str())
                    );
                    if annotation == same_annotation {
                        let annotation = child(&cst, declaration, CstKind::TypeAnnotation).unwrap();
                        let ty = child(&cst, annotation, CstKind::Type).unwrap();
                        let literal = child(
                            &cst,
                            ty,
                            if string {
                                CstKind::StringLiteralType
                            } else {
                                CstKind::NumericLiteralType
                            },
                        )
                        .unwrap();
                        let token = cst
                            .leaves(literal)
                            .unwrap()
                            .find(|id| !matches!(cst.token(*id), Some(Token::Trivia(_))))
                            .unwrap();
                        assert_ne!(token, original);
                        assert_eq!(cst.token(token), cst.token(original));
                        assert_eq!(
                            cst.leaves(literal)
                                .unwrap()
                                .filter_map(|id| {
                                    cst.token(id)
                                        .filter(|token| !matches!(token, Token::Trivia(_)))
                                })
                                .collect::<Vec<_>>(),
                            cst.leaves(value)
                                .unwrap()
                                .filter_map(|id| {
                                    cst.token(id)
                                        .filter(|token| !matches!(token, Token::Trivia(_)))
                                })
                                .collect::<Vec<_>>()
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn initializer_recovery_preserves_skipped_input_and_rejects_a_second_literal() {
        for keyword in ["def", "let"] {
            for (prefix, focus) in [
                ("| &", "|"),
                ("<{x: 1}>", "<"),
                ("<1, <2>>", "<"),
                ("def =", "def"),
            ] {
                let header = format!("{keyword} x = ");
                let source = format!("{header}{prefix} /*init*/ -3/0 4 //tail\n");
                let cst = checked(&source, keyword);
                assert_eq!(
                    expectations(&cst),
                    [Expected::Item("expression"), Expected::EndOfInput]
                );
                assert_eq!(cst.diagnostics().len(), 2);
                assert_eq!(
                    cst.diagnostics()[0].span,
                    Span {
                        start: header.len(),
                        end: header.len() + focus.len(),
                    }
                );
                assert_eq!(&source[cst.diagnostics()[1].span.range()], "4");
                let declaration = declaration(&cst, keyword);
                let skipped = child(&cst, declaration, CstKind::Error).unwrap();
                assert_eq!(
                    cst.source().slice(skipped),
                    Some(format!(" {prefix}").as_str())
                );
                let expression = child(&cst, declaration, CstKind::Expression).unwrap();
                assert_eq!(cst.source().slice(expression), Some(" /*init*/ -3/0"));
                let extra = child(&cst, cst.root(), CstKind::Error).unwrap();
                assert_eq!(cst.source().slice(extra), Some(" 4 //tail\n"));
                assert_eq!(
                    cst.node(cst.root()).unwrap().children(),
                    &[declaration, extra]
                );
            }
            let cst = checked(&format!("{keyword} x | 42"), keyword);
            assert_eq!(expectations(&cst), [Expected::Token(&Token::Equals)]);
            let declaration = declaration(&cst, keyword);
            assert!(child(&cst, declaration, CstKind::Error).is_some());
            assert_eq!(
                cst.source()
                    .slice(child(&cst, declaration, CstKind::Expression).unwrap()),
                Some(" 42")
            );
        }
    }

    #[test]
    fn unsupported_group_initializers_do_not_reinterpret_nested_literals_as_types_or_values() {
        for keyword in ["def", "let"] {
            for text in ["<{value: (1, [2, \"tag\"])}>", "<1, <2>"] {
                let source = format!("{keyword} x: [type Alias = 1] = {text} //tail\n");
                let grouped = group(lex(&source));
                let cst = checked(&source, keyword);
                assert_eq!(expectations(&cst), [Expected::Item("expression")]);
                let declaration = declaration(&cst, keyword);
                assert!(child(&cst, declaration, CstKind::Expression).is_none());
                let annotation = child(&cst, declaration, CstKind::TypeAnnotation).unwrap();
                let ty = child(&cst, annotation, CstKind::Type).unwrap();
                child(&cst, ty, CstKind::Collection).unwrap();
                let error = child(&cst, declaration, CstKind::Error).unwrap();
                assert_eq!(
                    cst.source().slice(error),
                    Some(format!(" {text} //tail\n").as_str())
                );
                for id in cst.node(error).unwrap().children() {
                    if let Some(node) = cst.node(*id) {
                        let original = grouped.node(*id).unwrap();
                        assert_eq!(node.kind(), original.kind());
                        assert_eq!(node.children(), original.children());
                        assert_eq!(node.opening_delimiter(), original.opening_delimiter());
                        assert_eq!(node.closing_delimiter(), original.closing_delimiter());
                    }
                }
            }
        }
    }

    #[test]
    fn malformed_initializer_strings_keep_lexical_errors_and_leave_following_input_outside() {
        for keyword in ["def", "let"] {
            for (text, tail) in [("\"bad\\q\"", ""), ("\"é\\🦀", ""), ("\"é\\", "\r\n42")] {
                let prefix = format!("{keyword} x = ");
                let source = format!("{prefix}{text}{tail}");
                let lexed = lex(&source);
                let cst = checked(&source, keyword);
                let retained: Vec<_> = cst
                    .diagnostics()
                    .iter()
                    .copied()
                    .filter(|error| !matches!(error.kind, DiagnosticKind::ExpectedSyntax { .. }))
                    .collect();
                assert_eq!(retained, lexed.diagnostics());
                let declaration = declaration(&cst, keyword);
                let expression = child(&cst, declaration, CstKind::Expression).unwrap();
                let literal = child(&cst, expression, CstKind::StringLiteralExpression).unwrap();
                let token = *cst.node(literal).unwrap().children().last().unwrap();
                assert_eq!(cst.token(token), Some(&Token::StringLiteral(text.into())));
                assert_eq!(
                    expectations(&cst),
                    if tail.is_empty() {
                        vec![]
                    } else {
                        vec![Expected::EndOfInput]
                    }
                );
                if !tail.is_empty() {
                    let error = child(&cst, cst.root(), CstKind::Error).unwrap();
                    assert_eq!(cst.source().slice(error), Some(tail));
                }
            }
        }
        let cst = checked("def x = @ )", "def");
        assert_eq!(cst.diagnostics().len(), 3);
        assert!(matches!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::UnrecognizedCharacter { .. }
        ));
        assert_eq!(
            cst.diagnostics()[1].kind,
            DiagnosticKind::ExpectedSyntax {
                expected: Expected::Item("expression")
            }
        );
        assert_eq!(cst.diagnostics()[0].span, cst.diagnostics()[1].span);
        assert_eq!(
            cst.diagnostics()[2].kind,
            DiagnosticKind::UnexpectedClosingDelimiter {
                delimiter: Delimiter::Parenthesis
            }
        );
    }

    #[test]
    fn both_declarations_accept_unannotated_and_every_supported_annotation_form() {
        for keyword in ["def", "let"] {
            for annotation in [
                "",
                ": A",
                ": module::Box<T>(U)",
                ": A | B & C",
                ": ()",
                ": (A, B,)",
                ": []",
                ": [A, [B, C], (A) -> [B],]",
                ": <T> [T]",
                ": [type Alias = A | B]",
                ": { value: A, .. }",
                ": \"ok\"",
                ": -1/0",
                ": (A) -> B | C",
                ": <A, B,> (List<A>, (A) -> B) -> List<B>",
                ": <> A",
                ": <T, T> T",
                ": (type Alias)",
                ": (type Alias = A)",
            ] {
                let source = format!("{keyword} name{annotation} = 42");
                let cst = checked(&source, keyword);
                assert!(
                    cst.diagnostics().is_empty(),
                    "{source:?}: {:?}",
                    cst.diagnostics()
                );
                let id = declaration(&cst, keyword);
                assert_eq!(
                    child(&cst, id, CstKind::TypeAnnotation).is_some(),
                    !annotation.is_empty()
                );
                let expression = child(&cst, id, CstKind::Expression).unwrap();
                assert_eq!(cst.source().slice(expression), Some(" 42"));
            }
        }
    }

    #[test]
    fn both_declarations_accept_primary_initializers_without_semantic_checks() {
        for keyword in ["def", "let"] {
            for (text, kind) in [
                ("unresolved", CstKind::IdentifierExpression),
                ("(value)", CstKind::ParenthesizedExpression),
                ("()", CstKind::TupleExpression),
                ("(value,)", CstKind::TupleExpression),
                ("[1, \"foo\", value,]", CstKind::CollectionExpression),
                ("{x: 1, nested: {y: value},}", CstKind::RecordExpression),
                ("make(x).field[i, j][]", CstKind::PostfixExpression),
                ("42()", CstKind::PostfixExpression),
            ] {
                for annotation in ["", ": <T> [T]"] {
                    let source = format!("{keyword} x{annotation} = /*body*/ {text} //tail\n");
                    let cst = checked(&source, keyword);
                    assert!(cst.diagnostics().is_empty(), "{source:?}");
                    let declaration = declaration(&cst, keyword);
                    let expression = child(&cst, declaration, CstKind::Expression).unwrap();
                    child(&cst, expression, kind).unwrap();
                    assert_eq!(
                        cst.source().slice(expression),
                        Some(format!(" /*body*/ {text}").as_str())
                    );
                }
            }
        }
    }

    #[test]
    fn operator_initializers_use_expression_rules_after_full_type_annotations() {
        let annotation = " <T> (Box<- 1 / 2>) -> T | 0";
        for keyword in ["def", "let"] {
            for (initializer, diagnostic) in [
                (
                    "-f(a + b)[i ^ -1].value ^ 2 < x <= y == z != q || ready && other",
                    None,
                ),
                ("- (a,)[0] * [\"x\", 1][0] / {value: 2}.value", None),
                ("a + * f(0)", Some("*")),
            ] {
                let source = format!("{keyword} result:{annotation} = {initializer}");
                let cst = checked(&source, keyword);
                let id = declaration(&cst, keyword);
                let ty = child(&cst, id, CstKind::TypeAnnotation).unwrap();
                assert_eq!(cst.source().slice(ty), Some(annotation));
                let expression = child(&cst, id, CstKind::Expression).unwrap();
                assert_eq!(
                    cst.source().slice(expression),
                    Some(format!(" {initializer}").as_str()),
                );
                let binary = child(&cst, expression, CstKind::BinaryExpression).unwrap();
                if let Some(focus) = diagnostic {
                    assert_eq!(expectations(&cst), [Expected::Item("expression")]);
                    assert_eq!(cst.diagnostics().len(), 1);
                    assert_eq!(&source[cst.diagnostics()[0].span.range()], focus);
                    child(&cst, binary, CstKind::Error).unwrap();
                    child(&cst, binary, CstKind::PostfixExpression).unwrap();
                } else {
                    assert!(cst.diagnostics().is_empty(), "{source:?}");
                }
            }
        }
    }

    #[test]
    fn declaration_and_child_spans_retain_real_header_punctuation_and_trivia() {
        for keyword in ["def", "let"] {
            let source = format!(
                " /*lead*/ {keyword} /*name*/ x /*colon*/ : /*type*/ <T,> (T) -> T /*equals*/ = /*body*/ -1/2 //tail\n"
            );
            let cst = checked(&source, keyword);
            assert!(cst.diagnostics().is_empty());
            let id = declaration(&cst, keyword);
            assert_eq!(cst.source().slice(id), source.strip_suffix(" //tail\n"));
            let annotation = child(&cst, id, CstKind::TypeAnnotation).unwrap();
            assert_eq!(
                cst.source().slice(annotation),
                Some(" /*type*/ <T,> (T) -> T")
            );
            let expression = child(&cst, id, CstKind::Expression).unwrap();
            assert_eq!(cst.source().slice(expression), Some(" /*body*/ -1/2"));
            let punctuation: Vec<_> = cst
                .node(id)
                .unwrap()
                .children()
                .iter()
                .filter_map(|id| cst.token(*id))
                .filter(|token| !matches!(token, Token::Trivia(_)))
                .collect();
            assert_eq!(
                punctuation,
                [
                    if keyword == "def" {
                        &Token::Def
                    } else {
                        &Token::Let
                    },
                    &Token::Identifier("x".into()),
                    &Token::Colon,
                    &Token::Equals,
                ]
            );
            assert!(
                cst.tree(cst.root())
                    .unwrap()
                    .to_string()
                    .contains(if keyword == "def" {
                        "Definition"
                    } else {
                        "LetBinding"
                    })
            );
            child(&cst, expression, CstKind::BinaryExpression).unwrap();
        }
    }

    #[test]
    fn missing_header_fields_and_initializers_produce_focused_expectations() {
        for keyword in ["def", "let"] {
            for (suffix, expected) in [
                ("", Expected::Item("identifier")),
                (" x", Expected::Token(&Token::Equals)),
                (" x =", Expected::Item("expression")),
                (" x = /*missing*/", Expected::Item("expression")),
                (" x = //missing\n", Expected::Item("expression")),
                (" x = /*unterminated", Expected::Item("expression")),
                (" = 42", Expected::Item("identifier")),
                (" : A = 42", Expected::Item("identifier")),
                (" x : = 42", Expected::Item("type annotation")),
                (" x : <T> = 42", Expected::Item("type")),
                (
                    " x : <T (T) -> T = 42",
                    Expected::Token(&Token::GreaterThan),
                ),
                (" x 42", Expected::Token(&Token::Equals)),
                (" x : A 42", Expected::Token(&Token::Equals)),
                (" x : @ = 42", Expected::Item("type annotation")),
                (" <Bad : A = 42", Expected::Item("identifier")),
                (" [bad] x = 42", Expected::Item("identifier")),
            ] {
                let source = format!("{keyword}{suffix}");
                let cst = checked(&source, keyword);
                assert_eq!(expectations(&cst), [expected], "{source:?}");
                declaration(&cst, keyword);
            }
            for suffix in ["", " x", " x =", " x : =", " x : <T> ="] {
                let cst = checked(&format!("{keyword}{suffix}"), keyword);
                assert!(child(&cst, declaration(&cst, keyword), CstKind::Expression).is_none());
            }
        }
    }

    #[test]
    fn header_recovery_retains_annotations_and_possible_initializers_without_synthesis() {
        for keyword in ["def", "let"] {
            for suffix in [
                " = 42",
                " : A = 42",
                " <Bad : A = 42",
                " [bad] x: A = 42",
                " x : @ = 42",
                " x : <T> = 42",
                " x : <T (T) -> T = 42",
                " x = | 42",
            ] {
                let source = format!("{keyword}{suffix}");
                let cst = checked(&source, keyword);
                let id = declaration(&cst, keyword);
                let expression = child(&cst, id, CstKind::Expression).unwrap();
                assert_eq!(cst.source().slice(expression), Some(" 42"), "{source:?}");
            }
            let cst = checked(&format!("{keyword} x 42 //tail\n"), keyword);
            let id = declaration(&cst, keyword);
            assert_eq!(
                cst.source()
                    .slice(child(&cst, id, CstKind::Expression).unwrap()),
                Some(" 42")
            );
            assert!(
                !cst.node(id)
                    .unwrap()
                    .children()
                    .iter()
                    .any(|id| cst.token(*id) == Some(&Token::Equals))
            );
            let cst = checked(&format!("{keyword} : = 42"), keyword);
            let id = declaration(&cst, keyword);
            assert!(child(&cst, id, CstKind::TypeAnnotation).is_none());
            assert_eq!(
                expectations(&cst),
                [
                    Expected::Item("identifier"),
                    Expected::Item("type annotation")
                ]
            );
        }
    }

    #[test]
    fn type_definition_annotations_keep_their_full_body_and_require_grouping_to_end() {
        for keyword in ["def", "let"] {
            for annotation in [
                "(type Alias)",
                "(type Alias = A)",
                "<T> (type Alias = Box<T>)",
                "type Alias = A",
            ] {
                let source = format!("{keyword} x: {annotation} = 42");
                let cst = checked(&source, keyword);
                assert!(cst.diagnostics().is_empty(), "{source:?}");
                let id = declaration(&cst, keyword);
                assert_eq!(
                    cst.source()
                        .slice(child(&cst, id, CstKind::TypeAnnotation).unwrap()),
                    Some(format!(" {annotation}").as_str())
                );
                assert_eq!(
                    cst.source()
                        .slice(child(&cst, id, CstKind::Expression).unwrap()),
                    Some(" 42")
                );
            }
            let cst = checked(&format!("{keyword} x: type Alias = value"), keyword);
            let id = declaration(&cst, keyword);
            assert_eq!(expectations(&cst), [Expected::Token(&Token::Equals)]);
            assert!(child(&cst, id, CstKind::Expression).is_none());
            let annotation = child(&cst, id, CstKind::TypeAnnotation).unwrap();
            assert_eq!(cst.source().slice(annotation), Some(" type Alias = value"));
        }
    }

    #[test]
    fn collection_annotations_end_at_their_bracket_before_literal_initializers() {
        for keyword in ["def", "let"] {
            for (annotation, errors) in [
                ("[type Alias = A | B, C]", 0),
                ("<T> [type Alias = T, [T]]", 0),
                ("<T [T]", 1),
            ] {
                let source = format!("{keyword} x: {annotation} = 42 //tail\n");
                let cst = checked(&source, keyword);
                assert_eq!(cst.diagnostics().len(), errors, "{source:?}");
                if errors != 0 {
                    assert_eq!(expectations(&cst), [Expected::Token(&Token::GreaterThan)]);
                }
                let declaration = declaration(&cst, keyword);
                let annotation_id = child(&cst, declaration, CstKind::TypeAnnotation).unwrap();
                assert_eq!(
                    cst.source().slice(annotation_id),
                    Some(format!(" {annotation}").as_str())
                );
                let ty = child(&cst, annotation_id, CstKind::Type).unwrap();
                child(&cst, ty, CstKind::Collection).unwrap();
                let initializer = child(&cst, declaration, CstKind::Expression).unwrap();
                assert_eq!(cst.source().slice(initializer), Some(" 42"));
                child(&cst, initializer, CstKind::NumericLiteralExpression).unwrap();
                assert!(child(&cst, initializer, CstKind::Collection).is_none());
            }
        }
    }

    #[test]
    fn initializers_reject_unsupported_expression_grammar_and_extra_declarations() {
        for keyword in ["def", "let"] {
            for suffix in [" x = | = ->", " x = def"] {
                let cst = checked(&format!("{keyword}{suffix}"), keyword);
                assert!(!expectations(&cst).is_empty());
                let id = declaration(&cst, keyword);
                assert!(child(&cst, id, CstKind::Expression).is_none());
            }
            let cst = checked(&format!("{keyword} x = @"), keyword);
            assert!(!cst.diagnostics().is_empty());
            assert_eq!(expectations(&cst), [Expected::Item("expression")]);
            for suffix in [
                " x = value\nlet next = other\ndef later = next",
                " x = type Alias = A",
                " f = (f) -> f",
                " x = ([)]",
                " x = ( /*missing",
            ] {
                let cst = checked(&format!("{keyword}{suffix}"), keyword);
                assert!(!cst.diagnostics().is_empty());
                child(&cst, declaration(&cst, keyword), CstKind::Expression).unwrap();
            }
            let cst = checked(&format!("{keyword} x = \"bad\\q\""), keyword);
            assert!(!cst.diagnostics().is_empty());
            assert!(expectations(&cst).is_empty());
            child(&cst, declaration(&cst, keyword), CstKind::Expression).unwrap();
            let cst = checked(&format!("{keyword} x = 42\nlet next = 43"), keyword);
            assert_eq!(expectations(&cst), [Expected::EndOfInput]);
        }
    }

    #[test]
    fn standalone_entries_require_their_own_keyword_and_do_not_extend_type_grammar() {
        for keyword in ["def", "let"] {
            for source in [
                "",
                " /*trivia*/ ",
                "type Name = A",
                "(def x = y)",
                "define x = y",
                "Let x = y",
            ] {
                let cst = checked(source, keyword);
                assert!(!expectations(&cst).is_empty());
                assert!(child(&cst, cst.root(), kind(keyword)).is_none());
            }
            let other = if keyword == "def" { "let" } else { "def" };
            let cst = checked(&format!("{other} x = value"), keyword);
            assert_eq!(
                expectations(&cst),
                [Expected::Token(if keyword == "def" {
                    &Token::Def
                } else {
                    &Token::Let
                })]
            );
            assert!(child(&cst, cst.root(), kind(keyword)).is_none());
            let source = format!("unexpected {keyword} x = 42");
            let cst = checked(&source, keyword);
            assert_eq!(expectations(&cst).len(), 1);
            declaration(&cst, keyword);
            let cst = assert_parse_with(&format!("{keyword} x = value"), crate::parse_type);
            assert!(!cst.diagnostics().is_empty());
            assert!(child(&cst, cst.root(), kind(keyword)).is_none());
        }
    }

    #[test]
    fn recognition_is_immutable_and_initial_failure_has_no_effects() {
        for keyword in [&Token::Def, &Token::Let] {
            let spelling = if keyword == &Token::Def { "def" } else { "let" };
            let source = format!("{spelling} x: <T> (T) -> T = 42 //tail\n");
            let cst = group(lex(&source));
            let before = cst.tree(cst.root()).unwrap().to_string();
            let spans = cst.source().span_count();
            let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
            let mut events = Vec::new();
            let mut recovery = Recovery::default();
            parse_declaration(&mut cursor, &mut events, &mut recovery, keyword).unwrap();
            assert!(cursor.peek().is_none());
            assert!(!cursor.remaining().is_empty());
            assert!(recovery.diagnostics.is_empty());
            assert_eq!(recovery.depth, 0);
            assert_eq!(cst.source().span_count(), spans);
            assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);
            for source in ["", " /*trivia*/ ", "name = value", "type A"] {
                let cst = group(lex(source));
                let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
                let mut events = vec![Event::Placeholder];
                let error = cursor.error(Expected::Token(keyword));
                assert_eq!(
                    parse_declaration(&mut cursor, &mut events, &mut recovery, keyword),
                    Err(error)
                );
                assert_eq!(cursor.position(), 0);
                assert_eq!(events, [Event::Placeholder]);
                assert!(recovery.diagnostics.is_empty());
                assert_eq!(recovery.depth, 0);
            }
        }
    }

    #[test]
    fn declarations_keep_annotation_and_initializer_nesting_budgets_separate() {
        for keyword in ["def", "let"] {
            for depth in [MAX_TYPE_NESTING, MAX_TYPE_NESTING + 1] {
                let source = format!(
                    "{keyword} x: <T> {}A{} = 42",
                    "Box<".repeat(depth),
                    ">".repeat(depth)
                );
                let cst = checked(&source, keyword);
                assert_eq!(
                    cst.diagnostics().len(),
                    usize::from(depth > MAX_TYPE_NESTING)
                );
                child(&cst, declaration(&cst, keyword), CstKind::Expression).unwrap();
            }
            for depth in [
                crate::MAX_EXPRESSION_NESTING,
                crate::MAX_EXPRESSION_NESTING + 1,
            ] {
                let source = format!(
                    "{keyword} x: {}T{} = {}value{}",
                    "Box<".repeat(MAX_TYPE_NESTING),
                    ">".repeat(MAX_TYPE_NESTING),
                    "[".repeat(depth),
                    "]".repeat(depth)
                );
                let cst = checked(&source, keyword);
                assert_eq!(
                    cst.diagnostics().len(),
                    usize::from(depth > crate::MAX_EXPRESSION_NESTING)
                );
                if depth > crate::MAX_EXPRESSION_NESTING {
                    assert_eq!(
                        cst.diagnostics()[0].kind,
                        DiagnosticKind::ExpressionNestingLimitExceeded {
                            limit: crate::MAX_EXPRESSION_NESTING,
                        }
                    );
                }
            }
            for source in [
                format!(
                    "{keyword} x = {}value{}",
                    "(".repeat(4096),
                    ")".repeat(4096)
                ),
                format!("{keyword} {}: A = value", "<Bad".repeat(4096)),
                format!("{keyword} x = {}", "value ".repeat(4096)),
            ] {
                checked(&source, keyword);
            }
        }
    }

    #[test]
    fn postfix_initializers_share_standalone_shapes_after_header_recovery() {
        let body = "foo.bar((a,b), [x,],)[i,j]().next[]";
        for keyword in ["def", "let"] {
            for annotation in ["", ": <T> [T]", ": (type Alias<T> = {value: T, ..})"] {
                for (between, expected) in [
                    (" =", None),
                    ("", Some(Expected::Token(&Token::Equals))),
                    (" = | &", Some(Expected::Item("expression"))),
                ] {
                    let source =
                        format!("{keyword} x{annotation}{between} /*body*/ {body} //tail\n");
                    let cst = checked(&source, keyword);
                    assert_eq!(
                        expectations(&cst),
                        expected.into_iter().collect::<Vec<_>>(),
                        "{source:?}"
                    );
                    let id = declaration(&cst, keyword);
                    let initializer = child(&cst, id, CstKind::Expression).unwrap();
                    assert_eq!(
                        cst.source().slice(initializer),
                        Some(format!(" /*body*/ {body}").as_str())
                    );
                    let standalone = crate::parse_expression(lex(format!(" /*body*/ {body}")));
                    let expression =
                        child(&standalone, standalone.root(), CstKind::Expression).unwrap();
                    assert_eq!(
                        cst.tree(initializer).unwrap().to_string(),
                        standalone.tree(expression).unwrap().to_string()
                    );
                }
            }
        }
    }

    #[test]
    fn postfix_initializers_attach_across_newlines_but_do_not_parse_later_declarations() {
        for keyword in ["def", "let"] {
            let source = format!("{keyword} x = foo\n.bar\n(x)\n[i][]\nlet next = y()");
            let cst = checked(&source, keyword);
            assert_eq!(expectations(&cst), [Expected::EndOfInput]);
            assert_eq!(&source[cst.diagnostics()[0].span.range()], "let");
            let id = declaration(&cst, keyword);
            let initializer = child(&cst, id, CstKind::Expression).unwrap();
            assert_eq!(
                cst.source().slice(initializer),
                Some(" foo\n.bar\n(x)\n[i][]")
            );
            let error = child(&cst, cst.root(), CstKind::Error).unwrap();
            assert_eq!(cst.source().slice(error), Some("\nlet next = y()"));
            for body in ["foo(a,,b)[i].tail", "foo.[i](x).tail", "foo([a).tail"] {
                let standalone = crate::parse_expression(lex(format!(" {body}")));
                let source = format!("{keyword} x: [A] = {body}");
                let cst = checked(&source, keyword);
                let initializer =
                    child(&cst, declaration(&cst, keyword), CstKind::Expression).unwrap();
                let expression =
                    child(&standalone, standalone.root(), CstKind::Expression).unwrap();
                assert_eq!(
                    cst.tree(initializer).unwrap().to_string(),
                    standalone.tree(expression).unwrap().to_string()
                );
                assert_eq!(expectations(&cst), expectations(&standalone));
            }
        }
    }

    #[test]
    fn full_type_depth_does_not_reduce_postfix_initializer_depth() {
        let limit = crate::MAX_EXPRESSION_NESTING;
        for keyword in ["def", "let"] {
            for depth in [limit, limit + 1] {
                let source = format!(
                    "{keyword} x: {}T{} = {}x{}.tail()[]",
                    "Box<".repeat(MAX_TYPE_NESTING),
                    ">".repeat(MAX_TYPE_NESTING),
                    "f(".repeat(depth),
                    ")".repeat(depth)
                );
                let cst = checked(&source, keyword);
                assert_eq!(cst.diagnostics().len(), usize::from(depth > limit));
                if depth > limit {
                    assert_eq!(
                        cst.diagnostics()[0].kind,
                        DiagnosticKind::ExpressionNestingLimitExceeded { limit }
                    );
                }
                let initializer =
                    child(&cst, declaration(&cst, keyword), CstKind::Expression).unwrap();
                let chain = child(&cst, initializer, CstKind::PostfixExpression).unwrap();
                for kind in [
                    CstKind::ProjectionSuffix,
                    CstKind::CallSuffix,
                    CstKind::IndexSuffix,
                ] {
                    child(&cst, chain, kind).unwrap();
                }
            }
        }
    }

    #[test]
    fn record_initializers_share_standalone_recovery_and_keep_type_nodes_distinct() {
        for keyword in ["def", "let"] {
            for body in [
                "{x: 1, nested: {y: f({z: 2})[i]},}.nested",
                "{bad: good: 2}",
                "{bad: f. good: 2}.good",
                "{: f(), good: 2}",
            ] {
                for equals in [" =", ""] {
                    let header = format!("{keyword} x: {{value: [A], ..}}{equals}");
                    let source = format!("{header} {body} //tail\n");
                    let cst = checked(&source, keyword);
                    let id = declaration(&cst, keyword);
                    let annotation = child(&cst, id, CstKind::TypeAnnotation).unwrap();
                    let ty = child(&cst, annotation, CstKind::Type).unwrap();
                    child(&cst, ty, CstKind::Record).unwrap();
                    let initializer = child(&cst, id, CstKind::Expression).unwrap();
                    assert_eq!(
                        cst.source().slice(initializer),
                        Some(format!(" {body}").as_str())
                    );
                    let standalone = crate::parse_expression(lex(format!(" {body}")));
                    let expression =
                        child(&standalone, standalone.root(), CstKind::Expression).unwrap();
                    assert_eq!(
                        cst.tree(initializer).unwrap().to_string(),
                        standalone.tree(expression).unwrap().to_string()
                    );
                    let mut expected = Vec::new();
                    if equals.is_empty() {
                        expected.push(Expected::Token(&Token::Equals));
                    }
                    expected.extend(expectations(&standalone));
                    // A missing `=` and an initial record error highlight different
                    // tokens, so neither suppresses the other's expectation.
                    assert_eq!(expectations(&cst), expected, "{source:?}");
                }
            }
        }
    }

    #[test]
    fn record_initializers_restore_budgets_after_full_depth_annotations() {
        let limit = crate::MAX_EXPRESSION_NESTING;
        for keyword in ["def", "let"] {
            for depth in [limit - 1, limit] {
                let source = format!(
                    "{keyword} x: {}T{} = {{deep: {}x{}, next: {{value: y}}}}.next[]",
                    "Box<".repeat(MAX_TYPE_NESTING),
                    ">".repeat(MAX_TYPE_NESTING),
                    "{child:".repeat(depth),
                    "}".repeat(depth)
                );
                let cst = checked(&source, keyword);
                assert_eq!(cst.diagnostics().len(), usize::from(depth == limit));
                if depth == limit {
                    assert_eq!(
                        cst.diagnostics()[0].kind,
                        DiagnosticKind::ExpressionNestingLimitExceeded { limit }
                    );
                }
                let initializer =
                    child(&cst, declaration(&cst, keyword), CstKind::Expression).unwrap();
                let chain = child(&cst, initializer, CstKind::PostfixExpression).unwrap();
                let record = child(&cst, chain, CstKind::RecordExpression).unwrap();
                let group = cst.node(record).unwrap().children()[0];
                let next = cst
                    .node(group)
                    .unwrap()
                    .children()
                    .iter()
                    .filter_map(|id| cst.node(*id))
                    .filter(|node| node.kind() == CstKind::RecordField)
                    .nth(1)
                    .unwrap();
                let value = next
                    .children()
                    .iter()
                    .find(|id| {
                        cst.node(**id)
                            .is_some_and(|node| node.kind() == CstKind::Expression)
                    })
                    .unwrap();
                child(&cst, *value, CstKind::RecordExpression).unwrap();
                child(&cst, chain, CstKind::ProjectionSuffix).unwrap();
                child(&cst, chain, CstKind::IndexSuffix).unwrap();
            }
        }
    }

    #[test]
    fn all_utf8_declaration_truncations_preserve_the_source() {
        for keyword in ["def", "let"] {
            for suffix in [
                " x: \"é\" = \"é\\\"🦀\\\\\\n\\0\" //tail\r\n",
                " x: -001.0200 = -001.0200 //tail\n",
                " x: -123/000 = -123/000 //tail\n",
                " /*é🦀*/ map: <A, B,> (List<A>, (A) -> B) -> List<B> = f([x]) //tail\n",
                " x: (type Alias<T> = {value: T, ..}) = \"é\\q\"",
                " x: <T> [type Alias = T | [T], (T) -> [T],] = [value] //é\n",
                " <Bad : <T (T) -> T = ([)]",
                " x: A | = value",
                " x: Box<A = value",
                " x: <T> [T] = foo(\"é🦀\", (x,y),).field[i]()[].next //tail\r\n",
                " x: [A] = foo. /*é🦀*/ 0 recovered([x,,y]).next[]",
                " /*é🦀*/ x: {point: [T], ..} = {point: {x: \"é🦀\"}, point: f()[i],}.point[] //tail\r\n",
                " x = {bad: f. /*é🦀*/ good: {value: \"é\\q\"}, : x}.good()",
            ] {
                let source = format!("{keyword}{suffix}");
                for end in 0..=source.len() {
                    if source.is_char_boundary(end) {
                        checked(&source[..end], keyword);
                    }
                }
            }
        }
    }

    fn expression_sources() -> BoxedStrategy<String> {
        let atom = prop_oneof![
            "-?[0-9]{1,40}",
            "-?[0-9]{1,40}\\.[0-9]{1,40}",
            "-?[0-9]{1,40}/[0-9]{1,40}",
            "\"[a-zA-Z0-9 é🦀]{0,40}\"",
            prop::sample::select(vec!["name", "()", "[]", "{}"]).prop_map(str::to_owned),
        ];
        atom.prop_recursive(3, 48, 6, |inner| {
            prop_oneof![
                inner.clone().prop_map(|body| format!("({body})")),
                prop::collection::vec(inner.clone(), 0..4)
                    .prop_map(|items| format!("[{}]", items.join(", "))),
                inner.clone().prop_map(|body| format!("({body},)")),
                prop::collection::vec(
                    (
                        prop::sample::select(vec!["x", "_field2", "forall"]),
                        inner.clone()
                    ),
                    0..4,
                )
                .prop_map(|fields| {
                    let body = fields
                        .into_iter()
                        .map(|(name, value)| format!("{name}: {value},"))
                        .collect::<Vec<_>>()
                        .join(" ");
                    format!("{{{body}}}")
                }),
                (inner.clone(), prop::collection::vec(inner, 0..4)).prop_map(
                    |(receiver, items)| format!(
                        "{receiver} /*gap*/ .field({})[i][]",
                        items.join(", ")
                    )
                ),
            ]
        })
        .boxed()
    }

    proptest! {
        #[test]
        fn generated_record_initializer_recovery_matches_standalone_shapes_and_diagnostics(
            keyword in prop::sample::select(vec!["def", "let"]),
            value in expression_sources(),
            annotation in prop::sample::select(vec!["{value: [T], ..}", "<T> [T]", "(type Alias = A)"]),
        ) {
            let body = format!("{{bad: f. good: {value}}}.good");
            let header = format!(" /*lead*/ {keyword} binding: {annotation} =");
            let source = format!("{header} /*body*/ {body} //tail\n");
            let cst = checked(&source, keyword);
            let standalone = crate::parse_expression(lex(format!(" /*body*/ {body}")));
            prop_assert_eq!(expectations(&cst), [Expected::Item("identifier")]);
            prop_assert_eq!(cst.diagnostics().len(), standalone.diagnostics().len());
            let initializer = child(&cst, declaration(&cst, keyword), CstKind::Expression).unwrap();
            let expression = child(&standalone, standalone.root(), CstKind::Expression).unwrap();
            prop_assert_eq!(cst.tree(initializer).unwrap().to_string(),
                standalone.tree(expression).unwrap().to_string());
            for (actual, expected) in cst.diagnostics().iter().zip(standalone.diagnostics()) {
                prop_assert_eq!(actual.kind, expected.kind);
                prop_assert_eq!(actual.span.start, header.len() + expected.span.start);
                prop_assert_eq!(actual.span.end, header.len() + expected.span.end);
            }
        }

        #[test]
        fn generated_valid_declarations_preserve_annotations_and_expression_initializers(
            keyword in prop::sample::select(vec!["def", "let"]),
            name in prop::sample::select(vec!["x", "_name", "forall"]),
            annotation in prop::option::of(prop::sample::select(vec![
                "A", "Box<A,>", "(A) -> B | C", "<T, T,> (T) -> T", "<> A",
                "{value: -1/0, ..}", "(type Alias = A)",
                "[]", "[A, [B, C],]", "<T> [T]", "[type Alias = A | B]",
            ])),
            expression in expression_sources(),
        ) {
            let prefix = annotation.map(|annotation| format!(" /*colon*/ : /*type*/ {annotation}")).unwrap_or_default();
            let source = format!(" /*lead*/ {keyword} {name}{prefix} /*equals*/ = /*body*/ {expression} //tail\n");
            let cst = checked(&source, keyword);
            prop_assert!(cst.diagnostics().is_empty());
            let id = declaration(&cst, keyword);
            prop_assert_eq!(child(&cst, id, CstKind::TypeAnnotation).is_some(), annotation.is_some());
            let initializer = child(&cst, id, CstKind::Expression).unwrap();
            let expected = format!(" /*body*/ {expression}");
            prop_assert_eq!(cst.source().slice(initializer), Some(expected.as_str()));
            let standalone = crate::parse_expression(lex(&expected));
            prop_assert!(standalone.diagnostics().is_empty());
            let standalone_expression = child(&standalone, standalone.root(), CstKind::Expression).unwrap();
            prop_assert_eq!(cst.tree(initializer).unwrap().to_string(),
                standalone.tree(standalone_expression).unwrap().to_string());
        }

        #[test]
        fn malformed_headers_share_identical_recovery_except_for_the_keyword_and_node_kind(
            parts in prop::collection::vec(prop::sample::select(vec![
                "A", "<", ">", ",", "def", "let", "type", "=", "->", "|", "&", "::",
                ":", "..", "(", ")", "[", "]", "{", "}", "/*é*/", "//tail\n", "@",
                "\"ok\"", "\"bad\\q\"", "-1/0",
                "0", "-42", "001.0200", "-0/0", "\"unterminated\n",
                ".", "f(x)[i].field", ".0", "()[].next", "(a,,b)", "[(x,)]",
                "{x: f()[i],}", "{bad: good: 2}", "{bad: f. good: 2}", "{..other}",
            ]), 0..100),
        ) {
            let tail = parts.join(" ");
            let definition = checked(&format!("def {tail}"), "def");
            let binding = checked(&format!("let {tail}"), "let");
            prop_assert_eq!(definition.diagnostics(), binding.diagnostics());
            prop_assert_eq!(definition.source().span_count(), binding.source().span_count());
            for index in definition.tokens().len()..definition.source().span_count() {
                let id = definition.source().id(index).unwrap();
                let left = definition.node(id).unwrap();
                let right = binding.node(id).unwrap();
                // Only the root declaration changes kind. Declarations nested
                // in the common initializer must stay identical.
                prop_assert_eq!(left.kind(), if id == declaration(&binding, "let") { CstKind::Definition } else { right.kind() });
                prop_assert_eq!(left.children(), right.children());
                prop_assert_eq!(definition.source().span(id), binding.source().span(id));
            }
        }
    }
}
