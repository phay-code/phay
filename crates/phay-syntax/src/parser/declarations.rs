//! Shared `def`/`let` headers followed by opaque initializer input.
//!
//! Only the keyword and resulting CST kind differ. Type annotations use their
//! existing full-type rule; expressions retain the whole remaining scope.
//! Binding, visibility, recursion, and polymorphism checks do not occur here.

use super::grammar::{Event, GrammarKind, Recovery, parse_node, skip_to};
use super::{Cursor, Expected, ParseError, annotations, expressions};
use crate::token::Token;

/// Parses `keyword Identifier [ ":" TypeAnnotation ] "=" Expression`.
/// `keyword` must be `Def` or `Let`. Initial failure consumes nothing and emits
/// no events; a recognized keyword commits even if the entire header is missing.
/// Name recovery preserves `:` and `=` even inside skipped unbalanced angle text.
/// Missing `=` is diagnosed without discarding a possible initializer; the
/// expression stub then owns all remaining significant input and its trivia.
/// Missing fields never create synthetic tokens or empty placeholder nodes.
pub(super) fn parse_declaration(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    keyword: &'static Token,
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
        if !matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
            recovery.report_once(cursor.error(Expected::Item("identifier")));
            skip_to(
                cursor,
                events,
                |cursor| {
                    matches!(cursor.peek_token(), Some(Token::Identifier(_)))
                        || header_marker(cursor)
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
        }
        Ok(())
    })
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
    use crate::source::CstId;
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
                let source = format!("{keyword} name{annotation} = implementation");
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
                assert_eq!(cst.source().slice(expression), Some(" implementation"));
            }
        }
    }

    #[test]
    fn declaration_and_child_spans_retain_real_header_punctuation_and_trivia() {
        for keyword in ["def", "let"] {
            let source = format!(
                " /*lead*/ {keyword} /*name*/ x /*colon*/ : /*type*/ <T,> (T) -> T /*equals*/ = /*body*/ f(x, [y]) //tail\n"
            );
            let cst = checked(&source, keyword);
            assert!(cst.diagnostics().is_empty());
            let id = declaration(&cst, keyword);
            assert_eq!(cst.source().slice(id), Some(source.as_str()));
            let annotation = child(&cst, id, CstKind::TypeAnnotation).unwrap();
            assert_eq!(
                cst.source().slice(annotation),
                Some(" /*type*/ <T,> (T) -> T")
            );
            let expression = child(&cst, id, CstKind::Expression).unwrap();
            assert_eq!(
                cst.source().slice(expression),
                Some(" /*body*/ f(x, [y]) //tail\n")
            );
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
            // The initializer's groups are original opaque groups, not type nodes.
            let grouped = group(lex(&source));
            for id in cst.node(expression).unwrap().children() {
                if let Some(node) = cst.node(*id) {
                    let original = grouped.node(*id).unwrap();
                    assert_eq!(node.kind(), original.kind());
                    assert_eq!(node.children(), original.children());
                }
            }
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
                (" = value", Expected::Item("identifier")),
                (" : A = value", Expected::Item("identifier")),
                (" x : = value", Expected::Item("type annotation")),
                (" x : <T> = value", Expected::Item("type")),
                (
                    " x : <T (T) -> T = value",
                    Expected::Token(&Token::GreaterThan),
                ),
                (" x value", Expected::Token(&Token::Equals)),
                (" x : A value", Expected::Token(&Token::Equals)),
                (" x : @ = value", Expected::Item("type annotation")),
                (" <Bad : A = value", Expected::Item("identifier")),
                (" [bad] x = value", Expected::Item("identifier")),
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
                " = value",
                " : A = value",
                " <Bad : A = value",
                " [bad] x: A = value",
                " x : @ = value",
                " x : <T> = value",
                " x : <T (T) -> T = value",
            ] {
                let source = format!("{keyword}{suffix}");
                let cst = checked(&source, keyword);
                let id = declaration(&cst, keyword);
                let expression = child(&cst, id, CstKind::Expression).unwrap();
                assert_eq!(cst.source().slice(expression), Some(" value"), "{source:?}");
            }
            let cst = checked(&format!("{keyword} x value //tail\n"), keyword);
            let id = declaration(&cst, keyword);
            assert_eq!(
                cst.source()
                    .slice(child(&cst, id, CstKind::Expression).unwrap()),
                Some(" value //tail\n")
            );
            assert!(
                !cst.node(id)
                    .unwrap()
                    .children()
                    .iter()
                    .any(|id| cst.token(*id) == Some(&Token::Equals))
            );
            let cst = checked(&format!("{keyword} : = value"), keyword);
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
                let source = format!("{keyword} x: {annotation} = value");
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
                    Some(" value")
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
    fn collection_annotations_end_at_their_bracket_and_initializers_remain_opaque() {
        for keyword in ["def", "let"] {
            for (annotation, errors) in [
                ("[type Alias = A | B, C]", 0),
                ("<T> [type Alias = T, [T]]", 0),
                ("<T [T]", 1),
            ] {
                let source = format!("{keyword} x: {annotation} = [value] //tail\n");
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
                assert_eq!(cst.source().slice(initializer), Some(" [value] //tail\n"));
                let brackets = child(
                    &cst,
                    initializer,
                    CstKind::Group(crate::token::Delimiter::Bracket),
                )
                .unwrap();
                assert_eq!(cst.source().slice(brackets), Some("[value]"));
                assert!(child(&cst, initializer, CstKind::Collection).is_none());
            }
        }
    }

    #[test]
    fn initializers_are_opaque_and_do_not_separate_or_semantically_validate_declarations() {
        for keyword in ["def", "let"] {
            for suffix in [
                " x = x",
                " f: <T> (T) -> T = f",
                " x = | = ->",
                " x = value\nlet next = other\ndef later = next",
                " x = type Alias = A",
                " f = (f) -> f",
            ] {
                let cst = checked(&format!("{keyword}{suffix}"), keyword);
                assert!(cst.diagnostics().is_empty());
                let id = declaration(&cst, keyword);
                child(&cst, id, CstKind::Expression).unwrap();
            }
            for suffix in [" x = @", " x = ([)]", " x = \"bad\\q\"", " x = ( /*missing"] {
                let cst = checked(&format!("{keyword}{suffix}"), keyword);
                assert!(!cst.diagnostics().is_empty());
                assert!(expectations(&cst).is_empty());
            }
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
            let source = format!("unexpected {keyword} x = value");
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
            let source = format!("{spelling} x: <T> (T) -> T = f(x) //tail\n");
            let cst = group(lex(&source));
            let before = cst.tree(cst.root()).unwrap().to_string();
            let spans = cst.source().span_count();
            let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
            let mut events = Vec::new();
            let mut recovery = Recovery::default();
            parse_declaration(&mut cursor, &mut events, &mut recovery, keyword).unwrap();
            assert!(cursor.remaining().is_empty());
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
    fn declaration_headers_add_no_type_depth_and_initializers_remain_nonrecursive() {
        for keyword in ["def", "let"] {
            for depth in [MAX_TYPE_NESTING, MAX_TYPE_NESTING + 1] {
                let source = format!(
                    "{keyword} x: <T> {}A{} = value",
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
    fn all_utf8_declaration_truncations_preserve_the_source() {
        for keyword in ["def", "let"] {
            for suffix in [
                " /*é🦀*/ map: <A, B,> (List<A>, (A) -> B) -> List<B> = f([x]) //tail\n",
                " x: (type Alias<T> = {value: T, ..}) = \"é\\q\"",
                " x: <T> [type Alias = T | [T], (T) -> [T],] = [value] //é\n",
                " <Bad : <T (T) -> T = ([)]",
                " x: A | = value",
                " x: Box<A = value",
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

    proptest! {
        #[test]
        fn generated_valid_declarations_preserve_annotations_and_opaque_initializers(
            keyword in prop::sample::select(vec!["def", "let"]),
            name in prop::sample::select(vec!["x", "_name", "forall"]),
            annotation in prop::option::of(prop::sample::select(vec![
                "A", "Box<A,>", "(A) -> B | C", "<T, T,> (T) -> T", "<> A",
                "{value: -1/0, ..}", "(type Alias = A)",
                "[]", "[A, [B, C],]", "<T> [T]", "[type Alias = A | B]",
            ])),
            expression in prop::sample::select(vec!["value", "[value]", "f(x, [y])", "| = ->", "def a = x\nlet b = y", "\"é\""]),
        ) {
            let prefix = annotation.map(|annotation| format!(" /*colon*/ : /*type*/ {annotation}")).unwrap_or_default();
            let source = format!(" /*lead*/ {keyword} {name}{prefix} /*equals*/ = /*body*/ {expression} //tail\n");
            let cst = checked(&source, keyword);
            prop_assert!(cst.diagnostics().is_empty());
            let id = declaration(&cst, keyword);
            prop_assert_eq!(child(&cst, id, CstKind::TypeAnnotation).is_some(), annotation.is_some());
            let initializer = child(&cst, id, CstKind::Expression).unwrap();
            let expected = format!(" /*body*/ {expression} //tail\n");
            prop_assert_eq!(cst.source().slice(initializer), Some(expected.as_str()));
        }

        #[test]
        fn malformed_headers_share_identical_recovery_except_for_the_keyword_and_node_kind(
            parts in prop::collection::vec(prop::sample::select(vec![
                "A", "<", ">", ",", "def", "let", "type", "=", "->", "|", "&", "::",
                ":", "..", "(", ")", "[", "]", "{", "}", "/*é*/", "//tail\n", "@",
                "\"ok\"", "\"bad\\q\"", "-1/0",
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
                prop_assert_eq!(left.kind(), if right.kind() == CstKind::LetBinding { CstKind::Definition } else { right.kind() });
                prop_assert_eq!(left.children(), right.children());
                prop_assert_eq!(definition.source().span(id), binding.source().span(id));
            }
        }
    }
}
