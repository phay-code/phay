//! Optional type-parameter prefixes followed by a full type.
//!
//! Annotations wrap existing type grammar without becoming type atoms themselves.
//! Parameter lists share identifier-only recognition with type definitions, but
//! recover at annotation type starts rather than definition header markers.

use super::grammar::{Event, GrammarKind, Recovery, parse_node, skip_to};
use super::{Cursor, Expected, ParseError, parameters, types};
use crate::token::Token;

/// Parses `[ TypeParameters ] Type`, excluding any preceding declaration colon.
/// Initial failure consumes nothing and emits no events. A `<` commits to an
/// annotation even if its list or following type is missing. The prefix adds
/// no recursive type depth and performs no binding or polymorphism checks.
pub(super) fn parse_annotation(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !starts_annotation(cursor) {
        return Err(cursor.error(Expected::Item("type annotation")));
    }
    parse_node(
        GrammarKind::TypeAnnotation,
        cursor,
        events,
        |cursor, events| {
            if cursor.at(&Token::LessThan) {
                parameters::parse_parameters(cursor, events, recovery, parameter_boundary)?;
            }
            if !types::starts_type(cursor) {
                recovery.report_once(cursor.error(Expected::Item("type")));
                skip_to(
                    cursor,
                    events,
                    |cursor| types::starts_type(cursor) || at_boundary(cursor),
                    |cursor| cursor.at(&Token::Equals),
                );
            }
            if types::starts_type(cursor) {
                types::parse_type(cursor, events, recovery)?;
            }
            Ok(())
        },
    )
}

/// A leading parameter list or any ordinary type starts an annotation.
pub(super) fn starts_annotation(cursor: &Cursor<'_>) -> bool {
    cursor.at(&Token::LessThan) || types::starts_type(cursor)
}

/// Non-identifier type starts cannot be parameter names. Keep them for the
/// annotation type if `>` is missing, including within skipped angle text.
/// Identifiers remain ambiguous with additional parameters and stay list-local.
fn parameter_boundary(cursor: &Cursor<'_>) -> bool {
    (types::starts_type(cursor) && !matches!(cursor.peek_token(), Some(Token::Identifier(_))))
        || matches!(
            cursor.peek_token(),
            Some(Token::Equals | Token::Pipe | Token::Ampersand)
        )
}

/// Leave list punctuation and any initializer marker for the enclosing rule.
/// Complete `Type` parsing still gives type-definition bodies their usual greedy `=`.
fn at_boundary(cursor: &Cursor<'_>) -> bool {
    matches!(
        cursor.peek_token(),
        Some(Token::Comma | Token::GreaterThan | Token::Equals)
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cst::{Cst, CstKind};
    use crate::diagnostic::DiagnosticKind;
    use crate::parser::tests::assert_parse_with;
    use crate::source::CstId;
    use crate::{MAX_TYPE_NESTING, group, lex, parse_type, parse_type_annotation};
    use proptest::prelude::*;

    /// Shared end-to-end ownership, identity, span, and diagnostic invariants.
    fn checked(source: &str) -> Cst {
        assert_parse_with(source, parse_type_annotation)
    }

    fn child(cst: &Cst, parent: CstId, kind: CstKind) -> Option<CstId> {
        cst.node(parent)?
            .children()
            .iter()
            .copied()
            .find(|id| cst.node(*id).is_some_and(|node| node.kind() == kind))
    }

    fn annotation(cst: &Cst) -> CstId {
        child(cst, cst.root(), CstKind::TypeAnnotation).unwrap()
    }

    fn names(cst: &Cst, parameters: CstId) -> Vec<&str> {
        cst.node(parameters)
            .unwrap()
            .children()
            .iter()
            .filter_map(|id| match cst.token(*id) {
                Some(Token::Identifier(name)) => Some(name.as_str()),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn optional_parameter_prefixes_preserve_absence_empty_lists_names_and_trailing_commas() {
        for (source, expected) in [
            ("A", None),
            ("<> A", Some(vec![])),
            ("<T> T", Some(vec!["T"])),
            ("<A, B,> (A) -> B", Some(vec!["A", "B"])),
            ("<T, T, _X, forall> T", Some(vec!["T", "T", "_X", "forall"])),
            ("< /*empty*/ > -1/0", Some(vec![])),
        ] {
            let cst = checked(source);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            let wrapper = annotation(&cst);
            let parameters = child(&cst, wrapper, CstKind::TypeParameters);
            assert_eq!(parameters.is_some(), expected.is_some());
            if let (Some(parameters), Some(expected)) = (parameters, expected) {
                assert_eq!(names(&cst, parameters), expected);
            }
            child(&cst, wrapper, CstKind::Type).unwrap();
        }
    }

    #[test]
    fn annotations_accept_every_type_form_but_do_not_extend_the_type_atom_grammar() {
        for body in [
            "module::Box<T>(U)",
            "A | B & C",
            "()",
            "(A, B,)",
            "[]",
            "[T]",
            "[T, (T) -> [U], type Alias = [T, U],]",
            "{ value: T, .. }",
            r#""ok""#,
            "-001.0200",
            "-1/0",
            "(List<A>, (A) -> B) -> List<B>",
            "type Alias<U> = Box<T, U>",
        ] {
            for prefix in ["", "<T,> ", "<> "] {
                let source = format!("{prefix}{body}");
                assert!(checked(&source).diagnostics().is_empty(), "{source:?}");
            }
        }
        for source in [
            ": A",
            "<T><U> T",
            "<T: A> T",
            "<module::T> T",
            "<Box<T>> T",
            "<42> T",
            "<(A) -> B> T",
            "<[T]> T",
            "<def> T",
            "<,> A",
            "<T,,> T",
        ] {
            assert!(!checked(source).diagnostics().is_empty(), "{source:?}");
        }
        assert!(
            !assert_parse_with("<T> (T) -> T", parse_type)
                .diagnostics()
                .is_empty()
        );
        let cst = checked("A B");
        assert_eq!(cst.diagnostics().len(), 1);
        assert_eq!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::ExpectedSyntax {
                expected: Expected::EndOfInput
            }
        );
        let ty = child(&cst, annotation(&cst), CstKind::Type).unwrap();
        assert_eq!(cst.source().slice(ty), Some("A"));
    }

    #[test]
    fn annotation_nodes_preserve_trivia_real_parameter_delimiters_and_nested_binders() {
        let source = " /*lead*/ < /*p*/ T, > /*between*/ (T) -> {x: T} //tail";
        let cst = checked(source);
        assert!(cst.diagnostics().is_empty());
        let wrapper = annotation(&cst);
        let parameters = child(&cst, wrapper, CstKind::TypeParameters).unwrap();
        let node = cst.node(parameters).unwrap();
        assert_eq!(
            cst.token(node.opening_delimiter().unwrap()),
            Some(&Token::LessThan)
        );
        assert_eq!(
            cst.token(node.closing_delimiter().unwrap()),
            Some(&Token::GreaterThan)
        );
        assert_eq!(cst.source().slice(parameters), Some("< /*p*/ T, >"));
        let ty = child(&cst, wrapper, CstKind::Type).unwrap();
        assert_eq!(cst.source().slice(ty), Some(" /*between*/ (T) -> {x: T}"));
        assert_eq!(
            cst.source().slice(wrapper),
            Some(" /*lead*/ < /*p*/ T, > /*between*/ (T) -> {x: T}")
        );
        assert!(
            cst.tree(cst.root())
                .unwrap()
                .to_string()
                .contains("TypeAnnotation")
        );
        child(&cst, ty, CstKind::FunctionType).unwrap();
        let cst = checked("<T> type Alias<U,> = (T, U) -> T | U");
        let wrapper = annotation(&cst);
        assert_eq!(
            names(&cst, child(&cst, wrapper, CstKind::TypeParameters).unwrap()),
            ["T"]
        );
        let ty = child(&cst, wrapper, CstKind::Type).unwrap();
        let definition = child(&cst, ty, CstKind::TypeDefinition).unwrap();
        assert_eq!(
            names(
                &cst,
                child(&cst, definition, CstKind::TypeParameters).unwrap()
            ),
            ["U"]
        );
    }

    #[test]
    fn incomplete_parameter_lists_and_types_recover_without_synthetic_nodes() {
        for (source, expected) in [
            ("<>", Expected::Item("type")),
            ("<T>", Expected::Item("type")),
            ("<T,> /*tail*/", Expected::Item("type")),
            ("<T", Expected::Token(&Token::GreaterThan)),
            ("<", Expected::Token(&Token::GreaterThan)),
            ("<T T> A", Expected::Token(&Token::Comma)),
            ("<T,,U> A", Expected::Item("identifier")),
            ("<T (T) -> T", Expected::Token(&Token::GreaterThan)),
            ("<T [T]", Expected::Token(&Token::GreaterThan)),
            ("<T, [T]", Expected::Token(&Token::GreaterThan)),
            ("<T<Bad [T]", Expected::Token(&Token::Comma)),
            ("<T {x: T}", Expected::Token(&Token::GreaterThan)),
            ("<T \"ok\"", Expected::Token(&Token::GreaterThan)),
            ("<T -1/2", Expected::Token(&Token::GreaterThan)),
            ("<T type U = A", Expected::Token(&Token::GreaterThan)),
            ("<T> = A", Expected::Item("type")),
            ("<T> [Bad] A", Expected::EndOfInput),
            ("<T> | A", Expected::Item("type")),
            ("<T> <Bad> A", Expected::Item("type")),
        ] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert_eq!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::ExpectedSyntax { expected },
                "{source:?}"
            );
        }
        for source in ["<T>", "<>", "<T,> /*tail*/"] {
            let cst = checked(source);
            assert!(child(&cst, annotation(&cst), CstKind::Type).is_none());
        }
        for source in ["", " /*only trivia*/ "] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1);
            assert!(child(&cst, cst.root(), CstKind::TypeAnnotation).is_none());
        }
        for (source, kind) in [
            ("<T (T) -> T", CstKind::FunctionType),
            ("<T [T]", CstKind::Collection),
            ("<T, [T]", CstKind::Collection),
            ("<T<Bad [T]", CstKind::Collection),
            ("<T {x: T}", CstKind::Record),
            ("<T \"ok\"", CstKind::StringLiteralType),
            ("<T -1/2", CstKind::NumericLiteralType),
        ] {
            let cst = checked(source);
            let ty = child(&cst, annotation(&cst), CstKind::Type).unwrap();
            child(&cst, ty, kind).unwrap();
        }
    }

    #[test]
    fn immutable_prefix_recognition_preserves_equals_and_type_definition_body_rules() {
        for (source, boundary, errors) in [
            ("<T> (T) -> T = remaining", Token::Equals, 0),
            ("<T> [type Alias = T, [T]] = remaining", Token::Equals, 0),
            ("<T> (type Alias) = remaining", Token::Equals, 0),
            ("<T> = remaining", Token::Equals, 1),
            ("<T>, A", Token::Comma, 1),
            ("<T>> A", Token::GreaterThan, 1),
        ] {
            let cst = group(lex(source));
            let before = cst.tree(cst.root()).unwrap().to_string();
            let spans = cst.source().span_count();
            let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
            let mut events = Vec::new();
            let mut recovery = Recovery::default();
            parse_annotation(&mut cursor, &mut events, &mut recovery).unwrap();
            assert!(cursor.at(&boundary), "{source:?}");
            assert_eq!(recovery.diagnostics.len(), errors);
            assert_eq!(recovery.depth, 0);
            assert_eq!(cst.source().span_count(), spans);
            assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);
        }
        let cst = checked("<T> type Alias = A");
        assert!(cst.diagnostics().is_empty());
        let ty = child(&cst, annotation(&cst), CstKind::Type).unwrap();
        let definition = child(&cst, ty, CstKind::TypeDefinition).unwrap();
        assert_eq!(
            cst.source()
                .slice(child(&cst, definition, CstKind::Type).unwrap()),
            Some(" A")
        );
        for source in ["", ": A", "def", "let", "->"] {
            let cst = group(lex(source));
            let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
            let error = cursor.error(Expected::Item("type annotation"));
            let mut events = Vec::new();
            let mut recovery = Recovery::default();
            assert_eq!(
                parse_annotation(&mut cursor, &mut events, &mut recovery),
                Err(error)
            );
            assert_eq!(cursor.position(), 0);
            assert!(events.is_empty());
        }
    }

    #[test]
    fn parameter_width_is_iterative_and_prefixes_add_no_type_nesting_cost() {
        let source = format!(
            "<{}> A",
            (0..4096)
                .map(|index| format!("T{index},"))
                .collect::<String>()
        );
        let cst = checked(&source);
        assert!(cst.diagnostics().is_empty());
        assert_eq!(
            names(
                &cst,
                child(&cst, annotation(&cst), CstKind::TypeParameters).unwrap()
            )
            .len(),
            4096
        );
        for (prefix, suffix) in [("Box<", ">"), ("(", ")"), ("[", "]"), ("(A) -> ", "")] {
            for depth in [MAX_TYPE_NESTING, MAX_TYPE_NESTING + 1] {
                let cst = checked(&format!(
                    "<T,> {}A{}",
                    prefix.repeat(depth),
                    suffix.repeat(depth)
                ));
                assert_eq!(
                    cst.diagnostics().len(),
                    usize::from(depth > MAX_TYPE_NESTING)
                );
            }
        }
        let cst = checked(&format!("<T{} (T) -> T", "<Bad".repeat(4096)));
        assert_eq!(cst.diagnostics().len(), 1);
        let ty = child(&cst, annotation(&cst), CstKind::Type).unwrap();
        child(&cst, ty, CstKind::FunctionType).unwrap();
    }

    #[test]
    fn all_utf8_annotation_truncations_preserve_the_source() {
        for source in [
            " /*é🦀*/ <T, U,> (Box<T>, (T) -> U) -> {value: U, ..} //tail",
            "<T> type Alias<U> = (T, U) -> \"ok\" | -1/0",
            "<T> [type Alias = T | [T], \"é\\q\", (T) -> [T],] //tail",
            "<T: Box<A>> [Bad] (T) -> U",
        ] {
            for end in 0..=source.len() {
                if source.is_char_boundary(end) {
                    checked(&source[..end]);
                }
            }
        }
    }

    proptest! {
        #[test]
        fn generated_annotation_prefixes_preserve_names_and_full_types(
            parameters in prop::option::of(prop::collection::vec(prop::sample::select(vec!["T", "U", "_X", "forall"]), 0..8)),
            trailing in any::<bool>(),
            body in prop::sample::select(vec!["A", "module::Box<T>", "A | B & C", "()", "(A, B,)", "[]", "[T]", "[T, (T) -> [U], type Alias = [T, U],]", "{value: T, ..}", "\"ok\"", "-1/0", "(T) -> T | U", "type Alias<U> = Box<T, U>"]),
        ) {
            let prefix = parameters.as_ref().map(|names|
                format!("< /*params*/ {}{} > ", names.join(" /*sep*/ , "), if trailing && !names.is_empty() { "," } else { "" })
            ).unwrap_or_default();
            let source = format!(" /*lead*/ {prefix}{body} /*tail*/");
            let cst = checked(&source);
            prop_assert!(cst.diagnostics().is_empty());
            let wrapper = annotation(&cst);
            let actual = child(&cst, wrapper, CstKind::TypeParameters);
            prop_assert_eq!(actual.is_some(), parameters.is_some());
            if let (Some(actual), Some(expected)) = (actual, parameters) {
                prop_assert_eq!(names(&cst, actual), expected);
            }
            let ty = child(&cst, wrapper, CstKind::Type).unwrap();
            prop_assert!(cst.source().slice(ty).unwrap().ends_with(body));
        }

        #[test]
        fn malformed_annotation_streams_are_lossless(
            parts in prop::collection::vec(prop::sample::select(vec!["A", "T", "<", ">", ",", "type", "def", "let", "=", "->", "|", "&", "::", ":", "..", "(", ")", "[", "]", "{", "}", "/*é*/", "@", "\"ok\"", "-1/0"]), 0..100),
        ) {
            checked(&parts.join(" "));
        }
    }
}
