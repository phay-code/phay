//! Optional-body type definitions and identifier-only parameter declarations.
//!
//! Header tuples and the body delegate to the type parser. Header recovery
//! preserves a following tuple, visible `=` and `type` tokens, as well as `|` and
//! `&`, even inside unbalanced angle text;
//! fixed groups remain atomic. No binding or name checks occur.

use super::grammar::{
    Event, GrammarKind, Recovery, at_parentheses, can_descend, parse_group, parse_node,
    record_error, skip_to,
};
use super::{Cursor, Expected, ParseError, types};
use crate::token::Token;

/// Recognizes one definition, including singleton tuple wrappers. Initial failure is
/// non-consuming; once committed, all emitted events finish even with missing
/// header fields, tuple elements, or explicit body syntax. The optional tuple
/// follows parameter declarations and precedes `=`. Without `=`, the declaration is
/// bodyless and leaves following infix/list punctuation to its owner. With `=`,
/// its body consumes a complete type under the shared recursion budget.
pub(super) fn parse_definition(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if at_parentheses(cursor) {
        return parse_group(
            GrammarKind::Tuple,
            cursor,
            events,
            recovery,
            parse_definition_element,
            starts_definition,
        );
    }
    if !cursor.at(&Token::Type) {
        return Err(cursor.error(Expected::Token(&Token::Type)));
    }
    parse_node(
        GrammarKind::TypeDefinition,
        cursor,
        events,
        |cursor, events| {
            cursor.bump();
            if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
                cursor.bump();
            } else {
                recovery.report(cursor.error(Expected::Item("identifier")));
                skip_to(
                    cursor,
                    events,
                    |cursor| {
                        at_parentheses(cursor)
                            || matches!(
                                cursor.peek_token(),
                                Some(
                                    Token::Identifier(_)
                                        | Token::LessThan
                                        | Token::Equals
                                        | Token::Type
                                        | Token::Pipe
                                        | Token::Ampersand
                                        | Token::Comma
                                        | Token::GreaterThan
                                )
                            )
                    },
                    header_boundary,
                );
                if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
                    cursor.bump();
                }
            }
            if cursor.at(&Token::LessThan) {
                parse_parameters(cursor, events, recovery)?;
            }
            if at_parentheses(cursor) {
                types::parse_tuple(cursor, events, recovery)?;
            }
            if cursor.eat(&Token::Equals).is_none() {
                return Ok(());
            }
            if !types::starts_type(cursor) {
                recovery.report_once(cursor.error(Expected::Item("type")));
                skip_to(
                    cursor,
                    events,
                    |cursor| {
                        types::starts_type(cursor)
                            || matches!(
                                cursor.peek_token(),
                                Some(Token::Comma | Token::GreaterThan)
                            )
                    },
                    |_| false,
                );
            }
            if !types::starts_type(cursor) {
                return Ok(());
            }
            if !can_descend(cursor, recovery) {
                skip_to(
                    cursor,
                    events,
                    |cursor| matches!(cursor.peek_token(), Some(Token::Comma | Token::GreaterThan)),
                    |_| false,
                );
                return Ok(());
            }
            recovery.depth += 1;
            types::parse_type(cursor, events, recovery)?;
            recovery.depth -= 1;
            Ok(())
        },
    )
}

/// Parses the sole element of a standalone definition's tuple wrapper, including
/// its optional trailing comma. The enclosing scope rejects further input, so
/// this does not accept multi-element tuples or consume a root-level comma.
fn parse_definition_element(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_definition(cursor, events, recovery)?;
    cursor.eat(&Token::Comma);
    Ok(())
}

/// Singleton tuples may wrap a standalone definition as well as a definition operand.
pub(super) fn starts_definition(cursor: &Cursor<'_>) -> bool {
    cursor.at(&Token::Type) || at_parentheses(cursor)
}

/// Parses a possibly empty list of single identifier declarations, not types.
/// `need_name` distinguishes an item slot from a separator slot. A real `>` may
/// close an empty list or follow one comma after a name; a missing closer is
/// diagnosed even when a trailing comma could have preceded it.
/// Recovery skips nested angle text iteratively and leaves `=` or a following
/// `type`, `|`, `&`, or tuple suffix unconsumed when a closer is missing.
/// No parameter nesting is legal.
fn parse_parameters(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_node(
        GrammarKind::TypeParameters,
        cursor,
        events,
        |cursor, events| {
            cursor.expect(&Token::LessThan)?;
            let mut need_name = true;
            let mut reported = false;
            loop {
                if cursor.at(&Token::GreaterThan) {
                    cursor.bump();
                    return Ok(());
                }
                if cursor.peek().is_none() || header_boundary(cursor) {
                    if !reported {
                        recovery.report(cursor.error(Expected::Token(&Token::GreaterThan)));
                    }
                    if cursor.peek().is_none() {
                        cursor.position += cursor.remaining().len();
                    }
                    return Ok(());
                }
                if need_name {
                    if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
                        cursor.bump();
                        need_name = false;
                        reported = false;
                    } else {
                        if !reported {
                            recovery.report(cursor.error(Expected::Item("identifier")));
                        }
                        if cursor.at(&Token::Comma) {
                            let start = cursor.position();
                            cursor.bump();
                            record_error(cursor, events, start);
                        } else {
                            skip_to(cursor, events, parameter_boundary, header_boundary);
                        }
                        reported = true;
                    }
                } else if cursor.eat(&Token::Comma).is_some() {
                    need_name = true;
                    reported = false;
                } else {
                    if !reported {
                        recovery.report(cursor.error(Expected::Token(&Token::Comma)));
                    }
                    skip_to(cursor, events, parameter_boundary, header_boundary);
                    need_name = matches!(cursor.peek_token(), Some(Token::Identifier(_)));
                    reported = true;
                }
            }
        },
    )
}

/// Synchronizes parameter errors without entering nested lists or fixed groups.
fn parameter_boundary(cursor: &Cursor<'_>) -> bool {
    at_parentheses(cursor)
        || matches!(
            cursor.peek_token(),
            Some(
                Token::Identifier(_)
                    | Token::Comma
                    | Token::GreaterThan
                    | Token::Equals
                    | Token::Type
                    | Token::Pipe
                    | Token::Ampersand
            )
        )
}

/// Header markers and tuple groups cannot occur in parameter declarations.
/// Preserve them even when skipped angle brackets are unbalanced, so tuple
/// elements and the body can still be recognized after a missing `>`.
fn header_boundary(cursor: &Cursor<'_>) -> bool {
    at_parentheses(cursor)
        || matches!(
            cursor.peek_token(),
            Some(Token::Equals | Token::Type | Token::Pipe | Token::Ampersand)
        )
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use crate::cst::CstKind;
    use crate::diagnostic::{DiagnosticKind, ExpectedSyntax};
    use crate::parser::tests::assert_parse_with;
    use crate::source::CstId;
    use crate::token::Token;
    use crate::{Cst, MAX_TYPE_NESTING, parse_type_definition};

    /// Checks full-pipeline losslessness, arena ownership, spans, and stage order.
    fn parse(source: &str) -> Cst {
        assert_parse_with(source, parse_type_definition)
    }

    /// Finds a declaration's direct grammar child without inferring arena order.
    fn child(cst: &Cst, parent: CstId, kind: CstKind) -> Option<CstId> {
        cst.node(parent)?
            .children()
            .iter()
            .copied()
            .find(|id| cst.node(*id).is_some_and(|node| node.kind() == kind))
    }

    /// A header's direct identifier children are names, not nested type nodes.
    fn parameter_names(cst: &Cst, parameters: CstId) -> Vec<&str> {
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
    fn declarations_distinguish_absent_empty_and_nonempty_parameters() {
        for (source, parameters) in [
            ("type Count = Int", None),
            ("type Unit<> = Core::Unit", Some(vec![])),
            ("type Box<T> = Container<T>", Some(vec!["T"])),
            (
                "type Pair<A, B> = module::Tuple<A, B>::Inner<C>",
                Some(vec!["A", "B"]),
            ),
        ] {
            let cst = parse(source);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            let definition = child(&cst, cst.root(), CstKind::TypeDefinition).unwrap();
            assert_eq!(cst.source().slice(definition), Some(source));
            assert!(child(&cst, definition, CstKind::Type).is_some());
            let actual = child(&cst, definition, CstKind::TypeParameters);
            assert_eq!(actual.is_some(), parameters.is_some());
            if let (Some(id), Some(names)) = (actual, parameters) {
                assert_eq!(parameter_names(&cst, id), names);
                let node = cst.node(id).unwrap();
                assert_eq!(
                    cst.token(node.opening_delimiter().unwrap()),
                    Some(&Token::LessThan)
                );
                assert_eq!(
                    cst.token(node.closing_delimiter().unwrap()),
                    Some(&Token::GreaterThan)
                );
                assert!(node.children().iter().all(|id| cst.node(*id).is_none()));
            }
        }
    }

    #[test]
    fn optional_header_tuples_are_distinct_from_parameters_and_bodies() {
        for (source, parameters, tuple, body) in [
            ("type Foo", false, None, None),
            ("type Foo()", false, Some("()"), None),
            ("type Foo<>()", true, Some("()"), None),
            (
                "type Foo<A, B>(Bar, type Baz)",
                true,
                Some("(Bar, type Baz)"),
                None,
            ),
            (
                "type Baz(Qux) = Corge",
                false,
                Some("(Qux)"),
                Some(" Corge"),
            ),
            (
                "type Foo<A>(type Bar(B), ()) = Corge(A)",
                true,
                Some("(type Bar(B), ())"),
                Some(" Corge(A)"),
            ),
            ("type Foo = ()", false, None, Some(" ()")),
        ] {
            let cst = parse(source);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            let definition = child(&cst, cst.root(), CstKind::TypeDefinition).unwrap();
            assert_eq!(
                child(&cst, definition, CstKind::TypeParameters).is_some(),
                parameters
            );
            assert_eq!(
                child(&cst, definition, CstKind::Tuple).map(|id| cst.source().slice(id).unwrap()),
                tuple
            );
            assert_eq!(
                child(&cst, definition, CstKind::Type).map(|id| cst.source().slice(id).unwrap()),
                body
            );
        }
        for source in ["type Foo()(A)", "type Foo(A)<B>", "type Foo<A>(B,,)", "()"] {
            assert!(!parse(source).diagnostics().is_empty(), "{source:?}");
        }
    }

    #[test]
    fn header_recovery_preserves_tuple_suffixes_before_explicit_bodies() {
        for (source, expected) in [
            ("type (A) = B", ExpectedSyntax::Item("identifier")),
            (
                "type Foo<T(A) = B",
                ExpectedSyntax::Token(&Token::GreaterThan),
            ),
            ("type Foo<T<(A) = B", ExpectedSyntax::Token(&Token::Comma)),
            (
                "type Foo<T,(A) = B",
                ExpectedSyntax::Token(&Token::GreaterThan),
            ),
            ("type Foo(A,,) = B", ExpectedSyntax::Item("type")),
        ] {
            let cst = parse(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert_eq!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::ExpectedSyntax { expected }
            );
            let definition = child(&cst, cst.root(), CstKind::TypeDefinition).unwrap();
            assert!(child(&cst, definition, CstKind::Tuple).is_some());
            let body = child(&cst, definition, CstKind::Type).unwrap();
            assert_eq!(cst.source().slice(body), Some(" B"));
        }
        let source = " /*é*/ type Foo /*params*/ <T> /*tuple*/ ( /*empty*/ ) /*eq*/ = Bar()";
        let cst = parse(source);
        assert!(cst.diagnostics().is_empty());
        let definition = child(&cst, cst.root(), CstKind::TypeDefinition).unwrap();
        let tuple = child(&cst, definition, CstKind::Tuple).unwrap();
        assert_eq!(cst.source().slice(tuple), Some("( /*empty*/ )"));
    }

    #[test]
    fn parameter_declarations_are_names_and_not_type_arguments() {
        for source in [
            "type F<T::U> = T",
            "type F<T<U>> = T",
            "type F<(T)> = T",
            "type F<12> = T",
            "type F<\"T\"> = T",
            "type F<type> = T",
        ] {
            assert!(!parse(source).diagnostics().is_empty(), "{source:?}");
        }
        assert!(parse("type F<> = X").diagnostics().is_empty());
        assert!(!parse("type F = X<>").diagnostics().is_empty());
        let cst = parse("type F<T, T, forall> = Unknown<Free>");
        assert!(cst.diagnostics().is_empty()); // Binding and duplicate checks are semantic.
        let definition = child(&cst, cst.root(), CstKind::TypeDefinition).unwrap();
        let parameters = child(&cst, definition, CstKind::TypeParameters).unwrap();
        assert_eq!(parameter_names(&cst, parameters), ["T", "T", "forall"]);
    }

    #[test]
    fn list_recovery_retains_later_names_and_the_body() {
        for (source, expected, names) in [
            (
                "type F<T,,> = T",
                ExpectedSyntax::Item("identifier"),
                vec!["T"],
            ),
            (
                "type F<,T> = T",
                ExpectedSyntax::Item("identifier"),
                vec!["T"],
            ),
            (
                "type F<T,,U> = T",
                ExpectedSyntax::Item("identifier"),
                vec!["T", "U"],
            ),
            (
                "type F<T U> = T",
                ExpectedSyntax::Token(&Token::Comma),
                vec!["T", "U"],
            ),
            (
                "type F<T<X,Y>,U> = T",
                ExpectedSyntax::Token(&Token::Comma),
                vec!["T", "U"],
            ),
            (
                "type F<T = T",
                ExpectedSyntax::Token(&Token::GreaterThan),
                vec!["T"],
            ),
            (
                "type F<T<X = T",
                ExpectedSyntax::Token(&Token::Comma),
                vec!["T"],
            ),
            (
                "type F< = T",
                ExpectedSyntax::Token(&Token::GreaterThan),
                vec![],
            ),
        ] {
            let cst = parse(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert_eq!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::ExpectedSyntax { expected },
                "{source:?}"
            );
            let definition = child(&cst, cst.root(), CstKind::TypeDefinition).unwrap();
            let parameters = child(&cst, definition, CstKind::TypeParameters).unwrap();
            assert_eq!(parameter_names(&cst, parameters), names, "{source:?}");
            let body = child(&cst, definition, CstKind::Type).unwrap();
            assert_eq!(cst.source().slice(body), Some(" T"));
        }
    }

    #[test]
    fn missing_header_fields_and_body_report_one_focused_boundary_error() {
        for (source, expected, focus) in [
            ("", ExpectedSyntax::Token(&Token::Type), ""),
            ("Name = T", ExpectedSyntax::Token(&Token::Type), "Name"),
            ("type", ExpectedSyntax::Item("identifier"), ""),
            ("type = T", ExpectedSyntax::Item("identifier"), "="),
            ("type <> = T", ExpectedSyntax::Item("identifier"), "<"),
            ("type Name<", ExpectedSyntax::Token(&Token::GreaterThan), ""),
            ("type Name T", ExpectedSyntax::EndOfInput, "T"),
            ("type Name =", ExpectedSyntax::Item("type"), ""),
        ] {
            let cst = parse(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            let diagnostic = cst.diagnostics()[0];
            assert_eq!(
                diagnostic.kind,
                DiagnosticKind::ExpectedSyntax { expected },
                "{source:?}"
            );
            assert_eq!(&source[diagnostic.span.range()], focus, "{source:?}");
            if focus.is_empty() {
                assert_eq!(diagnostic.span.start, source.len());
            }
        }
    }

    #[test]
    fn a_standalone_entry_point_does_not_consume_a_second_definition_as_a_header() {
        for (source, errors) in [
            ("type A = T type B = U", 1),
            ("type A<T type B = U", 1),
            ("type A<T<X type B = U", 2),
            ("type A type B = U", 1),
        ] {
            let cst = parse(source);
            let root = cst.node(cst.root()).unwrap();
            let definitions = root
                .children()
                .iter()
                .filter(|id| {
                    cst.node(**id)
                        .is_some_and(|node| node.kind() == CstKind::TypeDefinition)
                })
                .count();
            assert_eq!(definitions, 1);
            let error = child(&cst, cst.root(), CstKind::Error).unwrap();
            assert_eq!(
                cst.source().slice(error).unwrap().trim_start(),
                "type B = U"
            );
            assert_eq!(cst.diagnostics().len(), errors, "{source:?}");
        }
        let recovered = parse("@ type A = T");
        assert!(child(&recovered, recovered.root(), CstKind::Error).is_some());
        assert!(child(&recovered, recovered.root(), CstKind::TypeDefinition).is_some());
    }

    #[test]
    fn trivia_spans_and_tree_output_keep_declarations_distinct_from_body_arguments() {
        let source =
            " /*é*/ type /*name*/ F /*params*/ < /*empty*/ > /*eq*/ = /*body*/ Box<T> //end";
        let cst = parse(source);
        assert!(cst.diagnostics().is_empty());
        let definition = child(&cst, cst.root(), CstKind::TypeDefinition).unwrap();
        let parameters = child(&cst, definition, CstKind::TypeParameters).unwrap();
        assert_eq!(cst.source().slice(parameters), Some("< /*empty*/ >"));
        assert!(parameter_names(&cst, parameters).is_empty());
        let body = child(&cst, definition, CstKind::Type).unwrap();
        assert_eq!(cst.source().slice(body), Some(" /*body*/ Box<T>"));
        let dump = cst.tree(cst.root()).unwrap().to_string();
        assert!(dump.contains("TypeDefinition"));
        assert!(dump.contains("TypeParameters"));
        assert!(dump.contains("GenericArguments"));
        assert!(!dump.contains("missing closer"));
        let incomplete = parse("type F<T = T");
        assert!(
            incomplete
                .tree(incomplete.root())
                .unwrap()
                .to_string()
                .contains("TypeParameters (missing closer)")
        );
    }

    #[test]
    fn body_nesting_limits_do_not_count_parameter_declarations() {
        for depth in [MAX_TYPE_NESTING - 1, MAX_TYPE_NESTING] {
            let cst = parse(&format!(
                "type F<T> = {}T{}",
                "A<".repeat(depth),
                ">".repeat(depth)
            ));
            if depth == MAX_TYPE_NESTING - 1 {
                assert!(cst.diagnostics().is_empty());
            } else {
                assert_eq!(cst.diagnostics().len(), 1);
                assert!(matches!(
                    cst.diagnostics()[0].kind,
                    DiagnosticKind::TypeNestingLimitExceeded { .. }
                ));
            }
        }
        let names = std::iter::repeat_n("T", 4096).collect::<Vec<_>>().join(",");
        assert!(
            parse(&format!("type F<{names}> = T"))
                .diagnostics()
                .is_empty()
        );
        let nested = parse(&format!(
            "type F<T{}U{}> = T",
            "<T".repeat(4096),
            ">".repeat(4096)
        ));
        assert_eq!(nested.diagnostics().len(), 1);
    }

    #[test]
    fn every_utf8_truncation_and_stage_diagnostic_survives_definition_parsing() {
        for source in [
            " /*é🦀*/ type F<T,U> = Outer<T>::Inner<U> //end\r\n",
            "type F<T<X = Body<@> /*unterminated",
            "type F<[T)> = Body type Next<> = Other",
            " /*é🦀*/ type Foo<A, B>(Bar, type Baz) = Corge(Quxx, Foo)",
            "type Foo<T<(A,, B) = Corge() /*unterminated",
        ] {
            for end in 0..=source.len() {
                if source.is_char_boundary(end) {
                    parse(&source[..end]);
                }
            }
        }
        let cst = parse("type F<@> = T");
        assert_eq!(cst.diagnostics().len(), 2);
        assert_eq!(cst.diagnostics()[0].span, cst.diagnostics()[1].span);
        assert!(matches!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::UnrecognizedCharacter { .. }
        ));
    }

    /// Independent complete-input recognizer for short, bounded token recipes.
    fn reference(tokens: &[&str]) -> bool {
        fn eat(tokens: &[&str], position: &mut usize, token: &str) -> bool {
            if tokens.get(*position) == Some(&token) {
                *position += 1;
                true
            } else {
                false
            }
        }
        fn ty(tokens: &[&str], position: &mut usize) -> bool {
            if tokens.get(*position) == Some(&"type") {
                return definition(tokens, position);
            }
            if tokens.get(*position) == Some(&"(") {
                return tuple(tokens, position);
            }
            if !eat(tokens, position, "N") {
                return false;
            }
            if eat(tokens, position, "<") {
                if !ty(tokens, position) {
                    return false;
                }
                while eat(tokens, position, ",") {
                    if tokens.get(*position) == Some(&">") {
                        break;
                    }
                    if !ty(tokens, position) {
                        return false;
                    }
                }
                if !eat(tokens, position, ">") {
                    return false;
                }
            }
            tokens.get(*position) != Some(&"(") || tuple(tokens, position)
        }
        fn tuple(tokens: &[&str], position: &mut usize) -> bool {
            if !eat(tokens, position, "(") {
                return false;
            }
            if eat(tokens, position, ")") {
                return true;
            }
            if !ty(tokens, position) {
                return false;
            }
            while eat(tokens, position, ",") {
                if tokens.get(*position) == Some(&")") {
                    break;
                }
                if !ty(tokens, position) {
                    return false;
                }
            }
            eat(tokens, position, ")")
        }
        fn definition(tokens: &[&str], position: &mut usize) -> bool {
            if eat(tokens, position, "(") {
                if !definition(tokens, position) {
                    return false;
                }
                eat(tokens, position, ",");
                return eat(tokens, position, ")");
            }
            if !eat(tokens, position, "type") || !eat(tokens, position, "N") {
                return false;
            }
            if eat(tokens, position, "<") && !eat(tokens, position, ">") {
                if !eat(tokens, position, "N") {
                    return false;
                }
                while eat(tokens, position, ",") {
                    if tokens.get(*position) == Some(&">") {
                        break;
                    }
                    if !eat(tokens, position, "N") {
                        return false;
                    }
                }
                if !eat(tokens, position, ">") {
                    return false;
                }
            }
            (tokens.get(*position) != Some(&"(") || tuple(tokens, position))
                && (!eat(tokens, position, "=") || ty(tokens, position))
        }
        let mut position = 0;
        definition(tokens, &mut position) && position == tokens.len()
    }

    #[test]
    fn all_short_header_sequences_agree_with_an_independent_recognizer() {
        let alphabet = ["type", "N", "<", ">", ",", "=", "(", ")"];
        for length in 0..=6 {
            for mut code in 0..alphabet.len().pow(length) {
                let tokens: Vec<_> = (0..length)
                    .map(|_| {
                        let token = alphabet[code % alphabet.len()];
                        code /= alphabet.len();
                        token
                    })
                    .collect();
                let valid = reference(&tokens);
                let source = tokens.join(" ");
                assert_eq!(parse(&source).diagnostics().is_empty(), valid, "{source:?}");
            }
        }
    }

    proptest! {
        #[test]
        fn generated_parameter_declarations_preserve_names_and_body(
            parameters in prop::option::of(prop::collection::vec(prop::sample::select(vec!["T", "U", "_X", "forall"]), 0..8)),
            parameter_comma in any::<bool>(),
            tuple in prop::option::of(prop::collection::vec(prop::sample::select(vec!["A", "()", "type B", "C(D)", "E & F | G"]), 0..5)),
            tuple_comma in any::<bool>(),
            body in prop::sample::select(vec!["T", "module::Box<T,>", "Outer<Inner<T,>,U,>::Tail<A,>", "()", "Qux()", "Box<T,>(A, type B,)"]),
        ) {
            let header = parameters.as_ref().map(|names| format!(" /*params*/ < /*inside*/ {}{} >", names.join(" /*,*/ , "), if parameter_comma && !names.is_empty() { "," } else { "" })).unwrap_or_default();
            let suffix = tuple.as_ref().map(|elements| format!(" /*tuple*/ ( /*inside*/ {}{} )", elements.join(", "), if tuple_comma && !elements.is_empty() { "," } else { "" })).unwrap_or_default();
            let cst = parse(&format!(" /*é*/ type Name{header}{suffix} = {body} //tail"));
            prop_assert!(cst.diagnostics().is_empty());
            let definition = child(&cst, cst.root(), CstKind::TypeDefinition).unwrap();
            let actual = child(&cst, definition, CstKind::TypeParameters);
            prop_assert_eq!(actual.is_some(), parameters.is_some());
            if let (Some(id), Some(names)) = (actual, parameters) { prop_assert_eq!(parameter_names(&cst, id), names); }
            let actual = child(&cst, definition, CstKind::Tuple);
            prop_assert_eq!(actual.is_some(), tuple.is_some());
            if let (Some(id), Some(elements)) = (actual, tuple) {
                let group = cst.node(id).unwrap().children()[0];
                let count = cst.node(group).unwrap().children().iter().filter(|id| cst.node(**id).is_some_and(|node| node.kind() == CstKind::Type)).count();
                prop_assert_eq!(count, elements.len());
            }
            let body_id = child(&cst, definition, CstKind::Type).unwrap();
            let expected_body = format!(" {body}");
            prop_assert_eq!(cst.source().slice(body_id), Some(expected_body.as_str()));
        }

        #[test]
        fn arbitrary_utf8_definitions_are_lossless(chars in prop::collection::vec(any::<char>(), 0..128)) {
            parse(&chars.into_iter().collect::<String>());
        }

        #[test]
        fn malformed_header_fragments_recover_without_losing_text(parts in prop::collection::vec(
            prop::sample::select(vec!["type", "N", "<", ">", ",", "=", "::", "(", ")", "[", "]", "{", "}", "/*é*/", "\n", "@", "\"T,>\""]), 0..80)) {
            parse(&format!("type Name< {} = Body<T>", parts.join(" ")));
        }
    }
}
