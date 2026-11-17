//! Tuple-prefixed function types and their complete return types.
//!
//! A provisional event wraps a parsed tuple only when a following arrow commits
//! to a function. Tuple scopes and IDs stay unchanged. Return types recurse into
//! the full type grammar under the same depth budget as lists and other bodies.

use super::grammar::{Event, GrammarKind, Recovery, at_parentheses, can_descend, skip_to};
use super::{Cursor, Expected, MAX_TYPE_NESTING, ParseError, types};
use crate::token::Token;

/// Parses a recognized parenthesis group as a tuple, optionally followed by
/// `-> Type`. Only type atoms use this rule; header and reference suffixes call
/// the tuple rule directly. Leading trivia belongs to a committed function,
/// otherwise to the tuple's parent. Recognition allocates no syntax identities.
pub(super) fn parse_tuple_or_function(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    debug_assert!(at_parentheses(cursor));
    let marker = events.len();
    let position = cursor.position();
    events.push(Event::Placeholder);
    let parameters_rejected = recovery.depth >= MAX_TYPE_NESTING;
    types::parse_tuple(cursor, events, recovery)?;
    if cursor.eat(&Token::Arrow).is_none() {
        return Ok(());
    }
    events[marker] = Event::Start {
        kind: GrammarKind::FunctionType,
        position,
    };
    // A rejected parameter group already explains this over-depth function.
    // Skip its return as well instead of issuing another limit/missing-type error.
    let result = if parameters_rejected {
        skip_return(cursor, events);
        Ok(())
    } else {
        parse_return(cursor, events, recovery)
    };
    events.push(Event::Finish {
        position: cursor.position(),
    });
    result
}

/// Recognizes a complete return type, making arrow chains right-associative.
/// Missing types recover at a type start or enclosing list punctuation. A
/// rejected return stays opaque, and its budget is restored before siblings.
fn parse_return(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !types::starts_type(cursor) {
        recovery.report_once(cursor.error(Expected::Item("type")));
        skip_to(
            cursor,
            events,
            |cursor| types::starts_type(cursor) || at_return_boundary(cursor),
            |_| false,
        );
    }
    if !types::starts_type(cursor) {
        return Ok(());
    }
    if !can_descend(cursor, recovery) {
        skip_return(cursor, events);
        return Ok(());
    }
    recovery.depth += 1;
    let result = types::parse_type(cursor, events, recovery);
    recovery.depth -= 1;
    result
}

/// Commas and angle closers belong to enclosing lists, not the return type.
/// Fixed-group closers are outside the cursor; infix operators belong to a full
/// return type and must not become boundaries when skipping a rejected return.
fn at_return_boundary(cursor: &Cursor<'_>) -> bool {
    matches!(cursor.peek_token(), Some(Token::Comma | Token::GreaterThan))
}

/// Retains an over-depth return without descending through groups or arrows.
fn skip_return(cursor: &mut Cursor<'_>, events: &mut Vec<Event>) {
    skip_to(cursor, events, at_return_boundary, |_| false);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cst::{Cst, CstKind};
    use crate::diagnostic::DiagnosticKind;
    use crate::parser::tests::assert_parse_with;
    use crate::source::CstId;
    use crate::token::Delimiter;
    use crate::{group, lex, parse_type, parse_type_definition};
    use proptest::prelude::*;

    /// Checks tokens, groups, all source identities/spans, and diagnostic order.
    fn checked(source: &str) -> Cst {
        assert_parse_with(source, parse_type)
    }

    fn child(cst: &Cst, parent: CstId, kind: CstKind) -> CstId {
        *cst.node(parent)
            .unwrap()
            .children()
            .iter()
            .find(|id| cst.node(**id).is_some_and(|node| node.kind() == kind))
            .unwrap()
    }

    fn root_type(cst: &Cst) -> CstId {
        child(cst, cst.root(), CstKind::Type)
    }

    fn function(cst: &Cst) -> CstId {
        child(cst, root_type(cst), CstKind::FunctionType)
    }

    #[test]
    fn parenthesized_function_parameters_and_full_returns_work_in_every_type_position() {
        for source in [
            "() -> R",
            "(A) -> B",
            "(A,) -> B",
            "(A, B,) -> C",
            "((A, B)) -> C",
            "(A) -> (B) -> C",
            "((A) -> B) -> C",
            "(A) -> B | C & D",
            "Box<(A) -> B, () -> C>",
            "{ f: (A) -> B, .. }",
            "((A) -> B, () -> C)",
            "Foo<() -> A>((B) -> C,)",
            "type F<T>(() -> T) = (T) -> { value: T }",
            "() -> type Result = A | B",
            "(type Local = A | B) -> C",
            r#"() -> "ok" | -1/2"#,
        ] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
        assert!(
            assert_parse_with("type F<T> = (T) -> T", parse_type_definition)
                .diagnostics()
                .is_empty()
        );
        for source in [
            "A -> B",
            "Foo(A) -> B",
            "type Foo(A) -> B",
            "{x: A} -> B",
            "-1 -> B",
            r#""s" -> B"#,
            "(name: A) -> B",
            "<T>(T) -> T",
        ] {
            assert!(!checked(source).diagnostics().is_empty(), "{source:?}");
        }
        assert!(
            !assert_parse_with("(type T) -> R", parse_type_definition)
                .diagnostics()
                .is_empty()
        );
        for source in ["()", "(A)", "(A,)", "Foo(A)", "type Foo(A)"] {
            let cst = checked(source);
            assert!(cst.diagnostics().is_empty());
            assert!(
                !cst.tree(cst.root())
                    .unwrap()
                    .to_string()
                    .contains("FunctionType")
            );
        }
    }

    #[test]
    fn returns_are_right_associative_and_consume_complete_unions_and_intersections() {
        let cst = checked("(A) -> (B) -> C");
        let outer = function(&cst);
        let returned = child(&cst, outer, CstKind::Type);
        let inner = child(&cst, returned, CstKind::FunctionType);
        assert_eq!(
            cst.source().slice(child(&cst, outer, CstKind::Tuple)),
            Some("(A)")
        );
        assert_eq!(
            cst.source().slice(child(&cst, inner, CstKind::Tuple)),
            Some("(B)")
        );
        assert_eq!(
            cst.source()
                .slice(child(&cst, inner, CstKind::Type))
                .unwrap()
                .trim(),
            "C"
        );

        for (source, outer_kind) in [
            ("A | (B) -> C | D & E", CstKind::Union),
            ("A & (B) -> C | D & E", CstKind::Intersection),
        ] {
            let cst = checked(source);
            assert!(cst.diagnostics().is_empty());
            let outer = child(&cst, root_type(&cst), outer_kind);
            let func = child(&cst, outer, CstKind::FunctionType);
            let returned = child(&cst, func, CstKind::Type);
            assert_eq!(cst.source().slice(returned).unwrap().trim(), "C | D & E");
            let union = child(&cst, returned, CstKind::Union);
            child(&cst, union, CstKind::Intersection);
        }
        let cst = checked("((A) -> B) | C");
        let union = child(&cst, root_type(&cst), CstKind::Union);
        let tuple = child(&cst, union, CstKind::Tuple);
        let group = child(&cst, tuple, CstKind::Group(Delimiter::Parenthesis));
        child(
            &cst,
            child(&cst, group, CstKind::Type),
            CstKind::FunctionType,
        );
        let cst = checked("(A) -> type Result = B | C");
        let returned = child(&cst, function(&cst), CstKind::Type);
        let declaration = child(&cst, returned, CstKind::TypeDefinition);
        child(
            &cst,
            child(&cst, declaration, CstKind::Type),
            CstKind::Union,
        );
    }

    #[test]
    fn functions_keep_the_parameter_tuple_group_identity_delimiters_and_trivia() {
        let source = " /*é*/ (A /*p*/,) /*arrow*/ -> /*ret*/ B //tail";
        let original = group(lex(source));
        let cst = checked(source);
        assert!(cst.diagnostics().is_empty());
        let func = function(&cst);
        let tuple = child(&cst, func, CstKind::Tuple);
        let group = child(&cst, tuple, CstKind::Group(Delimiter::Parenthesis));
        assert_eq!(
            cst.node(group).unwrap().opening_delimiter(),
            original.node(group).unwrap().opening_delimiter()
        );
        assert_eq!(
            cst.node(group).unwrap().closing_delimiter(),
            original.node(group).unwrap().closing_delimiter()
        );
        assert_eq!(cst.source().slice(tuple), Some("(A /*p*/,)"));
        assert_eq!(
            cst.source().slice(func),
            Some(" /*é*/ (A /*p*/,) /*arrow*/ -> /*ret*/ B")
        );
        assert_eq!(
            cst.source().slice(child(&cst, func, CstKind::Type)),
            Some(" /*ret*/ B")
        );
        assert!(
            cst.tree(cst.root())
                .unwrap()
                .to_string()
                .contains("Arrow \"->\"")
        );
    }

    #[test]
    fn incomplete_functions_recover_locally_without_losing_later_items() {
        for (source, expected) in [
            ("() ->", Expected::Item("type")),
            ("Box<() ->, Next>", Expected::Item("type")),
            ("(() ->, Next)", Expected::Item("type")),
            ("{ f: () ->, next: B }", Expected::Item("type")),
            ("() -> -> B", Expected::Item("type")),
            ("(A,,B) -> C", Expected::Item("type")),
            ("(A B) -> C", Expected::Token(&Token::Comma)),
            ("Box<(A) -> [X,,Y], Next>", Expected::Item("type")),
            ("Box<(A) -> =<X,Y>, Next>", Expected::Item("type")),
            ("(A) -> A |", Expected::Item("type")),
        ] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert_eq!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::ExpectedSyntax { expected },
                "{source:?}"
            );
            assert!(
                cst.tree(cst.root())
                    .unwrap()
                    .to_string()
                    .contains("FunctionType")
            );
            if source.contains("Next") {
                assert!(
                    cst.tree(cst.root())
                        .unwrap()
                        .to_string()
                        .contains("Identifier \"Next\"")
                );
            }
        }
        let cst = checked("Box<() ->, Next>");
        let reference = child(&cst, root_type(&cst), CstKind::TypeRef);
        let segment = child(&cst, reference, CstKind::TypeSegment);
        let arguments = child(&cst, segment, CstKind::GenericArguments);
        let values: Vec<_> = cst
            .node(arguments)
            .unwrap()
            .children()
            .iter()
            .copied()
            .filter(|id| {
                cst.node(*id)
                    .is_some_and(|node| node.kind() == CstKind::Type)
            })
            .collect();
        assert_eq!(values.len(), 2);
        assert_eq!(cst.source().slice(values[1]).unwrap().trim(), "Next");
        for source in ["(", "(A -> B", "((A) ->", "Box<(A) -> (B)>"] {
            checked(source);
        }
    }

    #[test]
    fn function_width_is_iterative_and_returns_share_and_restore_the_depth_budget() {
        for depth in [MAX_TYPE_NESTING, MAX_TYPE_NESTING + 1, 4096] {
            let cst = checked(&format!("{}B", "(A) -> ".repeat(depth)));
            assert_eq!(
                cst.diagnostics().len(),
                usize::from(depth > MAX_TYPE_NESTING),
                "{depth}"
            );
            if depth > MAX_TYPE_NESTING {
                assert!(matches!(
                    cst.diagnostics()[0].kind,
                    DiagnosticKind::TypeNestingLimitExceeded { .. }
                ));
            }
        }
        let cst = checked(&format!("({}B, () -> C)", "(A) -> ".repeat(4096)));
        assert_eq!(cst.diagnostics().len(), 1);
        let tuple = child(&cst, root_type(&cst), CstKind::Tuple);
        let group = child(&cst, tuple, CstKind::Group(Delimiter::Parenthesis));
        let values: Vec<_> = cst
            .node(group)
            .unwrap()
            .children()
            .iter()
            .copied()
            .filter(|id| {
                cst.node(*id)
                    .is_some_and(|node| node.kind() == CstKind::Type)
            })
            .collect();
        assert_eq!(values.len(), 2);
        child(&cst, values[1], CstKind::FunctionType);
        let cst = checked(&format!("({}) -> B", "A,".repeat(4096)));
        assert!(cst.diagnostics().is_empty());
        let tuple = child(&cst, function(&cst), CstKind::Tuple);
        let group = child(&cst, tuple, CstKind::Group(Delimiter::Parenthesis));
        assert_eq!(
            cst.node(group)
                .unwrap()
                .children()
                .iter()
                .filter(|id| cst
                    .node(**id)
                    .is_some_and(|node| node.kind() == CstKind::Type))
                .count(),
            4096
        );
        for depth in [20, 22] {
            let cst = checked(&format!(
                "{}A{}",
                "({x: () -> ".repeat(depth),
                "})".repeat(depth)
            ));
            assert_eq!(cst.diagnostics().is_empty(), depth == 20);
        }
        let cst = checked(&format!("{}A{}", "Box<() -> ".repeat(40), ">".repeat(40)));
        assert_eq!(cst.diagnostics().len(), 1);
        assert!(matches!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::TypeNestingLimitExceeded { .. }
        ));
    }

    #[test]
    fn function_truncations_are_lossless_and_recognition_is_immutable() {
        for source in [
            " /*é🦀*/ ((A) -> B, {f: () -> C},) -> Box<(D) -> E | F> //tail",
            "type F<T> = (type A, T,) -> (T) -> {result: T}",
            "Box<(A) -> @ [B,C], () -> -1/0>",
        ] {
            for end in 0..=source.len() {
                if source.is_char_boundary(end) {
                    checked(&source[..end]);
                }
            }
        }
        let cst = group(lex(" /*é*/ (A) -> Box<(B) -> C>, Next"));
        let before = cst.tree(cst.root()).unwrap().to_string();
        let spans = cst.source().span_count();
        let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
        let mut events = Vec::new();
        let mut recovery = Recovery::default();
        parse_tuple_or_function(&mut cursor, &mut events, &mut recovery).unwrap();
        assert!(recovery.diagnostics.is_empty());
        assert_eq!(recovery.depth, 0);
        assert!(cursor.at(&Token::Comma));
        assert_eq!(cst.source().span_count(), spans);
        assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);
        assert!(matches!(
            events[0],
            Event::Start {
                kind: GrammarKind::FunctionType,
                position: 0
            }
        ));
    }

    proptest! {
        #[test]
        fn malformed_function_returns_preserve_all_scopes(parts in prop::collection::vec(prop::sample::select(vec!["A", "type", "=", "->", "|", "&", "::", ":", "..", "<", ">", ",", "(", ")", "[", "]", "{", "}", "/*é*/", "@", "\"->\"", "-1/0"]), 0..100)) {
            checked(&format!("(A) -> {}", parts.join(" ")));
        }
    }
}
