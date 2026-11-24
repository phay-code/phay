use super::*;
use crate::cst::{Cst, CstKind};
use crate::diagnostic::DiagnosticKind;
use crate::parser::tests::assert_parse_with;
use crate::source::CstId;
use crate::token::Delimiter;
use crate::{
    group, lex, parse_let_binding, parse_type, parse_type_annotation, parse_type_definition,
};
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
        "Box[(A) -> B, () -> C]",
        "{ f: (A) -> B, .. }",
        "((A) -> B, () -> C)",
        "Foo[() -> A]((B) -> C,)",
        "type F[T](() -> T) = (T) -> { value: T }",
        "() -> type Result = A | B",
        "(type Local = A | B) -> C",
        r#"() -> "ok" | -1/2"#,
    ] {
        assert!(checked(source).diagnostics().is_empty(), "{source:?}");
    }
    assert!(
        assert_parse_with("type F[T] = (T) -> T", parse_type_definition)
            .diagnostics()
            .is_empty()
    );
    for source in [
        "Foo(A) -> B",
        "Core::Foo[A](B) -> C",
        "type Foo -> B",
        "type Foo(A) -> B",
        "{x: A} -> B",
        "-1 -> B",
        r#""s" -> B"#,
        "(name: A) -> B",
        "[T](T) -> T",
    ] {
        assert!(!checked(source).diagnostics().is_empty(), "{source:?}");
    }
    assert!(
        !assert_parse_with("(type T) -> R", parse_type_definition)
            .diagnostics()
            .is_empty()
    );
    for source in [
        "()",
        "(A)",
        "(A,)",
        "A",
        "Core::Box[T]",
        "Foo(A)",
        "type Foo(A)",
    ] {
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
fn shorthand_parameter_is_an_unsuffixed_reference_with_no_synthetic_tuple() {
    for (source, spelling) in [
        ("T -> U", "T"),
        (
            " /*é*/ Core::Box[T] /*arrow*/ -> T //tail",
            " /*é*/ Core::Box[T]",
        ),
        ("Outer[A]::Inner[B,] -> C", "Outer[A]::Inner[B,]"),
    ] {
        let cst = checked(source);
        assert!(cst.diagnostics().is_empty(), "{source:?}");
        let func = function(&cst);
        let parameter = child(&cst, func, CstKind::TypeRef);
        assert_eq!(cst.source().slice(parameter), Some(spelling));
        assert!(cst.node(func).unwrap().children().iter().all(|id| {
            cst.node(*id)
                .is_none_or(|node| node.kind() != CstKind::Tuple)
        }));
        child(&cst, func, CstKind::Type);
    }
}

#[test]
fn shorthand_function_types_work_in_nested_types_and_binding_annotations() {
    for source in [
        "Box[A -> B]",
        "{f: A -> B, ..}",
        "(A -> B, () -> C)",
        "type F[T] = T -> T",
        "(Foo(A)) -> B",
    ] {
        assert!(checked(source).diagnostics().is_empty(), "{source:?}");
    }
    assert!(
        assert_parse_with("[T] T -> T", parse_type_annotation)
            .diagnostics()
            .is_empty()
    );
    assert!(
        assert_parse_with("let id: T -> T = Builtins::identity", parse_let_binding)
            .diagnostics()
            .is_empty()
    );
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
        ("A | B -> C | D & E", CstKind::Union),
        ("A & B -> C | D & E", CstKind::Intersection),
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
fn shorthand_arrows_associate_to_the_right() {
    let cst = checked("A -> B -> C | D");
    assert!(cst.diagnostics().is_empty());
    let outer = function(&cst);
    let inner = child(
        &cst,
        child(&cst, outer, CstKind::Type),
        CstKind::FunctionType,
    );
    for (id, name) in [(outer, "A"), (inner, "B")] {
        assert_eq!(
            cst.source()
                .slice(child(&cst, id, CstKind::TypeRef))
                .unwrap()
                .trim(),
            name
        );
    }
    let returned = child(&cst, inner, CstKind::Type);
    assert_eq!(cst.source().slice(returned).unwrap().trim(), "C | D");
    child(&cst, returned, CstKind::Union);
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
        ("A ->", Expected::Item("type")),
        ("Box[A ->, Next]", Expected::Item("type")),
        ("A:: -> B", Expected::Item("identifier")),
        ("Box[() ->, Next]", Expected::Item("type")),
        ("(() ->, Next)", Expected::Item("type")),
        ("{ f: () ->, next: B }", Expected::Item("type")),
        ("() -> -> B", Expected::Item("type")),
        ("(A,,B) -> C", Expected::Item("type")),
        ("(A B) -> C", Expected::Token(&Token::Comma)),
        ("Box[(A) -> [X,,Y], Next]", Expected::Item("type")),
        ("Box[(A) -> =<X,Y>, Next]", Expected::Item("type")),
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
    let cst = checked("Box[() ->, Next]");
    let reference = child(&cst, root_type(&cst), CstKind::TypeRef);
    let segment = child(&cst, reference, CstKind::TypeSegment);
    let arguments = child(&cst, segment, CstKind::GenericArguments);
    let values: Vec<_> = cst
        .node(crate::parser::tests::bracket_group(&cst, arguments))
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
    for source in ["(", "(A -> B", "((A) ->", "Box[(A) -> (B)]"] {
        checked(source);
    }
}

#[test]
fn function_width_is_iterative_and_returns_share_and_restore_the_depth_budget() {
    for prefix in ["(A) -> ", "A -> "] {
        for depth in [MAX_TYPE_NESTING, MAX_TYPE_NESTING + 1, 4096] {
            let cst = checked(&format!("{}B", prefix.repeat(depth)));
            assert_eq!(
                cst.diagnostics().len(),
                usize::from(depth > MAX_TYPE_NESTING),
                "{prefix:?}, {depth}"
            );
            if depth > MAX_TYPE_NESTING {
                assert!(matches!(
                    cst.diagnostics()[0].kind,
                    DiagnosticKind::TypeNestingLimitExceeded { .. }
                ));
            }
        }
    }
    let cst = checked(&format!("({}B, () -> C)", "A -> ".repeat(4096)));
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
    let cst = checked(&format!("{}A{}", "Box[() -> ".repeat(40), "]".repeat(40)));
    assert_eq!(cst.diagnostics().len(), 1);
    assert!(matches!(
        cst.diagnostics()[0].kind,
        DiagnosticKind::TypeNestingLimitExceeded { .. }
    ));
}

#[test]
fn function_truncations_are_lossless_and_recognition_is_immutable() {
    for source in [
        " /*é🦀*/ ((A) -> B, {f: () -> C},) -> Box[(D) -> E | F] //tail",
        "type F[T] = (type A, T,) -> (T) -> {result: T}",
        "Box[(A) -> @ [B,C], () -> -1/0]",
        " /*é*/ Core::Box[A -> B]::Inner[T] -> T -> Box[T | B] //tail",
    ] {
        for end in 0..=source.len() {
            if source.is_char_boundary(end) {
                checked(&source[..end]);
            }
        }
    }
    let cst = group(lex(" /*é*/ (A) -> Box[(B) -> C], Next"));
    let before = cst.tree(cst.root()).unwrap().to_string();
    let spans = cst.source().span_count();
    let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
    let mut events = Vec::new();
    let mut recovery = Recovery::default();
    parse_tuple_or_reference_atom(&mut cursor, &mut events, &mut recovery).unwrap();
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
        let suffix = parts.join(" ");
        checked(&format!("(A) -> {suffix}"));
        checked(&format!("Core::A[T] -> {suffix}"));
    }
}
