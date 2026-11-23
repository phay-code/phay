use crate::cst::{Cst, CstKind};
use crate::diagnostic::{DiagnosticKind, ExpectedSyntax};
use crate::parser::tests::assert_parse_with;
use crate::source::CstId;
use crate::token::{Delimiter, Token};
use crate::{parse_expression, parse_source_file, parse_type_definition};

fn child(cst: &Cst, parent: CstId, kind: CstKind) -> Option<CstId> {
    cst.node(parent)?
        .children()
        .iter()
        .copied()
        .find(|id| cst.node(*id).is_some_and(|node| node.kind() == kind))
}

fn list(cst: &Cst, in_block: bool) -> CstId {
    let root = cst.root();
    let scope = if in_block {
        let expression = child(cst, root, CstKind::Expression).unwrap();
        let block = child(cst, expression, CstKind::Block).unwrap();
        child(cst, block, CstKind::Group(Delimiter::Brace)).unwrap()
    } else {
        root
    };
    child(cst, scope, CstKind::StatementList).unwrap()
}

fn items(cst: &Cst, in_block: bool) -> Vec<(CstKind, &str)> {
    cst.node(list(cst, in_block))
        .unwrap()
        .children()
        .iter()
        .filter_map(|id| Some((cst.node(*id)?.kind(), cst.source().slice(*id)?.trim())))
        .collect()
}

/// Feed the same direct items into both contexts. Use input that does not select
/// the record grammar when surrounded with braces.
fn in_both_scopes(source: &str, check: impl Fn(&Cst, bool)) {
    check(&assert_parse_with(source, parse_source_file), false);
    check(
        &assert_parse_with(&format!("{{{source}}}"), parse_expression),
        true,
    );
}

#[test]
fn files_and_blocks_use_the_same_mixed_statement_list() {
    for separator in ["\n", "; "] {
        let source = [
            "type T[U,](U) = U | N",
            "def f: T[N] = g",
            "let x = f(1)",
            "{value: x}",
        ]
        .join(separator);
        let source = format!(" {source}; /* tail */ ");
        in_both_scopes(&source, |cst, in_block| {
            assert!(cst.diagnostics().is_empty(), "{:?}", cst.diagnostics());
            assert_eq!(
                items(cst, in_block),
                [
                    (CstKind::TypeDefinition, "type T[U,](U) = U | N"),
                    (CstKind::Definition, "def f: T[N] = g"),
                    (CstKind::LetBinding, "let x = f(1)"),
                    (CstKind::Expression, "{value: x}"),
                ]
            );
            let id = list(cst, in_block);
            let list = cst.node(id).unwrap();
            assert_eq!(
                list.children()
                    .iter()
                    .filter(|id| cst.token(**id) == Some(&Token::Semicolon))
                    .count(),
                1 + 3 * usize::from(separator.starts_with(';'))
            );
            assert!(cst.source().slice(id).unwrap().ends_with(';'));
        });
    }
}

#[test]
fn axioms_are_keyword_only_items_and_lists_own_their_terminators() {
    in_both_scopes(
        " /*lead*/ axiom; axiom x; ruleset Empty {}",
        |cst, in_block| {
            assert!(cst.diagnostics().is_empty(), "{:?}", cst.diagnostics());
            assert_eq!(
                items(cst, in_block),
                [
                    (CstKind::Axiom, "/*lead*/ axiom"),
                    (CstKind::Axiom, "axiom"),
                    (CstKind::Expression, "x"),
                    (CstKind::Ruleset, "ruleset Empty {}"),
                ]
            );
            let list = cst.node(list(cst, in_block)).unwrap();
            assert_eq!(
                list.children()
                    .iter()
                    .filter(|id| cst.token(**id) == Some(&Token::Semicolon))
                    .count(),
                2
            );
        },
    );
}

#[test]
fn ruleset_bodies_are_explicit_blocks_with_shared_item_syntax() {
    let cst = assert_parse_with(
        "ruleset R { axiom; def x = 1; let y = x; type T; mod M {} ruleset Nested { axiom } y }",
        parse_source_file,
    );
    assert!(cst.diagnostics().is_empty(), "{:?}", cst.diagnostics());
    let ruleset = child(&cst, list(&cst, false), CstKind::Ruleset).unwrap();
    let block = child(&cst, ruleset, CstKind::Block).unwrap();
    let group = child(&cst, block, CstKind::Group(Delimiter::Brace)).unwrap();
    let body = child(&cst, group, CstKind::StatementList).unwrap();
    assert_eq!(
        cst.node(body)
            .unwrap()
            .children()
            .iter()
            .filter_map(|id| cst.node(*id).map(|node| node.kind()))
            .collect::<Vec<_>>(),
        [
            CstKind::Axiom,
            CstKind::Definition,
            CstKind::LetBinding,
            CstKind::TypeDefinition,
            CstKind::Module,
            CstKind::Ruleset,
            CstKind::Expression,
        ]
    );
    let nested = child(&cst, body, CstKind::Ruleset).unwrap();
    let nested_block = child(&cst, nested, CstKind::Block).unwrap();
    let nested_group = child(&cst, nested_block, CstKind::Group(Delimiter::Brace)).unwrap();
    let nested_list = child(&cst, nested_group, CstKind::StatementList).unwrap();
    assert!(child(&cst, nested_list, CstKind::Axiom).is_some());

    for source in ["ruleset R {}", "ruleset R {;}"] {
        let cst = assert_parse_with(source, parse_source_file);
        assert!(cst.diagnostics().is_empty(), "{source}");
        let ruleset = child(&cst, list(&cst, false), CstKind::Ruleset).unwrap();
        let block = child(&cst, ruleset, CstKind::Block).unwrap();
        let group = child(&cst, block, CstKind::Group(Delimiter::Brace)).unwrap();
        assert!(child(&cst, group, CstKind::StatementList).is_none());
    }
}

#[test]
fn ruleset_body_with_a_record_like_prefix_still_uses_block_syntax() {
    let cst = assert_parse_with("ruleset R { x: 1; axiom }", parse_source_file);
    assert!(!cst.diagnostics().is_empty());
    let ruleset = child(&cst, list(&cst, false), CstKind::Ruleset).unwrap();
    let block = child(&cst, ruleset, CstKind::Block).unwrap();
    let group = child(&cst, block, CstKind::Group(Delimiter::Brace)).unwrap();
    let body = child(&cst, group, CstKind::StatementList).unwrap();
    assert!(child(&cst, body, CstKind::Axiom).is_some());
}

#[test]
fn axiom_and_ruleset_are_items_not_expression_forms() {
    for (item, kind) in [
        ("axiom", CstKind::Axiom),
        ("ruleset R {}", CstKind::Ruleset),
    ] {
        let cst = assert_parse_with(item, parse_expression);
        assert!(!cst.diagnostics().is_empty(), "{item}");
        assert!(child(&cst, cst.root(), kind).is_none());
        assert!(child(&cst, cst.root(), CstKind::StatementList).is_none());
    }
}

#[test]
fn incomplete_rulesets_retain_their_node_and_available_body() {
    for (source, expected, has_body) in [
        (
            "ruleset { axiom }",
            ExpectedSyntax::Item("identifier"),
            true,
        ),
        ("ruleset R", ExpectedSyntax::Token(&Token::OpenBrace), false),
    ] {
        in_both_scopes(source, |cst, in_block| {
            assert_eq!(cst.diagnostics().len(), 1, "{source}");
            assert_eq!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::ExpectedSyntax { expected }
            );
            let ruleset = child(cst, list(cst, in_block), CstKind::Ruleset).unwrap();
            assert_eq!(child(cst, ruleset, CstKind::Block).is_some(), has_body);
        });
    }
}

#[test]
fn greedy_types_and_expressions_can_cross_newlines() {
    for (source, expected) in [
        (
            "type A = type B\ntype C = D\n(x)",
            vec![
                (CstKind::TypeDefinition, "type A = type B"),
                (CstKind::TypeDefinition, "type C = D\n(x)"),
            ],
        ),
        (
            "type A = (X) -> type B",
            vec![(CstKind::TypeDefinition, "type A = (X) -> type B")],
        ),
        (
            "type A = F[type B]",
            vec![(CstKind::TypeDefinition, "type A = F[type B]")],
        ),
        (
            "let x: type A = type B = N = f\n(x)",
            vec![(CstKind::LetBinding, "let x: type A = type B = N = f\n(x)")],
        ),
        (
            "type A = B;\n(x); f\n(y)",
            vec![
                (CstKind::TypeDefinition, "type A = B"),
                (CstKind::Expression, "(x)"),
                (CstKind::Expression, "f\n(y)"),
            ],
        ),
    ] {
        in_both_scopes(source, |cst, in_block| {
            assert!(
                cst.diagnostics().is_empty(),
                "{source:?}: {:?}",
                cst.diagnostics()
            );
            assert_eq!(items(cst, in_block), expected);
        });
    }
}

#[test]
fn only_the_block_can_use_a_lone_semicolon_as_an_empty_marker() {
    for source in ["", " /*é*/ \n// comment"] {
        let cst = assert_parse_with(source, parse_source_file);
        assert!(cst.diagnostics().is_empty());
        assert!(child(&cst, cst.root(), CstKind::StatementList).is_none());
    }
    let cst = assert_parse_with(";", parse_source_file);
    assert_eq!(cst.diagnostics().len(), 1);
    assert_eq!(items(&cst, false), [(CstKind::Error, ";")]);
    for source in ["x;;", ";x", ";;"] {
        in_both_scopes(source, |cst, in_block| {
            assert!(!cst.diagnostics().is_empty());
            assert!(items(cst, in_block).contains(&(CstKind::Error, ";")));
        });
    }
    assert!(
        !assert_parse_with("type A;", parse_type_definition)
            .diagnostics()
            .is_empty()
    );
}

#[test]
fn recovery_keeps_later_items_in_both_scopes() {
    for (source, first_kind, next_kind, next) in [
        (
            "type A = Box[Broken,,] let y = 2",
            CstKind::TypeDefinition,
            CstKind::LetBinding,
            "let y = 2",
        ),
        (
            "type A = Box[Broken,,]; y",
            CstKind::TypeDefinition,
            CstKind::Expression,
            "y",
        ),
        (
            "type A = X | <broken def y = 2",
            CstKind::TypeDefinition,
            CstKind::Definition,
            "def y = 2",
        ),
        (
            "type A = ; type B",
            CstKind::TypeDefinition,
            CstKind::TypeDefinition,
            "type B",
        ),
        (
            "let x = <broken type A",
            CstKind::LetBinding,
            CstKind::TypeDefinition,
            "type A",
        ),
        (
            "let x = * y + type A",
            CstKind::LetBinding,
            CstKind::TypeDefinition,
            "type A",
        ),
        (
            "type A = N:: type B",
            CstKind::TypeDefinition,
            CstKind::TypeDefinition,
            "type B",
        ),
        (
            "def type A",
            CstKind::Definition,
            CstKind::TypeDefinition,
            "type A",
        ),
        (
            "f + * type A",
            CstKind::Expression,
            CstKind::TypeDefinition,
            "type A",
        ),
        (
            "f. type A",
            CstKind::Expression,
            CstKind::TypeDefinition,
            "type A",
        ),
        (
            "f.<broken type A",
            CstKind::Expression,
            CstKind::TypeDefinition,
            "type A",
        ),
        (
            "f.<broken; y",
            CstKind::Expression,
            CstKind::Expression,
            "y",
        ),
        (
            "<broken type A",
            CstKind::Error,
            CstKind::TypeDefinition,
            "type A",
        ),
    ] {
        in_both_scopes(source, |cst, in_block| {
            let items = items(cst, in_block);
            assert_eq!(items.len(), 2, "{source:?}: {items:?}");
            assert_eq!(items[0].0, first_kind, "{source:?}");
            assert_eq!(items[1], (next_kind, next), "{source:?}");
            assert!(
                cst.diagnostics().iter().any(|diagnostic| matches!(
                    diagnostic.kind,
                    DiagnosticKind::ExpectedSyntax { .. }
                )),
                "{source:?}"
            );
        });
    }
}

#[test]
fn recovery_leaves_axiom_and_ruleset_as_separate_items() {
    for (prefix, first_kind) in [
        ("<broken", CstKind::Error),
        ("type T = X | <broken", CstKind::TypeDefinition),
        ("let x: N::", CstKind::LetBinding),
        ("def f = x +", CstKind::Definition),
        ("mod M", CstKind::Module),
        ("ruleset Missing", CstKind::Ruleset),
        ("x + *", CstKind::Expression),
        ("x.", CstKind::Expression),
        ("x::", CstKind::Expression),
    ] {
        for (suffix, next_kind) in [
            ("axiom", CstKind::Axiom),
            ("ruleset R { axiom }", CstKind::Ruleset),
        ] {
            let source = format!("{prefix} {suffix}");
            in_both_scopes(&source, |cst, in_block| {
                assert!(!cst.diagnostics().is_empty(), "{source}");
                assert_eq!(
                    items(cst, in_block),
                    [(first_kind, prefix), (next_kind, suffix)],
                    "{source}",
                );
            });
        }
    }
}

#[test]
fn recovery_does_not_let_inner_markers_split_an_outer_item() {
    let source = "let x = f({ type A = ; let y = 2; y }); type B = N; x";
    in_both_scopes(source, |cst, in_block| {
        assert_eq!(
            items(cst, in_block),
            [
                (
                    CstKind::LetBinding,
                    "let x = f({ type A = ; let y = 2; y })"
                ),
                (CstKind::TypeDefinition, "type B = N"),
                (CstKind::Expression, "x"),
            ],
        );
        assert_eq!(cst.diagnostics().len(), 1);
        assert_eq!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::ExpectedSyntax {
                expected: ExpectedSyntax::Item("type")
            }
        );
    });
}

#[test]
fn nested_axiom_and_ruleset_markers_do_not_end_the_outer_item() {
    let initializer = "let x = f({ ruleset R { def f = axiom } axiom })";
    let source = format!("{initializer} axiom");
    in_both_scopes(&source, |cst, in_block| {
        assert_eq!(
            items(cst, in_block),
            [
                (CstKind::LetBinding, initializer),
                (CstKind::Axiom, "axiom")
            ],
        );
        assert_eq!(cst.diagnostics().len(), 1);
        assert_eq!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::ExpectedSyntax {
                expected: ExpectedSyntax::Item("expression")
            }
        );
    });
}

#[test]
fn source_file_truncations_preserve_all_source() {
    let source = concat!(
        "// é\n type A[T] = Box[T]; def f: A[N] = {type B = \"🦀\"; let x = 1; x}\n f()",
        "\nruleset /* é */ Outer { ruleset Inner { axiom; } axiom x }\naxiom;",
    );
    for end in source
        .char_indices()
        .map(|(index, _)| index)
        .chain([source.len()])
    {
        assert_parse_with(&source[..end], parse_source_file);
    }
}

#[test]
fn wide_files_keep_semicolon_free_type_definitions_flat() {
    let count = 4096;
    let source = "type T = N\n".repeat(count);
    let cst = assert_parse_with(&source, parse_source_file);
    assert!(cst.diagnostics().is_empty());
    let items = items(&cst, false);
    assert_eq!(items.len(), count);
    assert!(
        items
            .iter()
            .all(|item| *item == (CstKind::TypeDefinition, "type T = N"))
    );
}
