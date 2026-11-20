use crate::cst::{Cst, CstKind};
use crate::diagnostic::{DiagnosticKind, ExpectedSyntax};
use crate::parser::tests::assert_parse_with;
use crate::source::CstId;
use crate::token::{Delimiter, Token};
use crate::{MAX_EXPRESSION_NESTING, group, lex, parse_expression, parse_source_file};

fn child(cst: &Cst, parent: CstId, kind: CstKind) -> Option<CstId> {
    cst.node(parent)?
        .children()
        .iter()
        .copied()
        .find(|id| cst.node(*id).is_some_and(|node| node.kind() == kind))
}

fn modules(cst: &Cst) -> Vec<CstId> {
    let mut modules = Vec::new();
    let mut pending = vec![cst.root()];
    while let Some(id) = pending.pop() {
        if let Some(node) = cst.node(id) {
            if node.kind() == CstKind::Module {
                modules.push(id);
            }
            pending.extend(node.children().iter().rev().copied());
        }
    }
    modules
}

fn body_group(cst: &Cst, module: CstId) -> CstId {
    let block = child(cst, module, CstKind::Block).unwrap();
    child(cst, block, CstKind::Group(Delimiter::Brace)).unwrap()
}

#[test]
fn source_files_and_expression_blocks_can_contain_nested_modules() {
    let list = "mod M {type T = Int; mod Inner {}; def id: T = f let x = id(0); x}; mod S {}";
    for (source, parse) in [
        (list.into(), parse_source_file as fn(crate::Lexed) -> Cst),
        (format!("{{ {list} }}"), parse_expression),
    ] {
        let cst = assert_parse_with(&source, parse);
        assert!(cst.diagnostics().is_empty(), "{:?}", cst.diagnostics());
        let ids = modules(&cst);
        assert_eq!(ids.len(), 3);
        let [outer, inner, sibling] = ids[..] else {
            unreachable!()
        };
        assert_eq!(cst.source().slice(inner).unwrap().trim(), "mod Inner {}");
        assert_eq!(cst.source().slice(sibling).unwrap().trim(), "mod S {}");
        let group = body_group(&cst, outer);
        let items = child(&cst, group, CstKind::StatementList).unwrap();
        let body = cst.node(items).unwrap();
        let kinds: Vec<_> = body
            .children()
            .iter()
            .filter_map(|id| cst.node(*id))
            .map(|node| node.kind())
            .collect();
        assert_eq!(
            kinds,
            [
                CstKind::TypeDefinition,
                CstKind::Module,
                CstKind::Definition,
                CstKind::LetBinding,
                CstKind::Expression,
            ]
        );
        assert_eq!(
            body.children()
                .iter()
                .filter(|id| cst.token(**id) == Some(&Token::Semicolon))
                .count(),
            3
        );
        assert!(cst.source().slice(outer).unwrap().ends_with('}'));
    }
}

#[test]
fn explicit_braces_use_the_module_empty_body_rule_not_value_disambiguation() {
    for source in [
        "mod M {}",
        "mod /*é*/ M { //empty\n }",
        "mod M {;}",
        "mod M { /*é*/ ; //comment\n }",
    ] {
        let cst = assert_parse_with(source, parse_source_file);
        assert!(cst.diagnostics().is_empty(), "{source:?}");
        let group = body_group(&cst, modules(&cst)[0]);
        assert!(child(&cst, group, CstKind::StatementList).is_none());
        assert_eq!(
            cst.node(group)
                .unwrap()
                .children()
                .iter()
                .filter(|id| cst.token(**id) == Some(&Token::Semicolon))
                .count(),
            usize::from(source.contains(';')),
        );
    }
    for source in ["mod M {;;}", "mod M {x: 1}"] {
        let cst = assert_parse_with(source, parse_source_file);
        assert!(!cst.diagnostics().is_empty(), "{source:?}");
        let group = body_group(&cst, modules(&cst)[0]);
        assert!(child(&cst, group, CstKind::StatementList).is_some());
    }
    for (source, kind) in [("{}", CstKind::RecordExpression), ("{;}", CstKind::Block)] {
        let cst = assert_parse_with(source, parse_expression);
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        assert!(child(&cst, expression, kind).is_some());
        assert!(cst.diagnostics().is_empty());
    }
}

#[test]
fn a_module_is_an_item_not_a_value_expression() {
    for source in ["mod M {}", "f(mod M {})", "let x = mod M {}"] {
        let cst = assert_parse_with(source, parse_expression);
        assert!(!cst.diagnostics().is_empty(), "{source:?}");
        assert!(modules(&cst).is_empty());
    }
    let cst = assert_parse_with("let x = mod M {}", parse_source_file);
    assert!(!cst.diagnostics().is_empty());
    let list = child(&cst, cst.root(), CstKind::StatementList).unwrap();
    let binding = child(&cst, list, CstKind::LetBinding).unwrap();
    assert!(child(&cst, binding, CstKind::Expression).is_none());
    assert!(child(&cst, list, CstKind::Module).is_some());
}

#[test]
fn missing_module_parts_preserve_the_body_or_next_item() {
    for (prefix, expected, keeps_body) in [
        ("mod {}", ExpectedSyntax::Item("identifier"), true),
        ("mod <bad {}", ExpectedSyntax::Item("identifier"), true),
        ("mod", ExpectedSyntax::Item("identifier"), false),
        ("mod M", ExpectedSyntax::Token(&Token::OpenBrace), false),
        (
            "mod M <bad",
            ExpectedSyntax::Token(&Token::OpenBrace),
            false,
        ),
    ] {
        let source = format!("{prefix} /*é*/ mod Next {{}}");
        let cst = assert_parse_with(&source, parse_source_file);
        let ids = modules(&cst);
        assert_eq!(ids.len(), 2, "{source:?}");
        assert_eq!(child(&cst, ids[0], CstKind::Block).is_some(), keeps_body);
        assert!(cst.source().slice(ids[1]).unwrap().ends_with("mod Next {}"));
        let [diagnostic] = cst.diagnostics() else {
            panic!("{source:?}: {:?}", cst.diagnostics())
        };
        assert_eq!(diagnostic.kind, DiagnosticKind::ExpectedSyntax { expected });
    }
    let cst = assert_parse_with("mod M; type T = U; value", parse_source_file);
    let list = child(&cst, cst.root(), CstKind::StatementList).unwrap();
    assert!(child(&cst, list, CstKind::TypeDefinition).is_some());
    assert!(child(&cst, list, CstKind::Expression).is_some());
}

#[test]
fn a_direct_mod_keyword_stops_recovery_even_in_unbalanced_angle_text() {
    for prefix in [
        "type T = Box[A,,]",
        "let x: [T,,] A",
        "x.<hidden",
        "x + <*",
        "<junk",
        "mod Bad <junk",
    ] {
        let source = format!("{{{prefix} mod Next {{}}}}");
        let cst = assert_parse_with(&source, parse_expression);
        assert!(!cst.diagnostics().is_empty(), "{source:?}");
        let id = *modules(&cst).last().unwrap();
        assert_eq!(cst.source().slice(id).unwrap().trim(), "mod Next {}");
    }
    let cst = assert_parse_with("let x = f({mod Inner {}}); mod Next {}", parse_source_file);
    assert!(cst.diagnostics().is_empty());
    let list = child(&cst, cst.root(), CstKind::StatementList).unwrap();
    let binding = child(&cst, list, CstKind::LetBinding).unwrap();
    assert_eq!(
        cst.source().slice(binding),
        Some("let x = f({mod Inner {}})")
    );
    assert_eq!(modules(&cst).len(), 2);
}

#[test]
fn module_and_expression_groups_share_the_recursion_limit_and_restore_it() {
    let limit = MAX_EXPRESSION_NESTING;
    let source = format!(
        "{} x {} mod Next {{}}",
        "mod M {{".repeat(limit / 2),
        "}}".repeat(limit / 2)
    );
    let cst = assert_parse_with(&source, parse_source_file);
    assert!(cst.diagnostics().is_empty());

    let source = format!(
        "{}(x){} mod Next {{}}",
        "mod M {{".repeat(limit / 2),
        "}}".repeat(limit / 2)
    );
    let cst = assert_parse_with(&source, parse_source_file);
    let [diagnostic] = cst.diagnostics() else {
        panic!("{:?}", cst.diagnostics())
    };
    assert_eq!(
        diagnostic.kind,
        DiagnosticKind::ExpressionNestingLimitExceeded { limit }
    );
    let next = *modules(&cst).last().unwrap();
    assert!(child(&cst, next, CstKind::Block).is_some());
}

#[test]
fn very_deep_modules_skip_the_rejected_body_without_entering_it() {
    let limit = MAX_EXPRESSION_NESTING;
    let depth = 4096;
    let prefix = "mod M {";
    let source = format!("{};{}", prefix.repeat(depth), "}".repeat(depth));
    let original = group(lex(&source));
    let cst = assert_parse_with(&source, parse_source_file);
    let [diagnostic] = cst.diagnostics() else {
        panic!("{:?}", cst.diagnostics())
    };
    assert_eq!(
        diagnostic.kind,
        DiagnosticKind::ExpressionNestingLimitExceeded { limit }
    );
    assert_eq!(&source[diagnostic.span.range()], "{");
    assert_eq!(diagnostic.span.start, prefix.len() * (limit + 1) - 1);
    let ids = modules(&cst);
    assert_eq!(ids.len(), limit + 1);
    let error = child(&cst, *ids.last().unwrap(), CstKind::Error).unwrap();
    let rejected = *cst.node(error).unwrap().children().last().unwrap();
    assert_eq!(
        original.node(rejected).unwrap().children(),
        cst.node(rejected).unwrap().children()
    );
}

#[test]
fn module_truncations_keep_the_original_source_and_diagnostics() {
    let source = "mod /* é */ Outer {mod Inner {let x = \"🦀\"; x} mod End {}}";
    for end in source
        .char_indices()
        .map(|(index, _)| index)
        .chain([source.len()])
    {
        assert_parse_with(&source[..end], parse_source_file);
    }
}
