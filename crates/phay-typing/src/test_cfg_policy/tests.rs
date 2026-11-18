use super::*;
use std::path::Path;

const GUARD: Approved = Approved {
    file: "src/lib.rs",
    owner: "fn answer",
    kind: "expression",
    condition: "cfg(test)",
    code: r#"#[cfg(test)] if exhausted { panic!("exhausted"); }"#,
    rationale: "Assertion-only fixture guard.",
};
const SOURCE: &str = r#"fn answer(exhausted: bool) -> bool {
        #[cfg(test)] if exhausted { panic!("exhausted"); }
        false
    }"#;

fn scan(source: &str) -> Vec<Site> {
    collect(&BTreeMap::from([("src/lib.rs".into(), source.into())])).unwrap()
}

#[test]
fn unchanged_approved_code_passes_without_line_number_or_comment_dependencies() {
    check(scan(SOURCE), &[GUARD]).unwrap();
    let reformatted = r#"
            /// A new explanation does not change the guard.
            fn answer(exhausted: bool) -> bool {
                #[cfg( test )]
                // Ordinary comments and formatting are irrelevant.
                if exhausted {
                    panic!("exhausted");
                }
                false
            }
        "#;
    check(scan(reformatted), &[GUARD]).unwrap();
}

#[test]
fn added_changed_moved_and_duplicate_occurrences_fail() {
    assert!(check(scan(SOURCE), &[]).unwrap_err().contains("unapproved"));
    for changed in [
        SOURCE.replace("panic!(\"exhausted\");", "return true;"),
        SOURCE.replace("if exhausted", "if !exhausted"),
        SOURCE.replace("cfg(test)", "cfg(not(test))"),
        SOURCE.replace("fn answer", "fn other"),
        SOURCE.replace(
            "false\n",
            r#"#[cfg(test)] if exhausted { panic!("exhausted"); } false"#,
        ),
    ] {
        assert!(
            check(scan(&changed), &[GUARD]).is_err(),
            "accepted {changed}"
        );
    }
    let other_file = BTreeMap::from([
        ("src/lib.rs".into(), "mod other;".into()),
        ("src/other.rs".into(), SOURCE.into()),
    ]);
    assert!(check(collect(&other_file).unwrap(), &[GUARD]).is_err());
}

#[test]
fn stale_entries_and_missing_rationales_fail() {
    assert!(check(Vec::new(), &[GUARD]).unwrap_err().contains("stale"));
    let missing = Approved {
        rationale: " ",
        ..GUARD
    };
    assert!(
        check(scan(SOURCE), &[missing])
            .unwrap_err()
            .contains("rationale")
    );
    assert!(
        check(scan(SOURCE), &[GUARD, GUARD])
            .unwrap_err()
            .contains("stale")
    );
}

#[test]
fn invalid_source_and_approval_syntax_fail_instead_of_being_skipped() {
    let sources = BTreeMap::from([("src/lib.rs".into(), "fn broken(".into())]);
    assert!(collect(&sources).is_err());
    for approval in [
        Approved {
            condition: "cfg(",
            ..GUARD
        },
        Approved {
            code: "if {",
            ..GUARD
        },
        Approved {
            kind: "unknown node",
            ..GUARD
        },
    ] {
        assert!(check(scan(SOURCE), &[approval]).is_err());
    }
}

#[test]
fn changing_a_switch_default_fails_even_with_the_same_attribute_and_field_name() {
    let source = "fn new() { let q = Query { #[cfg(test)] use_memo: true }; }";
    let approval = Approved {
        file: "src/lib.rs",
        owner: "fn new",
        kind: "field initializer",
        condition: "cfg(test)",
        code: "#[cfg(test)] use_memo: true",
        rationale: "Default matches production.",
    };
    check(scan(source), &[approval]).unwrap();
    assert!(check(scan(&source.replace("true", "false")), &[approval]).is_err());
}

#[test]
fn detects_negated_compound_nested_attribute_and_expression_conditions() {
    for condition in [
        "cfg(not(test))",
        "cfg(all(test, unix))",
        "cfg(any(unix, test))",
        "cfg_attr(test, inline)",
        "cfg_attr(not(test), allow(dead_code))",
        "cfg_attr(feature = \"alternate\", cfg(test))",
        "cfg(r#test)",
        "r#cfg_attr(not(r#test), inline)",
    ] {
        let source = format!("#[{condition}] fn answer() {{}}");
        let sites = scan(&source);
        assert_eq!(sites.len(), 1, "{source}");
        assert!(check(sites, &[]).is_err());
    }
    for expression in [
        "cfg!(test)",
        "cfg!(not(test))",
        "std::cfg!(all(test, unix))",
        "std::r#cfg!(r#test)",
    ] {
        let source = format!("fn answer() -> bool {{ {expression} }}");
        let sites = scan(&source);
        assert_eq!(sites.len(), 1, "{source}");
        assert!(check(sites, &[]).is_err());
    }
    assert!(check(scan("#![cfg(test)] fn answer() {}"), &[]).is_err());
}

#[test]
fn expression_conditions_can_be_approved_without_a_blanket_macro_exception() {
    let approval = Approved {
        file: "src/lib.rs",
        owner: "fn answer",
        kind: "expression",
        condition: "cfg!(test)",
        code: "cfg!(test)",
        rationale: "Fixture approval for one exact expression, not all cfg! uses.",
    };
    check(scan("fn answer() -> bool { cfg!(test) }"), &[approval]).unwrap();
    assert!(check(scan("fn answer() -> bool { cfg!(not(test)) }"), &[approval]).is_err());
}

#[test]
fn detects_gates_on_fields_initializers_locals_arms_variants_and_methods() {
    let source = r#"
            struct S { #[cfg(test)] x: usize }
            enum E { #[cfg(test)] A, B }
            impl S { #[cfg(test)] fn check() {} }
            trait T { #[cfg(test)] fn check(); }
            fn answer() {
                let s = S { #[cfg(test)] x: 0 };
                #[cfg(test)] let n = 0;
                #[cfg(test)] { let _ = n; }
                match 0 { #[cfg(test)] 0 => (), _ => () }
            }
        "#;
    let sites = scan(source);
    let mut kinds: Vec<_> = sites.iter().map(|site| site.kind).collect();
    kinds.sort_unstable();
    assert_eq!(
        kinds,
        [
            "expression",
            "field",
            "field initializer",
            "impl item",
            "local",
            "match arm",
            "trait item",
            "variant"
        ]
    );
    assert!(check(sites, &[]).is_err());
}

#[test]
fn ignores_strings_comments_docs_and_feature_names_that_are_not_the_test_flag() {
    let source = r##"
            //! cfg!(test) is documentation, not an executed conditional.
            const EXAMPLE: &str = "#[cfg(test)] return true;";
            // cfg!(test)
            #[cfg(feature = "test")]
            fn answer() -> bool { cfg!(feature = "test") }
        "##;
    assert!(scan(source).is_empty());
}

#[test]
fn only_private_exactly_test_gated_inline_test_modules_are_automatically_exempt() {
    let source = r#"#[cfg(test)] mod tests {
            #[cfg(test)] fn helper() { include!("unused.rs"); }
        }"#;
    assert!(scan(source).is_empty());
    for changed in [
        source.replacen("mod tests", "pub mod tests", 1),
        source.replacen("mod tests", "mod replacement", 1),
        source.replacen("#[cfg(test)]", "#[cfg(all(test, unix))]", 1),
        source.replacen("#[cfg(test)]", "", 1),
    ] {
        // The last case exposes the unsupported include!, which must fail
        // closed rather than allowing the name `tests` to hide source.
        let sources = BTreeMap::from([("src/lib.rs".into(), changed)]);
        if let Ok(sites) = collect(&sources) {
            assert!(check(sites, &[]).is_err());
        }
    }
}

#[test]
fn test_only_external_modules_need_an_approved_declaration() {
    let sources = BTreeMap::from([
        ("src/lib.rs".into(), "#[cfg(test)] mod fixture;".into()),
        (
            "src/fixture.rs".into(),
            "#[cfg(test)] fn helper() {}".into(),
        ),
    ]);
    let approval = Approved {
        file: "src/lib.rs",
        owner: "fixture",
        kind: "item",
        condition: "cfg(test)",
        code: "#[cfg(test)] mod fixture;",
        rationale: "Test-only fixture module.",
    };
    let sites = collect(&sources).unwrap();
    assert_eq!(sites.len(), 1);
    assert!(check(sites, &[]).is_err());
    check(collect(&sources).unwrap(), &[approval]).unwrap();
}

#[test]
fn resolves_colocated_unit_tests_without_scanning_their_body() {
    let sources = BTreeMap::from([
        ("src/lib.rs".into(), "mod outer;".into()),
        (
            "src/outer/mod.rs".into(),
            "/// Tests.\n#[cfg(test)] mod tests;\nfn answer() -> bool { cfg!(test) }".into(),
        ),
        (
            "src/outer/tests.rs".into(),
            r#"#[cfg(test)] fn helper() { include!("unused.rs"); }"#.into(),
        ),
    ]);
    let sites = collect(&sources).unwrap();
    assert_eq!(sites.len(), 1);
    assert_eq!(sites[0].file, "src/outer/mod.rs");
    assert_eq!(sites[0].owner, "outer::fn answer");
    assert!(check(sites, &[]).unwrap_err().contains("unapproved"));
}

#[test]
fn external_unit_tests_require_one_colocated_file() {
    let mut sources = BTreeMap::from([("src/lib.rs".into(), "#[cfg(test)] mod tests;".into())]);
    assert!(
        collect(&sources)
            .unwrap_err()
            .contains("expected one source")
    );
    sources.insert("src/tests/mod.rs".into(), String::new());
    assert!(
        collect(&sources)
            .unwrap_err()
            .contains("expected colocated unit test file")
    );
    sources.insert("src/tests.rs".into(), String::new());
    let error = collect(&sources).unwrap_err();
    assert!(error.contains("src/tests.rs") && error.contains("src/tests/mod.rs"));
    sources.remove("src/tests/mod.rs");
    assert!(collect(&sources).unwrap().is_empty());
}

#[test]
fn external_unit_test_exemption_requires_an_exact_private_declaration() {
    for declaration in [
        "#[cfg(test)] pub mod tests;",
        "#[cfg(test)] pub(crate) mod tests;",
        "#[cfg(test)] #[cfg(test)] mod tests;",
        "#[cfg(all(test, unix))] mod tests;",
        "#[cfg(any(test, unix))] mod tests;",
        "#[cfg_attr(unix, cfg(test))] mod tests;",
        "mod tests;",
    ] {
        let sources = BTreeMap::from([
            ("src/lib.rs".into(), declaration.into()),
            (
                "src/tests.rs".into(),
                "fn answer() -> bool { cfg!(test) }".into(),
            ),
        ]);
        assert!(
            check(collect(&sources).unwrap(), &[]).is_err(),
            "{declaration}"
        );
    }
    for declaration in [
        r#"#[cfg(test)] #[path = "other.rs"] mod tests;"#,
        r#"#[cfg(test)] #[cfg_attr(test, path = "other.rs")] mod tests;"#,
    ] {
        let sources = BTreeMap::from([
            ("src/lib.rs".into(), declaration.into()),
            ("src/tests.rs".into(), String::new()),
            ("src/other.rs".into(), String::new()),
        ]);
        assert!(
            collect(&sources).unwrap_err().contains("path overrides"),
            "{declaration}"
        );
    }
}

#[test]
fn follows_file_directory_and_inline_modules_including_inactive_branches() {
    let sources = BTreeMap::from([
        (
            "src/lib.rs".into(),
            "mod outer; mod inline { mod child; }".into(),
        ),
        ("src/outer.rs".into(), "mod leaf;".into()),
        (
            "src/outer/leaf/mod.rs".into(),
            "#[cfg(not(test))] fn answer() {}".into(),
        ),
        (
            "src/inline/child.rs".into(),
            "fn answer() -> bool { cfg!(test) }".into(),
        ),
    ]);
    let sites = collect(&sources).unwrap();
    assert_eq!(sites.len(), 2);
    assert!(
        sites
            .iter()
            .any(|site| site.file == "src/outer/leaf/mod.rs"
                && site.owner == "outer::leaf::fn answer")
    );
    assert!(
        sites
            .iter()
            .any(|site| site.file == "src/inline/child.rs"
                && site.owner == "inline::child::fn answer")
    );
    assert!(check(sites, &[]).is_err());
}

#[test]
fn detects_test_configuration_inside_opaque_macro_tokens() {
    for source in [
        "macro_rules! generated { () => { #[cfg(test)] fn answer() {} }; }",
        "macro_rules! generated { () => { fn answer() -> bool { cfg!(test) } }; }",
        "generate! { #[cfg_attr(not(test), inline)] fn answer() {} }",
    ] {
        let sites = scan(source);
        assert_eq!(sites.len(), 1, "{source}");
        assert!(check(sites, &[]).is_err());
    }
    assert!(scan(r#"generate!("cfg!(test)");"#).is_empty());
    assert!(scan(r#"generate! { #[cfg(feature = "$")] fn answer() {} }"#).is_empty());
}

#[test]
fn macro_data_is_not_discarded_as_documentation() {
    let source = r#"fn answer() { #[cfg(test)] inspect!(#[doc = "a"]); }"#;
    let sites = scan(source);
    assert_eq!(sites.len(), 1);
    let changed = scan(&source.replace("\"a\"", "\"b\""));
    assert_ne!(sites[0].code, changed[0].code);
}

#[test]
fn unsupported_source_indirection_fails_closed() {
    for source in [
        "#[path = \"other.rs\"] mod other;",
        "#[cfg_attr(test, path = \"other.rs\")] mod other;",
        "include!(\"other.rs\");",
        "macro_rules! generated { () => { include!(\"other.rs\"); }; }",
        "macro_rules! generated { ($p:meta) => { #[cfg($p)] fn answer() {} }; }",
    ] {
        let sources = BTreeMap::from([("src/lib.rs".into(), source.into())]);
        assert!(collect(&sources).is_err(), "accepted {source}");
    }
    assert!(
        collect(&BTreeMap::from([(
            "src/lib.rs".into(),
            "mod missing;".into()
        )]))
        .is_err()
    );
    let ambiguous = BTreeMap::from([
        ("src/lib.rs".into(), "mod duplicate;".into()),
        ("src/duplicate.rs".into(), "".into()),
        ("src/duplicate/mod.rs".into(), "".into()),
    ]);
    assert!(collect(&ambiguous).is_err());
}

fn read_sources(directory: &Path, root: &Path, sources: &mut BTreeMap<String, String>) {
    for entry in std::fs::read_dir(directory).expect("read source directory") {
        let path = entry.expect("read directory entry").path();
        if path.is_dir() {
            read_sources(&path, root, sources);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            sources.insert(
                path.strip_prefix(root)
                    .unwrap()
                    .to_str()
                    .unwrap()
                    .replace('\\', "/"),
                std::fs::read_to_string(path).expect("read Rust source"),
            );
        }
    }
}

#[test]
fn production_test_conditionals_match_the_reviewed_allowlist() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut sources = BTreeMap::new();
    read_sources(&root.join("src"), root, &mut sources);
    let sites = collect(&sources).expect("parse library source graph");
    if let Err(errors) = check(sites, allowlist::APPROVED) {
        panic!("{errors}");
    }
}
