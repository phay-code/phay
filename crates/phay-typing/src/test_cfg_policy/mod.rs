//! Source-level guard for reviewed differences between library and unit-test builds.
//!
//! Follow modules from `src/lib.rs` without evaluating configuration predicates.
//! Ordinary private inline `#[cfg(test)] mod tests` bodies are test code. Other
//! test-dependent syntax must match the allowlist, including its enclosing item
//! and complete gated node. Reviewed test-only external modules are not followed.
//!
//! This checks unexpanded repository source, not generated code or dependencies.
//! Inspect macro tokens conservatively; reject opaque conditional parameters,
//! code inclusion, and module path overrides rather than silently missing them.
//! Matching syntax is a review fence, not a semantic equivalence proof.

mod allowlist;

use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use std::collections::BTreeMap;
use std::path::Path;
use syn::ext::IdentExt;
use syn::parse::Parser;
use syn::visit::{self, Visit};

/// One occurrence, not a set entry: duplicate occurrences also require review.
#[derive(Debug, PartialEq, Eq)]
struct Site {
    file: String,
    owner: String,
    kind: &'static str,
    condition: String,
    code: String,
}

/// A reviewed occurrence. Keep rationale alongside readable Rust, not a hash.
#[derive(Clone, Copy)]
struct Approved {
    file: &'static str,
    owner: &'static str,
    kind: &'static str,
    condition: &'static str,
    code: &'static str,
    rationale: &'static str,
}

/// Ignore formatting, ordinary comments, and outer Rustdoc attributes. Do not
/// strip tokens inside groups: attributes there could be executable macro data.
fn normalized(tokens: impl ToTokens) -> String {
    fn without_docs(tokens: TokenStream) -> TokenStream {
        let mut result = TokenStream::new();
        let mut tokens = tokens.into_iter().peekable();
        while let Some(token) = tokens.next() {
            if matches!(&token, TokenTree::Punct(p) if p.as_char() == '#')
                && let Some(TokenTree::Group(group)) = tokens.peek()
                && group.delimiter() == proc_macro2::Delimiter::Bracket
                && matches!(group.stream().into_iter().next(), Some(TokenTree::Ident(id)) if id == "doc")
            {
                tokens.next();
                continue;
            }
            result.extend([token]);
        }
        result
    }
    without_docs(tokens.into_token_stream()).to_string()
}

fn has_ident(tokens: TokenStream, name: &str) -> bool {
    tokens.into_iter().any(|token| match token {
        TokenTree::Ident(id) => id.unraw() == name,
        TokenTree::Group(group) => has_ident(group.stream(), name),
        _ => false,
    })
}

fn has_dollar(tokens: TokenStream) -> bool {
    tokens.into_iter().any(|token| match token {
        TokenTree::Punct(punct) => punct.as_char() == '$',
        TokenTree::Group(group) => has_dollar(group.stream()),
        _ => false,
    })
}

fn path_is(path: &syn::Path, name: &str) -> bool {
    path.get_ident().is_some_and(|id| id.unraw() == name)
}

/// Parse approved fragments as the same AST node used for source occurrences.
/// This avoids differences between source-token and syn's punctuation spacing.
fn approved_code(kind: &str, code: &str) -> syn::Result<String> {
    let tokens: TokenStream = code.parse()?;
    Ok(match kind {
        "item" => normalized(syn::parse2::<syn::Item>(tokens)?),
        "impl item" => normalized(syn::parse2::<syn::ImplItem>(tokens)?),
        "trait item" => normalized(syn::parse2::<syn::TraitItem>(tokens)?),
        "expression" => normalized(syn::parse2::<syn::Expr>(tokens)?),
        "field" => normalized(
            syn::Field::parse_named
                .parse2(tokens.clone())
                .or_else(|_| syn::Field::parse_unnamed.parse2(tokens))?,
        ),
        "field initializer" => normalized(syn::parse2::<syn::FieldValue>(tokens)?),
        "local" => {
            let block = syn::parse2::<syn::Block>(quote::quote!({ #tokens }))?;
            if block.stmts.len() != 1 || !matches!(block.stmts[0], syn::Stmt::Local(_)) {
                return Err(syn::Error::new_spanned(
                    block,
                    "expected one local declaration",
                ));
            }
            normalized(&block.stmts[0])
        }
        "inner attribute" => {
            let attributes = syn::Attribute::parse_inner.parse2(tokens)?;
            if attributes.len() != 1 {
                return Err(syn::Error::new(
                    proc_macro2::Span::call_site(),
                    "expected one inner attribute",
                ));
            }
            normalized(&attributes[0])
        }
        "match arm" => normalized(syn::parse2::<syn::Arm>(tokens)?),
        "variant" => normalized(syn::parse2::<syn::Variant>(tokens)?),
        "file" => normalized(syn::parse2::<syn::File>(tokens)?),
        _ => {
            return Err(syn::Error::new(
                proc_macro2::Span::call_site(),
                "unknown node kind",
            ));
        }
    })
}

fn exact_test_gate(attrs: &[syn::Attribute]) -> bool {
    attrs
        .iter()
        .any(|attr| normalized(&attr.meta) == "cfg (test)")
}

#[derive(Clone, Copy)]
struct Node<'ast> {
    kind: &'static str,
    syntax: &'ast dyn ToTokens,
}

/// A normal external module and its two conventional source locations.
struct Module {
    candidates: [String; 2],
    directory: String,
    owner: Vec<String>,
}

struct Scanner<'ast> {
    file: &'ast str,
    owner: Vec<String>,
    directory: String,
    node: Option<Node<'ast>>,
    sites: Vec<Site>,
    modules: Vec<Module>,
    errors: Vec<String>,
}

impl<'ast> Scanner<'ast> {
    fn within(
        &mut self,
        label: Option<String>,
        kind: &'static str,
        syntax: &'ast dyn ToTokens,
        visit: impl FnOnce(&mut Self),
    ) {
        let previous = self.node.replace(Node { kind, syntax });
        if let Some(label) = &label {
            self.owner.push(label.clone());
        }
        visit(self);
        if label.is_some() {
            self.owner.pop();
        }
        self.node = previous;
    }

    fn record(&mut self, condition: String, attribute: Option<&syn::Attribute>) {
        let node = self
            .node
            .expect("every attribute and macro has an enclosing node");
        // Inner attributes configure the enclosing scope. For cfg_attr, freeze
        // the attribute itself rather than every unrelated item in that scope.
        let inner_cfg_attr = attribute.filter(|attr| {
            matches!(attr.style, syn::AttrStyle::Inner(_)) && path_is(attr.path(), "cfg_attr")
        });
        self.sites.push(Site {
            file: self.file.into(),
            owner: self.owner.join("::"),
            kind: if inner_cfg_attr.is_some() {
                "inner attribute"
            } else {
                node.kind
            },
            condition,
            code: inner_cfg_attr.map_or_else(|| normalized(node.syntax), normalized),
        });
    }

    fn error(&mut self, message: &str) {
        self.errors.push(format!(
            "{}: {}: {message}",
            self.file,
            self.owner.join("::")
        ));
    }

    /// Macro token trees are opaque syntax, so configuration forwarded through
    /// metavariables cannot be classified safely. Literal strings are not code.
    fn inspect_tokens(&mut self, tokens: TokenStream) {
        let tokens: Vec<_> = tokens.into_iter().collect();
        for (index, token) in tokens.iter().enumerate() {
            if let TokenTree::Ident(id) = token {
                let id = id.unraw();
                let tail = &tokens[index + 1..];
                if id == "include"
                    && matches!(tail, [TokenTree::Punct(p), TokenTree::Group(_), ..] if p.as_char() == '!')
                {
                    self.error("opaque include! requires extending the source-policy checker");
                }
                if id == "cfg" || id == "cfg_attr" {
                    let group = match tail {
                        [TokenTree::Group(group), ..] => Some(group),
                        [TokenTree::Punct(p), TokenTree::Group(group), ..]
                            if p.as_char() == '!' =>
                        {
                            Some(group)
                        }
                        _ => None,
                    };
                    if let Some(group) = group {
                        if has_dollar(group.stream()) {
                            self.error("opaque configuration arguments require review");
                        }
                        if has_ident(group.stream(), "test") {
                            self.record(
                                format!("opaque {id} {}", normalized(group.stream())),
                                None,
                            );
                        }
                    }
                }
            }
            if let TokenTree::Group(group) = token {
                self.inspect_tokens(group.stream());
            }
        }
    }
}

macro_rules! visit_node {
    ($method:ident, $ty:ty, $kind:literal) => {
        fn $method(&mut self, node: &'ast $ty) {
            self.within(None, $kind, node, |this| visit::$method(this, node));
        }
    };
}

impl<'ast> Visit<'ast> for Scanner<'ast> {
    visit_node!(visit_file, syn::File, "file");
    visit_node!(visit_local, syn::Local, "local");
    visit_node!(visit_field_value, syn::FieldValue, "field initializer");
    visit_node!(visit_arm, syn::Arm, "match arm");
    visit_node!(visit_variant, syn::Variant, "variant");

    fn visit_expr(&mut self, expression: &'ast syn::Expr) {
        self.within(None, "expression", expression, |this| {
            if let syn::Expr::Verbatim(tokens) = expression {
                this.inspect_tokens(tokens.clone());
            }
            visit::visit_expr(this, expression);
        });
    }

    fn visit_item(&mut self, item: &'ast syn::Item) {
        if let syn::Item::Mod(module) = item
            && module.ident == "tests"
            && matches!(module.vis, syn::Visibility::Inherited)
            && module.content.is_some()
            && module
                .attrs
                .iter()
                .all(|attr| path_is(attr.path(), "doc") || normalized(&attr.meta) == "cfg (test)")
            && exact_test_gate(&module.attrs)
        {
            return;
        }
        let label = match item {
            syn::Item::Mod(item) => item.ident.to_string(),
            syn::Item::Struct(item) => format!("struct {}", item.ident),
            syn::Item::Enum(item) => format!("enum {}", item.ident),
            syn::Item::Fn(item) => format!("fn {}", item.sig.ident),
            syn::Item::Impl(item) => match &item.trait_ {
                Some((_, path, _)) => format!(
                    "impl {} for {}",
                    normalized(path),
                    normalized(&item.self_ty)
                ),
                None => format!("impl {}", normalized(&item.self_ty)),
            },
            syn::Item::Trait(item) => format!("trait {}", item.ident),
            syn::Item::Type(item) => format!("type {}", item.ident),
            syn::Item::Const(item) => format!("const {}", item.ident),
            syn::Item::Static(item) => format!("static {}", item.ident),
            syn::Item::Union(item) => format!("union {}", item.ident),
            syn::Item::Macro(item) => format!(
                "macro {}",
                item.ident
                    .as_ref()
                    .map_or_else(|| normalized(&item.mac.path), ToString::to_string)
            ),
            _ => "item".into(),
        };
        self.within(Some(label), "item", item, |this| {
            if let syn::Item::Verbatim(tokens) = item {
                this.inspect_tokens(tokens.clone());
            }
            visit::visit_item(this, item);
        });
    }

    fn visit_item_mod(&mut self, module: &'ast syn::ItemMod) {
        for attr in &module.attrs {
            self.visit_attribute(attr);
            if path_is(attr.path(), "path")
                || (path_is(attr.path(), "cfg_attr")
                    && has_ident(attr.meta.to_token_stream(), "path"))
            {
                self.error("module path overrides require extending the source-policy checker");
            }
        }
        if exact_test_gate(&module.attrs) {
            return;
        }
        let directory = format!("{}/{}", self.directory, module.ident);
        if let Some((_, items)) = &module.content {
            let old = std::mem::replace(&mut self.directory, directory);
            for item in items {
                self.visit_item(item);
            }
            self.directory = old;
        } else {
            self.modules.push(Module {
                candidates: [format!("{directory}.rs"), format!("{directory}/mod.rs")],
                directory,
                owner: self.owner.clone(),
            });
        }
    }

    fn visit_impl_item(&mut self, item: &'ast syn::ImplItem) {
        let label = match item {
            syn::ImplItem::Fn(item) => format!("fn {}", item.sig.ident),
            syn::ImplItem::Const(item) => format!("const {}", item.ident),
            syn::ImplItem::Type(item) => format!("type {}", item.ident),
            _ => "impl item".into(),
        };
        self.within(Some(label), "impl item", item, |this| {
            visit::visit_impl_item(this, item)
        });
    }

    fn visit_trait_item(&mut self, item: &'ast syn::TraitItem) {
        let label = match item {
            syn::TraitItem::Fn(item) => format!("fn {}", item.sig.ident),
            syn::TraitItem::Const(item) => format!("const {}", item.ident),
            syn::TraitItem::Type(item) => format!("type {}", item.ident),
            _ => "trait item".into(),
        };
        self.within(Some(label), "trait item", item, |this| {
            visit::visit_trait_item(this, item)
        });
    }

    fn visit_field(&mut self, field: &'ast syn::Field) {
        let label = format!(
            "field {}",
            field
                .ident
                .as_ref()
                .map_or_else(|| "unnamed".into(), ToString::to_string)
        );
        self.within(Some(label), "field", field, |this| {
            visit::visit_field(this, field)
        });
    }

    fn visit_attribute(&mut self, attr: &'ast syn::Attribute) {
        if (path_is(attr.path(), "cfg") || path_is(attr.path(), "cfg_attr"))
            && has_ident(attr.meta.to_token_stream(), "test")
        {
            self.record(normalized(&attr.meta), Some(attr));
        }
        // Attribute tokens are handled above; do not mistake documentation
        // examples or attribute arguments for executable macro invocations.
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let name = mac
            .path
            .segments
            .last()
            .map(|segment| segment.ident.unraw());
        if name.as_ref().is_some_and(|name| name == "include") {
            self.error("opaque include! requires extending the source-policy checker");
        }
        if name.as_ref().is_some_and(|name| name == "cfg") {
            if has_dollar(mac.tokens.clone()) {
                self.error("opaque configuration arguments require review");
            }
            if has_ident(mac.tokens.clone(), "test") {
                self.record(normalized(mac), None);
            }
        }
        // Macros are not expanded by syn. Detect conditional attributes and cfg!
        // even inside macro definitions/invocations. Dynamic cfg arguments fail
        // closed, since an argument could later expand to `test`.
        self.inspect_tokens(mac.tokens.clone());
    }
}

/// Scan the library module graph, including inactive production cfg branches.
/// Test-only module declarations still produce sites before their bodies are skipped.
fn collect(sources: &BTreeMap<String, String>) -> Result<Vec<Site>, String> {
    let mut pending = vec![("src/lib.rs".to_owned(), "src".to_owned(), Vec::new())];
    let mut sites = Vec::new();
    while let Some((file, directory, owner)) = pending.pop() {
        let source = sources
            .get(&file)
            .ok_or_else(|| format!("missing source {file}"))?;
        let ast = syn::parse_file(source).map_err(|error| format!("{file}: {error}"))?;
        let mut scanner = Scanner {
            file: &file,
            owner,
            directory,
            node: None,
            sites: Vec::new(),
            modules: Vec::new(),
            errors: Vec::new(),
        };
        scanner.visit_file(&ast);
        if !scanner.errors.is_empty() {
            return Err(scanner.errors.join("\n"));
        }
        sites.extend(scanner.sites);
        for module in scanner.modules {
            let candidates: Vec<_> = module
                .candidates
                .into_iter()
                .filter(|file| sources.contains_key(file))
                .collect();
            if candidates.len() != 1 {
                return Err(format!(
                    "expected one source for {}, found {candidates:?}",
                    module.owner.join("::")
                ));
            }
            pending.push((
                candidates.into_iter().next().unwrap(),
                module.directory,
                module.owner,
            ));
        }
    }
    Ok(sites)
}

fn check(sites: Vec<Site>, approved: &[Approved]) -> Result<(), String> {
    let mut remaining = Vec::new();
    for entry in approved {
        if entry.rationale.trim().is_empty() {
            return Err(format!(
                "missing rationale for {}: {}",
                entry.file, entry.owner
            ));
        }
        remaining.push(Site {
            file: entry.file.into(),
            owner: entry.owner.into(),
            kind: entry.kind,
            condition: normalized(
                entry
                    .condition
                    .parse::<TokenStream>()
                    .map_err(|error| error.to_string())?,
            ),
            code: approved_code(entry.kind, entry.code).map_err(|error| {
                format!("invalid approval {}: {}: {error}", entry.file, entry.owner)
            })?,
        });
    }
    let mut errors = Vec::new();
    for site in sites {
        if let Some(index) = remaining.iter().position(|entry| entry == &site) {
            remaining.remove(index);
        } else {
            errors.push(format!(
                "unapproved test-dependent syntax: {}: {} ({})\n  condition: {}\n  code: {}",
                site.file, site.owner, site.kind, site.condition, site.code
            ));
        }
    }
    for site in remaining {
        errors.push(format!(
            "stale allowlist entry: {}: {} ({})",
            site.file, site.owner, site.kind
        ));
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.join("\n"))
    }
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

#[cfg(test)]
mod tests {
    use super::*;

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
            sites.iter().any(|site| site.file == "src/outer/leaf/mod.rs"
                && site.owner == "outer::leaf::fn answer")
        );
        assert!(
            sites.iter().any(|site| site.file == "src/inline/child.rs"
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
}
