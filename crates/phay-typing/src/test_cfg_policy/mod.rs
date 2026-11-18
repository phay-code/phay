//! Source-level guard for reviewed differences between library and unit-test builds.
//!
//! Follow modules from `src/lib.rs` without evaluating configuration predicates.
//! Private `#[cfg(test)] mod tests;` declarations with a unique `tests.rs`
//! source, and their inline equivalents, are test code. Other test-dependent
//! syntax must match the allowlist, including its enclosing item and complete
//! gated node. Reviewed test-only module bodies are not followed.
//!
//! This checks unexpanded repository source, not generated code or dependencies.
//! Inspect macro tokens conservatively; reject opaque conditional parameters,
//! code inclusion, and module path overrides rather than silently missing them.
//! Matching syntax is a review fence, not a semantic equivalence proof.

mod allowlist;

use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use std::collections::BTreeMap;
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

/// Only a private `tests` module with a single `#[cfg(test)]` and optional
/// Rustdoc can bypass the allowlist. An external declaration must also resolve.
fn is_unit_test_module(module: &syn::ItemMod) -> bool {
    let mut attrs = module
        .attrs
        .iter()
        .filter(|attr| !path_is(attr.path(), "doc"));
    module.ident == "tests"
        && matches!(module.vis, syn::Visibility::Inherited)
        && attrs.next().is_some_and(|attr| {
            matches!(attr.style, syn::AttrStyle::Outer) && normalized(&attr.meta) == "cfg (test)"
        })
        && attrs.next().is_none()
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
    unit_tests: bool,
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
        if is_unit_test_module(module) {
            if module.content.is_none() {
                self.queue_module(module, true);
            }
            return;
        }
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
        if let Some((_, items)) = &module.content {
            let directory = format!("{}/{}", self.directory, module.ident);
            let old = std::mem::replace(&mut self.directory, directory);
            for item in items {
                self.visit_item(item);
            }
            self.directory = old;
        } else {
            self.queue_module(module, false);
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

impl Scanner<'_> {
    fn queue_module(&mut self, module: &syn::ItemMod, unit_tests: bool) {
        let directory = format!("{}/{}", self.directory, module.ident);
        self.modules.push(Module {
            candidates: [format!("{directory}.rs"), format!("{directory}/mod.rs")],
            directory,
            owner: self.owner.clone(),
            unit_tests,
        });
    }
}

/// Scan the library module graph, including inactive production cfg branches.
/// Resolve external unit test files before skipping them. Other test-only
/// module declarations still produce sites before their bodies are skipped.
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
                .iter()
                .filter(|file| sources.contains_key(*file))
                .collect();
            if candidates.len() != 1 {
                return Err(format!(
                    "expected one source for {}, found {candidates:?}",
                    module.owner.join("::")
                ));
            }
            let path = candidates[0];
            if module.unit_tests {
                if path != &module.candidates[0] {
                    return Err(format!(
                        "expected colocated unit test file {}, found {path}",
                        module.candidates[0],
                    ));
                }
            } else {
                pending.push((path.clone(), module.directory, module.owner));
            }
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

#[cfg(test)]
mod tests;
