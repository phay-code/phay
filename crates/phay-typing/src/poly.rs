//! Create and use generic types, and replace type variables with other types.
//!
//! A [`Polytype`] describes a generic type. For example, a function type
//! `T -> T` can be generic over `T`: each use chooses an input type and uses
//! that same type for the output. Only the outermost type can introduce generic
//! parameters; this restriction is called **rank-1 polymorphism**.
//!
//! # Working with generic types
//!
//! - [`TypeContext::generalize`] turns type variables into generic parameters.
//!   It considers variables your [`TypeVar::is_free`] implementation marks free,
//!   except those you explicitly keep unchanged, such as variables belonging
//!   to an outer scope.
//! - [`TypeContext::instantiate`] replaces generic parameters with new, unique
//!   variables, so separate uses can choose their types independently.
//! - [`TypeContext::instantiate_at`] supplies specific type arguments in the
//!   order listed by [`Polytype::quantified`]. For a type generic over `T`,
//!   supplying your integer type to `T -> T` gives an integer-to-integer function.
//!
//! [`TypeContext::free_vars`] lists the variables marked free in a type.
//! It can include variables that occur in the stored expression without
//! affecting which values the type describes. Use
//! [`TypeContext::meaningful_vars`] when that distinction matters.
//!
//! # Replacing variables
//!
//! A [`Substitution`] maps variables to replacement types. Apply it with
//! [`TypeContext::substitute`] to replace occurrences throughout a type,
//! including inside pairs, functions, records, and reference arguments. Replacement
//! applies regardless of [`TypeVar::is_free`], leaving unmapped variables unchanged.
//!
//! Replacements are simultaneous: with `A -> B` and `B -> A`, substitution
//! swaps the variables rather than following either replacement again. To
//! apply one substitution and then another, use [`TypeContext::compose`].

use crate::bdd::Bdd;
use crate::types::{
    ArrowAtom, BasicAtom, Dnfs, ProductAtom, RecordAtom, TypeConfig, TypeContext, TypeVar,
};
use std::collections::{HashMap, HashSet};
use std::fmt;

/// Replacements for type variables, applied with [`TypeContext::substitute`].
///
/// Bindings apply simultaneously: replacing `A` with `B` does not then apply
/// a binding for `B` to that replacement. Variables without bindings stay
/// unchanged, regardless of [`TypeVar::is_free`].
pub struct Substitution<T: TypeConfig> {
    /// Unique variable keys in insertion order. Rebinding changes the value in
    /// place. Linear lookup avoids requiring consumer variables to implement Hash.
    /// Replacements are full types in the applying context, never per-kind maps.
    bindings: Vec<(T::Var, Dnfs)>,
}

impl<T: TypeConfig> Default for Substitution<T> {
    fn default() -> Self {
        Substitution::new()
    }
}

impl<T: TypeConfig> Substitution<T> {
    /// Creates a substitution that leaves every variable unchanged.
    pub fn new() -> Self {
        Substitution {
            bindings: Vec::new(),
        }
    }

    /// Sets the replacement for `var`, overwriting any previous binding for it.
    ///
    /// This does not apply other bindings to `replacement`. To apply two
    /// substitutions in sequence, use [`TypeContext::compose`].
    pub fn bind(&mut self, var: T::Var, replacement: Dnfs) {
        for slot in &mut self.bindings {
            if slot.0 == var {
                slot.1 = replacement;
                return;
            }
        }
        self.bindings.push((var, replacement));
    }

    /// Returns each bound variable and its replacement type.
    ///
    /// Each variable appears at most once. Order does not affect substitution;
    /// variables absent from the slice remain unchanged.
    pub fn bindings(&self) -> &[(T::Var, Dnfs)] {
        &self.bindings
    }

    /// Copies the replacement handle without interpreting it or following other
    /// bindings. The rewriter must insert this result verbatim for simultaneous
    /// substitution, including self-referential and mutually referring bindings.
    fn lookup(&self, var: &T::Var) -> Option<Dnfs> {
        self.bindings
            .iter()
            .find(|(v, _)| v == var)
            .map(|(_, d)| *d)
    }
}

/// A generic type whose parameters can be replaced independently at each use.
///
/// Create one with [`TypeContext::generalize`]. Then use
/// [`TypeContext::instantiate`] for new variables or
/// [`TypeContext::instantiate_at`] for specific type arguments.
///
/// Generic parameters apply to the whole type; nested components cannot
/// introduce their own generic parameters. This is **rank-1 polymorphism**.
/// The body and its instances belong to the context that created this value.
pub struct Polytype<T: TypeConfig> {
    /// Distinct variables selected by generalization in free-variable encounter
    /// order. Their identities and is_free flags are unchanged by quantification.
    quantified: Vec<T::Var>,
    /// Original context-local type. Quantification is metadata, not a rewrite
    /// of the body's variable atoms or an additional binder inside the BDDs.
    body: Dnfs,
}

impl<T: TypeConfig> Clone for Polytype<T> {
    fn clone(&self) -> Self {
        Polytype {
            quantified: self.quantified.clone(),
            body: self.body,
        }
    }
}

impl<T: TypeConfig> fmt::Debug for Polytype<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Polytype")
            .field("quantified", &self.quantified)
            .field("body", &self.body)
            .finish()
    }
}

impl<T: TypeConfig> Polytype<T> {
    /// Returns the generic parameters in the order expected by
    /// [`TypeContext::instantiate_at`].
    pub fn quantified(&self) -> &[T::Var] {
        &self.quantified
    }
}

impl<T: TypeConfig> TypeContext<T> {
    /// Replaces variables throughout `t` using the bindings in `sigma`.
    ///
    /// Replacement includes pair components, function inputs and outputs, record
    /// field values, and reference arguments. It does not unfold references or
    /// change definition bodies. Every variable with a binding is replaced, regardless of
    /// [`TypeVar::is_free`]; other variables stay unchanged.
    ///
    /// Bindings apply simultaneously, not repeatedly to their own results.
    /// For example, bindings `A -> B` and `B -> A` swap the two variables.
    /// Use [`Self::compose`] for sequential application.
    ///
    /// `t` and all replacements must belong to this context. The operation can
    /// allocate type storage and change the stored representation even when
    /// the result is equivalent to the input. It generates no variables or
    /// definition identifiers.
    ///
    /// ```
    /// use phay_typing::poly::Substitution;
    /// use phay_typing::types::{TypeConfig, TypeContext};
    ///
    /// fn swap<T: TypeConfig>(ctx: &mut TypeContext<T>, a: T::Var, b: T::Var) {
    ///     let alpha = ctx.var(a.clone());
    ///     let beta = ctx.var(b.clone());
    ///     let pair = ctx.product(&alpha, &beta); // A x B
    ///     let mut sigma = Substitution::new();
    ///     sigma.bind(a, beta);
    ///     sigma.bind(b, alpha);
    ///     let swapped = ctx.substitute(&sigma, &pair);
    ///     let expected = ctx.product(&beta, &alpha); // B x A, not A x A
    ///     assert!(ctx.is_equivalent(&swapped, &expected));
    /// }
    /// ```
    pub fn substitute(&mut self, sigma: &Substitution<T>, t: &Dnfs) -> Dnfs {
        let mut memo = SubstMemo::default();
        let basics = self.rewrite_basics(&mut memo, Some(sigma), t.basics);
        let products = self.rewrite_products(&mut memo, Some(sigma), t.products);
        let arrows = self.rewrite_arrows(&mut memo, Some(sigma), t.arrows);
        let records = self.rewrite_records(&mut memo, Some(sigma), t.records);
        Dnfs {
            basics,
            products,
            arrows,
            records,
        }
    }

    /// Combines two substitutions so the result applies `first`, then `second`.
    ///
    /// For example, `first` mapping `A -> B` and `second` mapping `B -> Int`
    /// produce bindings `A -> Int` and `B -> Int`. This differs from putting
    /// both original bindings into one simultaneous substitution.
    ///
    /// Replacements in both inputs must belong to this context. Neither input
    /// is changed. The result may allocate type storage but generates no names.
    pub fn compose(
        &mut self,
        first: &Substitution<T>,
        second: &Substitution<T>,
    ) -> Substitution<T> {
        let mut composed = Substitution::new();
        for (var, replacement) in &first.bindings {
            let substituted = self.substitute(second, replacement);
            composed.bind(var.clone(), substituted);
        }
        for (var, replacement) in &second.bindings {
            if first.lookup(var).is_none() {
                composed.bind(var.clone(), *replacement);
            }
        }
        composed
    }

    /// Makes a generic type from the free variables of `t` not in `keep_free`.
    ///
    /// Use `keep_free` for variables belonging to an outer scope that must
    /// retain their identity across uses. An empty slice makes every free
    /// variable a generic parameter. Variables not marked free by
    /// [`TypeVar::is_free`] never become parameters.
    ///
    /// Parameters follow [`Self::free_vars`]'s order, including variables that
    /// occur without affecting the type's meaning. The body is unchanged;
    /// this neither generates names nor allocates type storage. `t` must belong
    /// to this context.
    pub fn generalize(&self, t: &Dnfs, keep_free: &[T::Var]) -> Polytype<T> {
        let free = self.free_vars(t);
        let quantified: Vec<T::Var> = free
            .into_iter()
            .filter(|var| !keep_free.contains(var))
            .collect();
        Polytype {
            quantified,
            body: *t,
        }
    }

    /// Creates an instance of `p` using a new variable for each generic parameter.
    ///
    /// All occurrences of one parameter receive the same variable. Separate
    /// calls use different variables so their instances can be constrained
    /// independently. Variables that are not generic parameters stay unchanged.
    ///
    /// New variables come from the configured [`VarSource`](crate::types::VarSource),
    /// which must keep them distinct from every variable in use. Their
    /// [`TypeVar::is_free`] status is determined by that source, not this method.
    /// `p` must come from this context. Type storage may be allocated; no
    /// definition identifiers are generated.
    pub fn instantiate(&mut self, p: &Polytype<T>) -> Dnfs {
        let mut sigma = Substitution::new();
        for var in &p.quantified {
            let fresh = self.fresh_var();
            let fresh_type = self.var(fresh);
            sigma.bind(var.clone(), fresh_type);
        }
        self.substitute(&sigma, &p.body)
    }

    /// Creates an instance of `p` with the supplied type arguments.
    ///
    /// Argument `args[i]` replaces parameter `p.quantified()[i]` everywhere in
    /// the body. Other variables stay unchanged. Replacements apply
    /// simultaneously, including when arguments contain parameter variables.
    /// `p` and every argument must belong to this context. Type storage may be
    /// allocated, but no new variables or definition identifiers are generated.
    ///
    /// ```
    /// use phay_typing::types::{Dnfs, TypeConfig, TypeContext, TypeVar};
    ///
    /// fn specialize<T: TypeConfig>(ctx: &mut TypeContext<T>, parameter: T::Var, arg: Dnfs) {
    ///     assert!(parameter.is_free()); // Only free variables become generic parameters.
    ///     let alpha = ctx.var(parameter);
    ///     let identity = ctx.arrow(&alpha, &alpha); // A -> A
    ///     let generic = ctx.generalize(&identity, &[]); // Generic over A.
    ///     let instance = ctx.instantiate_at(&generic, &[arg]);
    ///     let expected = ctx.arrow(&arg, &arg); // Supplied type -> same supplied type.
    ///     assert!(ctx.is_equivalent(&instance, &expected));
    /// }
    /// ```
    ///
    /// # Panics
    ///
    /// Panics if `args.len()` does not equal the number of quantified
    /// variables.
    pub fn instantiate_at(&mut self, p: &Polytype<T>, args: &[Dnfs]) -> Dnfs {
        assert_eq!(
            p.quantified.len(),
            args.len(),
            "instantiate_at: args must match quantified"
        );
        let mut sigma = Substitution::new();
        for (var, arg) in p.quantified.iter().zip(args) {
            sigma.bind(var.clone(), *arg);
        }
        self.substitute(&sigma, &p.body)
    }

    /// Lists variables occurring in `t` that [`TypeVar::is_free`] marks free.
    ///
    /// Each variable appears once, in first-encounter order in the stored
    /// expression. This includes pair components, function inputs and outputs,
    /// record field values, and reference arguments, but not definition bodies.
    ///
    /// A listed variable may not affect which values the type describes; use
    /// [`Self::meaningful_vars`] to exclude those variables. This method does
    /// no semantic checks, unfolds no references, and allocates no type storage.
    /// `t` must belong to this context.
    pub fn free_vars(&self, t: &Dnfs) -> Vec<T::Var> {
        self.all_vars(t)
            .into_iter()
            .filter(TypeVar::is_free)
            .collect()
    }

    /// Collects distinct syntactic variables, including those marked non-free.
    ///
    /// Visit basic, product, arrow, then record fields; within each node visit
    /// its atom and nested components/arguments before high, lazy, and low children.
    /// First encounters determine the order used by generalization and query
    /// registries. Do not silently sort or filter this traversal.
    ///
    /// Reference arguments expose all dependencies because definition bodies
    /// cannot capture undeclared variables. No unfolding, semantic checking,
    /// source calls, or BDD allocation is needed. Handles must belong here.
    pub(crate) fn all_vars(&self, t: &Dnfs) -> Vec<T::Var> {
        let mut vars = Vec::new();
        let mut visited = Visited::default();
        self.collect_basics_vars(t.basics, &mut vars, &mut visited);
        self.collect_products_vars(t.products, &mut vars, &mut visited);
        self.collect_arrows_vars(t.arrows, &mut vars, &mut visited);
        self.collect_records_vars(t.records, &mut vars, &mut visited);
        vars
    }

    /// Rebuilds a basic field for substitution or one-step reference unfolding.
    ///
    /// `Some(sigma)` replaces variable atoms with the replacement's basic field
    /// and substitutes reference arguments without opening definitions. `None`
    /// resolves reference atoms but leaves variables unchanged and does not
    /// rewrite the supplied reference arguments before insertion.
    /// Newly inserted replacements/bodies are not recursively rewritten here.
    ///
    /// Reassemble `(atom & high) | lazy | (~atom & low)` with Boolean operations:
    /// a rewritten atom may be a compound condition or have a new interned order.
    /// Reusing the old node layout would violate BDD ordering. `memo` belongs to
    /// this context and one fixed mode/substitution; all input handles belong here.
    fn rewrite_basics(
        &mut self,
        memo: &mut SubstMemo,
        sigma: Option<&Substitution<T>>,
        f: Bdd,
    ) -> Bdd {
        if f.is_terminal() {
            return f;
        }
        if let Some(&result) = memo.basics.get(&f) {
            return result;
        }
        let atom = self.basics.node_atom(f).clone();
        let atom_type = match &atom {
            BasicAtom::Basic(_) => self.basics.atom(atom.clone()),
            BasicAtom::Var(v) => match sigma.and_then(|sigma| sigma.lookup(v)) {
                Some(replacement) => replacement.basics,
                None => self.basics.atom(atom.clone()),
            },
            BasicAtom::Ref(def, args) => match sigma {
                Some(sigma) => {
                    let args = args
                        .iter()
                        .map(|arg| self.rewrite_dnfs(memo, Some(sigma), *arg))
                        .collect();
                    self.basics.atom(BasicAtom::Ref(def.clone(), args))
                }
                None => self.resolve_reference(def, args).basics,
            },
        };
        let high = self.rewrite_basics(memo, sigma, self.basics.high(f));
        let lazy = self.rewrite_basics(memo, sigma, self.basics.lazy(f));
        let low = self.rewrite_basics(memo, sigma, self.basics.low(f));
        let in_atom = self.basics.intersect(atom_type, high);
        let not_atom = self.basics.not(atom_type);
        let out_atom = self.basics.intersect(not_atom, low);
        let with_lazy = self.basics.union(in_atom, lazy);
        let result = self.basics.union(with_lazy, out_atom);
        memo.basics.insert(f, result);
        result
    }

    /// Rebuilds a product field using [`Self::rewrite_basics`]'s mode and memo rules.
    ///
    /// Substitution rewrites both full-type components of each product atom;
    /// unfolding leaves those components untouched. Descending into them in the
    /// latter mode would eagerly expand recursive definitions. Reassembly must
    /// restore atom order after component or reference-argument changes.
    fn rewrite_products(
        &mut self,
        memo: &mut SubstMemo,
        sigma: Option<&Substitution<T>>,
        f: Bdd,
    ) -> Bdd {
        if f.is_terminal() {
            return f;
        }
        if let Some(&result) = memo.products.get(&f) {
            return result;
        }
        let atom = self.products.node_atom(f).clone();
        let atom_type = match &atom {
            ProductAtom::Var(v) => match sigma.and_then(|sigma| sigma.lookup(v)) {
                Some(replacement) => replacement.products,
                None => self.products.atom(atom.clone()),
            },
            ProductAtom::Product(x, y) => match sigma {
                Some(_) => {
                    let sx = self.rewrite_dnfs(memo, sigma, *x);
                    let sy = self.rewrite_dnfs(memo, sigma, *y);
                    self.products.atom(ProductAtom::Product(sx, sy))
                }
                None => self.products.atom(atom.clone()),
            },
            ProductAtom::Ref(def, args) => match sigma {
                Some(sigma) => {
                    let args = args
                        .iter()
                        .map(|arg| self.rewrite_dnfs(memo, Some(sigma), *arg))
                        .collect();
                    self.products.atom(ProductAtom::Ref(def.clone(), args))
                }
                None => self.resolve_reference(def, args).products,
            },
        };
        let high = self.rewrite_products(memo, sigma, self.products.high(f));
        let lazy = self.rewrite_products(memo, sigma, self.products.lazy(f));
        let low = self.rewrite_products(memo, sigma, self.products.low(f));
        let in_atom = self.products.intersect(atom_type, high);
        let not_atom = self.products.not(atom_type);
        let out_atom = self.products.intersect(not_atom, low);
        let with_lazy = self.products.union(in_atom, lazy);
        let result = self.products.union(with_lazy, out_atom);
        memo.products.insert(f, result);
        result
    }

    /// Rebuilds an arrow field using [`Self::rewrite_basics`]'s mode and memo rules.
    ///
    /// Substitute both domain and codomain as full types, without a special
    /// variance rule: Boolean reconstruction retains every literal's polarity.
    /// In unfolding mode leave components untouched so recursive descent stays
    /// under the caller's control. Rewritten atom order must be restored.
    fn rewrite_arrows(
        &mut self,
        memo: &mut SubstMemo,
        sigma: Option<&Substitution<T>>,
        f: Bdd,
    ) -> Bdd {
        if f.is_terminal() {
            return f;
        }
        if let Some(&result) = memo.arrows.get(&f) {
            return result;
        }
        let atom = self.arrows.node_atom(f).clone();
        let atom_type = match &atom {
            ArrowAtom::Var(v) => match sigma.and_then(|sigma| sigma.lookup(v)) {
                Some(replacement) => replacement.arrows,
                None => self.arrows.atom(atom.clone()),
            },
            ArrowAtom::Arrow(x, y) => match sigma {
                Some(_) => {
                    let sx = self.rewrite_dnfs(memo, sigma, *x);
                    let sy = self.rewrite_dnfs(memo, sigma, *y);
                    self.arrows.atom(ArrowAtom::Arrow(sx, sy))
                }
                None => self.arrows.atom(atom.clone()),
            },
            ArrowAtom::Ref(def, args) => match sigma {
                Some(sigma) => {
                    let args = args
                        .iter()
                        .map(|arg| self.rewrite_dnfs(memo, Some(sigma), *arg))
                        .collect();
                    self.arrows.atom(ArrowAtom::Ref(def.clone(), args))
                }
                None => self.resolve_reference(def, args).arrows,
            },
        };
        let high = self.rewrite_arrows(memo, sigma, self.arrows.high(f));
        let lazy = self.rewrite_arrows(memo, sigma, self.arrows.lazy(f));
        let low = self.rewrite_arrows(memo, sigma, self.arrows.low(f));
        let in_atom = self.arrows.intersect(atom_type, high);
        let not_atom = self.arrows.not(atom_type);
        let out_atom = self.arrows.intersect(not_atom, low);
        let with_lazy = self.arrows.union(in_atom, lazy);
        let result = self.arrows.union(with_lazy, out_atom);
        memo.arrows.insert(f, result);
        result
    }

    /// Rewrites record values or reference arguments with one shared substitution.
    /// Unfolding opens only outer references, never field values. Label IDs,
    /// their order, presence flags, and openness remain unchanged. Rebuilding
    /// through Boolean operations restores atom order after values change.
    fn rewrite_records(
        &mut self,
        memo: &mut SubstMemo,
        sigma: Option<&Substitution<T>>,
        f: Bdd,
    ) -> Bdd {
        if f.is_terminal() {
            return f;
        }
        if let Some(&result) = memo.records.get(&f) {
            return result;
        }
        let atom = self.records.node_atom(f).clone();
        let atom_type = match atom {
            RecordAtom::Var(var) => match sigma.and_then(|s| s.lookup(&var)) {
                Some(replacement) => replacement.records,
                None => self.records.atom(RecordAtom::Var(var)),
            },
            RecordAtom::Record(mut record) => {
                if sigma.is_some() {
                    for (_, field) in &mut record.fields {
                        field.value_type = self.rewrite_dnfs(memo, sigma, field.value_type);
                    }
                }
                self.records.atom(RecordAtom::Record(record))
            }
            RecordAtom::Ref(def, args) => match sigma {
                Some(_) => {
                    let args = args
                        .into_iter()
                        .map(|arg| self.rewrite_dnfs(memo, sigma, arg))
                        .collect();
                    self.records.atom(RecordAtom::Ref(def, args))
                }
                None => self.resolve_reference(&def, &args).records,
            },
        };
        let high = self.rewrite_records(memo, sigma, self.records.high(f));
        let lazy = self.rewrite_records(memo, sigma, self.records.lazy(f));
        let low = self.rewrite_records(memo, sigma, self.records.low(f));
        let result = self.records.rebuild_node(atom_type, high, lazy, low);
        memo.records.insert(f, result);
        result
    }

    /// Rewrites a full component or reference argument with the same mode and
    /// per-kind memo as its parent. Keep one substitution across all fields:
    /// a consumer variable denotes a full type, not four independent variables.
    fn rewrite_dnfs(
        &mut self,
        memo: &mut SubstMemo,
        sigma: Option<&Substitution<T>>,
        d: Dnfs,
    ) -> Dnfs {
        let basics = self.rewrite_basics(memo, sigma, d.basics);
        let products = self.rewrite_products(memo, sigma, d.products);
        let arrows = self.rewrite_arrows(memo, sigma, d.arrows);
        let records = self.rewrite_records(memo, sigma, d.records);
        Dnfs {
            basics,
            products,
            arrows,
            records,
        }
    }

    /// Instantiates one registered body without recursively unfolding its result.
    ///
    /// Arguments and body belong to this context. Use a separate substitution
    /// session for the formal-to-actual mapping; the outer unfolding memo cannot
    /// be reused for a different mode or parameter mapping. Definition closure
    /// ensures that no implicit environment or binder renaming is required.
    ///
    /// # Panics
    ///
    /// Panics if `def` has no definition or `args` does not match its arity.
    fn resolve_reference(&mut self, def: &T::DefId, args: &[Dnfs]) -> Dnfs {
        let (params, body) = self
            .definition(def)
            .expect("reference to an undefined definition");
        assert_eq!(
            args.len(),
            params.len(),
            "reference argument count differs from the definition's arity"
        );
        let mut sigma = Substitution::new();
        for (param, arg) in params.iter().zip(args) {
            sigma.bind(param.clone(), *arg);
        }
        self.substitute(&sigma, &body)
    }

    /// Appends this basic field's first variable encounters to `vars`.
    /// Visit reference arguments but not definition bodies, using the caller's
    /// shared per-kind visited sets for all nested full types and BDD branches.
    fn collect_basics_vars(&self, f: Bdd, vars: &mut Vec<T::Var>, visited: &mut Visited) {
        if f.is_terminal() || !visited.basics.insert(f) {
            return;
        }
        match self.basics.node_atom(f) {
            BasicAtom::Var(v) => push_new(vars, v),
            BasicAtom::Ref(_, args) => {
                for arg in args {
                    self.collect_dnfs_vars(arg, vars, visited);
                }
            }
            _ => {}
        }
        self.collect_basics_vars(self.basics.high(f), vars, visited);
        self.collect_basics_vars(self.basics.lazy(f), vars, visited);
        self.collect_basics_vars(self.basics.low(f), vars, visited);
    }

    /// Collects product-field variables, visiting first then second component
    /// before the node's high/lazy/low children. Sharing `visited` with component
    /// traversal avoids repeated work without changing first-encounter order.
    fn collect_products_vars(&self, f: Bdd, vars: &mut Vec<T::Var>, visited: &mut Visited) {
        if f.is_terminal() || !visited.products.insert(f) {
            return;
        }
        match self.products.node_atom(f) {
            ProductAtom::Var(v) => push_new(vars, v),
            ProductAtom::Product(x, y) => {
                self.collect_dnfs_vars(x, vars, visited);
                self.collect_dnfs_vars(y, vars, visited);
            }
            ProductAtom::Ref(_, args) => {
                for arg in args {
                    self.collect_dnfs_vars(arg, vars, visited);
                }
            }
        }
        self.collect_products_vars(self.products.high(f), vars, visited);
        self.collect_products_vars(self.products.lazy(f), vars, visited);
        self.collect_products_vars(self.products.low(f), vars, visited);
    }

    /// Collects arrow-field variables, visiting domain then codomain before
    /// high/lazy/low children. Both components and reference arguments are full
    /// types; free status and variance do not filter syntactic dependencies.
    fn collect_arrows_vars(&self, f: Bdd, vars: &mut Vec<T::Var>, visited: &mut Visited) {
        if f.is_terminal() || !visited.arrows.insert(f) {
            return;
        }
        match self.arrows.node_atom(f) {
            ArrowAtom::Var(v) => push_new(vars, v),
            ArrowAtom::Arrow(x, y) => {
                self.collect_dnfs_vars(x, vars, visited);
                self.collect_dnfs_vars(y, vars, visited);
            }
            ArrowAtom::Ref(_, args) => {
                for arg in args {
                    self.collect_dnfs_vars(arg, vars, visited);
                }
            }
        }
        self.collect_arrows_vars(self.arrows.high(f), vars, visited);
        self.collect_arrows_vars(self.arrows.lazy(f), vars, visited);
        self.collect_arrows_vars(self.arrows.low(f), vars, visited);
    }

    /// Visits field values in canonical internal-label order, then BDD branches.
    /// Reference arguments are syntactic dependencies; bodies stay unopened.
    fn collect_records_vars(&self, f: Bdd, vars: &mut Vec<T::Var>, visited: &mut Visited) {
        if f.is_terminal() || !visited.records.insert(f) {
            return;
        }
        match self.records.node_atom(f) {
            RecordAtom::Var(var) => push_new(vars, var),
            RecordAtom::Record(record) => {
                for (_, field) in &record.fields {
                    self.collect_dnfs_vars(&field.value_type, vars, visited);
                }
            }
            RecordAtom::Ref(_, args) => {
                for arg in args {
                    self.collect_dnfs_vars(arg, vars, visited);
                }
            }
        }
        self.collect_records_vars(self.records.high(f), vars, visited);
        self.collect_records_vars(self.records.lazy(f), vars, visited);
        self.collect_records_vars(self.records.low(f), vars, visited);
    }

    /// Continues one ordered collection through a nested full type. Do not reset
    /// visited sets or the output vector at a constructor/argument boundary.
    fn collect_dnfs_vars(&self, d: &Dnfs, vars: &mut Vec<T::Var>, visited: &mut Visited) {
        self.collect_basics_vars(d.basics, vars, visited);
        self.collect_products_vars(d.products, vars, visited);
        self.collect_arrows_vars(d.arrows, vars, visited);
        self.collect_records_vars(d.records, vars, visited);
    }
}

impl<T: TypeConfig> TypeContext<T> {
    /// Replaces each top-level reference atom with one instantiated body.
    ///
    /// The no-reference fast path preserves the exact input handles and avoids
    /// Boolean rebuilding. Otherwise use a fresh unfolding-mode memo across all
    /// fields. Insert bodies without unfolding their newly exposed references;
    /// callers repeat this operation for alias chains.
    ///
    /// References inside constructors or reference arguments are not opened by
    /// the outer traversal. Keeping constructor descent separate lets emptiness
    /// checking establish guarded ancestor scopes before visiting components.
    /// Input and reached bodies belong to this context; reached references must
    /// resolve with the correct arity. This helper does not validate recursion.
    pub(crate) fn unfold_references(&mut self, t: &Dnfs) -> Dnfs {
        if !self.has_top_level_references(t) {
            return *t;
        }
        let mut memo = SubstMemo::default();
        let basics = self.rewrite_basics(&mut memo, None, t.basics);
        let products = self.rewrite_products(&mut memo, None, t.products);
        let arrows = self.rewrite_arrows(&mut memo, None, t.arrows);
        let records = self.rewrite_records(&mut memo, None, t.records);
        Dnfs {
            basics,
            products,
            arrows,
            records,
        }
    }

    /// Detects references in the outer BDDs without inspecting nested type syntax.
    ///
    /// Scan every branch, including lazy unions, but not constructor components
    /// or reference arguments. This is the stopping test for alias unfolding,
    /// not a claim that the full type is reference-free. No bodies are resolved
    /// and no nodes are allocated; `t` must belong to this context.
    pub(crate) fn has_top_level_references(&self, t: &Dnfs) -> bool {
        let mut visited = Visited::default();
        self.basics_have_references(t.basics, &mut visited)
            || self.products_have_references(t.products, &mut visited)
            || self.arrows_have_references(t.arrows, &mut visited)
            || self.records_have_references(t.records, &mut visited)
    }

    /// Searches only this basic BDD's atoms and branches. A visited shared node
    /// needs no second scan; its reference status is independent of path guards.
    fn basics_have_references(&self, f: Bdd, visited: &mut Visited) -> bool {
        if f.is_terminal() || !visited.basics.insert(f) {
            return false;
        }
        matches!(self.basics.node_atom(f), BasicAtom::Ref(_, _))
            || self.basics_have_references(self.basics.high(f), visited)
            || self.basics_have_references(self.basics.lazy(f), visited)
            || self.basics_have_references(self.basics.low(f), visited)
    }

    /// Searches product BDD atoms and branches, deliberately skipping pair
    /// components so a nested reference does not trigger outer unfolding.
    fn products_have_references(&self, f: Bdd, visited: &mut Visited) -> bool {
        if f.is_terminal() || !visited.products.insert(f) {
            return false;
        }
        matches!(self.products.node_atom(f), ProductAtom::Ref(_, _))
            || self.products_have_references(self.products.high(f), visited)
            || self.products_have_references(self.products.lazy(f), visited)
            || self.products_have_references(self.products.low(f), visited)
    }

    /// Searches arrow BDD atoms and branches, deliberately skipping domains
    /// and codomains until the semantic checker descends into those components.
    fn arrows_have_references(&self, f: Bdd, visited: &mut Visited) -> bool {
        if f.is_terminal() || !visited.arrows.insert(f) {
            return false;
        }
        matches!(self.arrows.node_atom(f), ArrowAtom::Ref(_, _))
            || self.arrows_have_references(self.arrows.high(f), visited)
            || self.arrows_have_references(self.arrows.lazy(f), visited)
            || self.arrows_have_references(self.arrows.low(f), visited)
    }

    /// Searches outer record atoms only; references in values are guarded by
    /// their constructor and must not trigger recursive outer unfolding.
    fn records_have_references(&self, f: Bdd, visited: &mut Visited) -> bool {
        if f.is_terminal() || !visited.records.insert(f) {
            return false;
        }
        matches!(self.records.node_atom(f), RecordAtom::Ref(_, _))
            || self.records_have_references(self.records.high(f), visited)
            || self.records_have_references(self.records.lazy(f), visited)
            || self.records_have_references(self.records.low(f), visited)
    }
}

/// Appends a consumer variable only on its first encounter, preserving order
/// without adding Hash or Ord requirements to the variable representation.
fn push_new<V: Clone + Eq>(vars: &mut Vec<V>, var: &V) {
    if !vars.contains(var) {
        vars.push(var.clone());
    }
}

/// Rewritten handles for one context and one fixed substitution or unfolding pass.
/// Kind-local node indexes can coincide, so never merge these tables. Reusing
/// them after changing the mode, bindings, or definitions would return stale types.
#[derive(Default)]
struct SubstMemo {
    basics: HashMap<Bdd, Bdd>,
    products: HashMap<Bdd, Bdd>,
    arrows: HashMap<Bdd, Bdd>,
    records: HashMap<Bdd, Bdd>,
}

/// Nodes already scanned during one variable collection or reference-presence
/// query. Separate sets prevent equal indexes from different kind arenas from
/// suppressing visits. Traversal is syntactic and never enters definition bodies.
#[derive(Default)]
struct Visited {
    basics: HashSet<Bdd>,
    products: HashSet<Bdd>,
    arrows: HashSet<Bdd>,
    records: HashSet<Bdd>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::{
        Basic, Ctx, Var, arb_expr, assert_semantically_equal, assert_structurally_equal,
    };
    use crate::types::{FieldType, RecordOpenness};
    use proptest::prelude::*;

    #[test]
    fn record_substitution_is_simultaneous_and_restores_atom_order() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let beta = ctx.var(Var::Free(1));
        let int = ctx.basic(Basic::Int);
        // Intern the replacement constructor first, so rewriting changes order.
        let expected_a = ctx.record([("x", FieldType::required(beta))], RecordOpenness::Open);
        let a = ctx.record([("x", FieldType::required(alpha))], RecordOpenness::Open);
        let b = ctx.record([("y", FieldType::optional(beta))], RecordOpenness::Closed);
        let c = ctx.record([("z", ctx.absent_field())], RecordOpenness::Closed);
        let not_b = ctx.not(&b);
        let high = ctx.intersect(&a, &b);
        let lazy = ctx.union(&high, &c);
        let low = ctx.diff(&not_b, &a);
        let original = ctx.union(&lazy, &low);
        let mut sigma = Substitution::new();
        sigma.bind(Var::Free(0), beta);
        sigma.bind(Var::Free(1), int);
        let actual = ctx.substitute(&sigma, &original);
        let expected_b = ctx.record([("y", FieldType::optional(int))], RecordOpenness::Closed);
        let not_b = ctx.not(&expected_b);
        let high = ctx.intersect(&expected_a, &expected_b);
        let lazy = ctx.union(&high, &c);
        let low = ctx.diff(&not_b, &expected_a);
        let expected = ctx.union(&lazy, &low);
        assert_structurally_equal(&mut ctx, &actual, &expected);
        assert_eq!(ctx.free_vars(&actual), vec![Var::Free(1)]);
        let mut replacement = Substitution::new();
        replacement.bind(Var::Free(0), c);
        assert_eq!(ctx.substitute(&replacement, &alpha), c);
    }

    #[test]
    fn record_values_and_reference_arguments_are_collected_without_unfolding() {
        let mut ctx = Ctx::new_test();
        let free = ctx.var(Var::Free(3));
        let bound = ctx.var(Var::Bound(7));
        let unknown = ctx.new_def_id();
        let reference = ctx.reference(unknown, vec![bound, free]);
        let a = ctx.record([("a", FieldType::required(free))], RecordOpenness::Closed);
        let b = ctx.record(
            [("b", FieldType::optional(reference))],
            RecordOpenness::Open,
        );
        let negative = ctx.not(&b);
        let both = ctx.union(&a, &negative);
        let before = crate::testing::type_node_count(&ctx);
        assert_eq!(ctx.all_vars(&both), vec![Var::Free(3), Var::Bound(7)]);
        assert_eq!(ctx.free_vars(&both), vec![Var::Free(3)]);
        assert_eq!(crate::testing::type_node_count(&ctx), before);
        let poly = ctx.generalize(&both, &[]);
        assert_eq!(poly.quantified(), &[Var::Free(3)]);
        let int = ctx.basic(Basic::Int);
        let actual = ctx.instantiate_at(&poly, &[int]);
        let mut sigma = Substitution::new();
        sigma.bind(Var::Free(3), int);
        let expected = ctx.substitute(&sigma, &both);
        assert_structurally_equal(&mut ctx, &actual, &expected);
    }

    #[test]
    fn record_unfolding_substitutes_arguments_but_stops_at_field_guards() {
        let mut ctx = Ctx::new_test();
        let parameter = Var::Bound(0);
        let p = ctx.var(parameter.clone());
        let def = ctx.new_def_id();
        let recursive = ctx.reference(def.clone(), vec![p]);
        let body = ctx.record(
            [
                ("value", FieldType::required(p)),
                ("next", FieldType::optional(recursive)),
            ],
            RecordOpenness::Closed,
        );
        ctx.define(def.clone(), vec![parameter], body);
        let int = ctx.basic(Basic::Int);
        let instance = ctx.reference(def.clone(), vec![int]);
        let expected = ctx.record(
            [
                ("value", FieldType::required(int)),
                ("next", FieldType::optional(instance)),
            ],
            RecordOpenness::Closed,
        );
        let actual = ctx.unfold_references(&instance);
        assert_eq!(actual, expected);
        assert!(!ctx.has_top_level_references(&actual));
        assert_eq!(ctx.unfold_references(&actual), actual);
        assert_eq!(ctx.definition(&def), Some((vec![Var::Bound(0)], body)));
        let alias = ctx.new_def_id();
        ctx.define(alias.clone(), vec![], instance);
        let alias = ctx.reference(alias, vec![]);
        let once = ctx.unfold_references(&alias);
        assert!(ctx.has_top_level_references(&once));
        assert_eq!(ctx.unfold_references(&once), expected);
        // A record used as an argument is rewritten, not semantically inspected.
        let unknown = ctx.new_def_id();
        let argument = ctx.reference(unknown, vec![body]);
        let mut sigma = Substitution::new();
        sigma.bind(Var::Bound(0), int);
        let actual = ctx.substitute(&sigma, &argument);
        assert!(ctx.all_vars(&actual).is_empty());
    }

    #[test]
    fn record_only_references_are_detected_and_unfolded() {
        let mut ctx = Ctx::new_test();
        let parameter = Var::Bound(0);
        let p = ctx.var(parameter.clone());
        let def = ctx.new_def_id();
        ctx.define(def.clone(), vec![parameter], p);
        let record = ctx.record([], RecordOpenness::Closed);
        let reference = ctx.reference(def, vec![record]);
        let record_only = Dnfs {
            records: reference.records,
            ..ctx.bottom()
        };
        assert!(ctx.has_top_level_references(&record_only));
        assert_eq!(ctx.unfold_references(&record_only), record);
    }

    #[test]
    #[should_panic(expected = "reference to an undefined definition")]
    fn undefined_record_only_references_are_rejected_on_unfolding() {
        let mut ctx = Ctx::new_test();
        let def = ctx.new_def_id();
        let reference = ctx.reference(def, vec![]);
        let record_only = Dnfs {
            records: reference.records,
            ..ctx.bottom()
        };
        ctx.unfold_references(&record_only);
    }

    #[test]
    #[should_panic(expected = "reference argument count differs from the definition's arity")]
    fn wrong_arity_record_only_references_are_rejected_on_unfolding() {
        let mut ctx = Ctx::new_test();
        let def = ctx.new_def_id();
        let reference = ctx.reference(def.clone(), vec![]);
        ctx.define(def, vec![Var::Bound(0)], ctx.bottom());
        let record_only = Dnfs {
            records: reference.records,
            ..ctx.bottom()
        };
        ctx.unfold_references(&record_only);
    }

    #[test]
    fn identity_substitution_returns_the_same_type() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);
        let t = ctx.union(&alpha, &int);
        let sigma = Substitution::new();
        let s = ctx.substitute(&sigma, &t);
        assert_structurally_equal(&mut ctx, &s, &t);
    }

    #[test]
    fn substituting_a_variable_by_a_basic() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);
        let mut sigma = Substitution::new();
        sigma.bind(Var::Free(0), int);
        let s = ctx.substitute(&sigma, &alpha);
        let expected = ctx.basic(Basic::Int);
        assert_structurally_equal(&mut ctx, &s, &expected);
    }

    #[test]
    fn substitution_collapses_repeated_unions() {
        // (α ∪ Int)[α := Int] collapses to Int.
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);
        let either = ctx.union(&alpha, &int);
        let mut sigma = Substitution::new();
        sigma.bind(Var::Free(0), int);
        let s = ctx.substitute(&sigma, &either);
        assert_structurally_equal(&mut ctx, &s, &int);
    }

    #[test]
    fn substituting_into_product_components() {
        // (α, Int)[α := Int] = (Int, Int).
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);
        let pair = ctx.product(&alpha, &int);
        let mut sigma = Substitution::new();
        sigma.bind(Var::Free(0), int);
        let s = ctx.substitute(&sigma, &pair);
        let expected = ctx.product(&int, &int);
        assert_structurally_equal(&mut ctx, &s, &expected);
    }

    #[test]
    fn replacements_land_in_their_own_field() {
        // With σ = [α := (Int, Int)], σ(α) is the product type.
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);
        let prod = ctx.product(&int, &int);
        let mut sigma = Substitution::new();
        sigma.bind(Var::Free(0), prod);
        let s = ctx.substitute(&sigma, &alpha);
        assert_structurally_equal(&mut ctx, &s, &prod);
    }

    #[test]
    fn unbound_variables_stay() {
        let mut ctx = Ctx::new_test();
        let alpha0 = ctx.var(Var::Free(0));
        let alpha1 = ctx.var(Var::Free(1));
        let int = ctx.basic(Basic::Int);
        let mut sigma = Substitution::new();
        sigma.bind(Var::Free(1), int);
        let s0 = ctx.substitute(&sigma, &alpha0);
        assert_structurally_equal(&mut ctx, &s0, &alpha0);
        let s1 = ctx.substitute(&sigma, &alpha1);
        let expected = ctx.basic(Basic::Int);
        assert_structurally_equal(&mut ctx, &s1, &expected);
    }

    #[test]
    fn substitution_is_simultaneous() {
        // Simultaneous substitution does not apply σ again to its result.
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);
        let replacement = ctx.union(&alpha, &int);
        let mut sigma = Substitution::new();
        sigma.bind(Var::Free(0), replacement);
        let s = ctx.substitute(&sigma, &alpha);
        assert_structurally_equal(&mut ctx, &s, &replacement);
    }

    #[test]
    fn free_vars_of_constructed_types() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let alpha = ctx.var(Var::Free(3));
        assert!(ctx.free_vars(&int).is_empty());
        assert_eq!(ctx.free_vars(&alpha), vec![Var::Free(3)]);
        let twice = ctx.union(&alpha, &alpha);
        assert_eq!(ctx.free_vars(&twice), vec![Var::Free(3)]);
        let pair = ctx.product(&alpha, &int);
        let nested = ctx.product(&pair, &alpha);
        assert_eq!(ctx.free_vars(&nested), vec![Var::Free(3)]);
    }

    #[test]
    fn free_vars_skip_bound_variables() {
        let mut ctx = Ctx::new_test();
        let bound = ctx.var(Var::Bound(0));
        assert!(ctx.free_vars(&bound).is_empty());
        let free = ctx.var(Var::Free(1));
        // The free variable occurs in the union's lazy branch.
        let t = ctx.union(&bound, &free);
        assert_eq!(ctx.free_vars(&t), vec![Var::Free(1)]);
    }

    #[test]
    fn free_vars_skip_bound_variables_inside_constructors() {
        let mut ctx = Ctx::new_test();
        let bound = ctx.var(Var::Bound(0));
        let free = ctx.var(Var::Free(1));
        let pair = ctx.product(&bound, &free);
        assert_eq!(ctx.free_vars(&pair), vec![Var::Free(1)]);
    }

    #[test]
    fn generalize_skips_bound_variables() {
        let mut ctx = Ctx::new_test();
        let bound = ctx.var(Var::Bound(0));
        let free = ctx.var(Var::Free(1));
        let t = ctx.union(&bound, &free);
        let p = ctx.generalize(&t, &[]);
        assert_eq!(p.quantified(), &[Var::Free(1)]);
    }

    #[test]
    fn composing_with_empty_changes_nothing() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);
        let mut sigma = Substitution::new();
        sigma.bind(Var::Free(0), int);
        let empty = Substitution::new();
        let after = ctx.compose(&sigma, &empty);
        let before = ctx.compose(&empty, &sigma);
        let sa = ctx.substitute(&after, &alpha);
        let sb = ctx.substitute(&before, &alpha);
        assert_structurally_equal(&mut ctx, &sa, &sb);
        assert_structurally_equal(&mut ctx, &sa, &int);
    }

    #[test]
    fn composition_chains_substitutions() {
        // [α := β] followed by [β := Int] maps α to Int.
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let beta = ctx.var(Var::Free(1));
        let int = ctx.basic(Basic::Int);
        let mut first = Substitution::new();
        first.bind(Var::Free(0), beta);
        let mut second = Substitution::new();
        second.bind(Var::Free(1), int);
        let composed = ctx.compose(&first, &second);
        let s = ctx.substitute(&composed, &alpha);
        assert_structurally_equal(&mut ctx, &s, &int);
    }

    #[test]
    fn composition_respects_application_order() {
        // [α := Int] followed by [α := Str] maps α to Int because the first
        // replacement contains no α.
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);
        let string = ctx.basic(Basic::Str);
        let mut first = Substitution::new();
        first.bind(Var::Free(0), int);
        let mut second = Substitution::new();
        second.bind(Var::Free(0), string);
        let composed = ctx.compose(&first, &second);
        let s = ctx.substitute(&composed, &alpha);
        assert_structurally_equal(&mut ctx, &s, &int);
    }

    #[test]
    fn generalize_quantifies_free_variables() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);
        let t = ctx.union(&alpha, &int);
        let p = ctx.generalize(&t, &[]);
        assert_eq!(p.quantified().len(), 1);
        assert_eq!(p.quantified()[0], Var::Free(0));
        let p2 = ctx.generalize(&t, &[Var::Free(0)]);
        assert!(p2.quantified().is_empty());
        let s2 = ctx.instantiate(&p2);
        assert_structurally_equal(&mut ctx, &s2, &t);
    }

    #[test]
    fn instantiate_of_generalize_is_identity_on_closed_types() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let string = ctx.basic(Basic::Str);
        let pair = ctx.product(&int, &string);
        let p = ctx.generalize(&pair, &[]);
        assert!(p.quantified().is_empty());
        let s = ctx.instantiate(&p);
        assert_structurally_equal(&mut ctx, &s, &pair);
    }

    #[test]
    fn instantiate_renames_to_fresh_variables() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let p = ctx.generalize(&alpha, &[]);
        let s = ctx.instantiate(&p);
        let free = ctx.free_vars(&s);
        assert_eq!(free.len(), 1);
        assert_ne!(free[0], Var::Free(0));
    }

    #[test]
    fn instantiate_at_the_identity_function() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);
        let identity = ctx.arrow(&alpha, &alpha);
        let p = ctx.generalize(&identity, &[]);
        let s = ctx.instantiate_at(&p, &[int]);
        let expected = ctx.arrow(&int, &int);
        assert_structurally_equal(&mut ctx, &s, &expected);
    }

    #[test]
    fn instantiate_at_pairs() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);
        let string = ctx.basic(Basic::Str);
        let pair = ctx.product(&alpha, &int);
        let p = ctx.generalize(&pair, &[]);
        let s = ctx.instantiate_at(&p, &[string]);
        let expected = ctx.product(&string, &int);
        assert_structurally_equal(&mut ctx, &s, &expected);
    }

    #[test]
    fn instantiate_at_two_variables() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let beta = ctx.var(Var::Free(1));
        let int = ctx.basic(Basic::Int);
        let string = ctx.basic(Basic::Str);
        let pair = ctx.product(&alpha, &beta);
        let p = ctx.generalize(&pair, &[]);
        assert_eq!(p.quantified().len(), 2);
        let s = ctx.instantiate_at(&p, &[int, string]);
        let expected = ctx.product(&int, &string);
        assert_structurally_equal(&mut ctx, &s, &expected);
    }

    #[should_panic]
    #[test]
    fn instantiate_at_with_wrong_arity_panics() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let t = ctx.product(&alpha, &alpha);
        let p = ctx.generalize(&t, &[]);
        let _ = ctx.instantiate_at(&p, &[]);
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1024))]

        #[test]
        fn substitution_distributes_over_union(
            t in arb_expr(3),
            s in arb_expr(3),
            r in arb_expr(2),
        ) {
            let mut ctx = Ctx::new_test();
            let t = t.eval(&mut ctx);
            let s = s.eval(&mut ctx);
            let r = r.eval(&mut ctx);
            let mut sigma = Substitution::new();
            sigma.bind(Var::Free(0), r);
            let together = ctx.union(&t, &s);
            let subst_together = ctx.substitute(&sigma, &together);
            let subst_t = ctx.substitute(&sigma, &t);
            let subst_s = ctx.substitute(&sigma, &s);
            let rebuilt = ctx.union(&subst_t, &subst_s);
            assert_semantically_equal(&mut ctx, &subst_together, &rebuilt);
        }

        #[test]
        fn substitution_distributes_over_intersection(
            t in arb_expr(3),
            s in arb_expr(3),
            r in arb_expr(2),
        ) {
            let mut ctx = Ctx::new_test();
            let t = t.eval(&mut ctx);
            let s = s.eval(&mut ctx);
            let r = r.eval(&mut ctx);
            let mut sigma = Substitution::new();
            sigma.bind(Var::Free(0), r);
            let together = ctx.intersect(&t, &s);
            let subst_together = ctx.substitute(&sigma, &together);
            let subst_t = ctx.substitute(&sigma, &t);
            let subst_s = ctx.substitute(&sigma, &s);
            let rebuilt = ctx.intersect(&subst_t, &subst_s);
            assert_semantically_equal(&mut ctx, &subst_together, &rebuilt);
        }

        #[test]
        fn substitution_commutes_with_complement(t in arb_expr(3), r in arb_expr(2)) {
            let mut ctx = Ctx::new_test();
            let t = t.eval(&mut ctx);
            let r = r.eval(&mut ctx);
            let mut sigma = Substitution::new();
            sigma.bind(Var::Free(0), r);
            let not_t = ctx.not(&t);
            let subst_not_t = ctx.substitute(&sigma, &not_t);
            let subst_t = ctx.substitute(&sigma, &t);
            let not_subst_t = ctx.not(&subst_t);
            assert_semantically_equal(&mut ctx, &subst_not_t, &not_subst_t);
        }

        #[test]
        fn composition_agrees_with_sequential_application(
            t in arb_expr(3),
            ra in arb_expr(2),
            rb in arb_expr(2),
            rc in arb_expr(2),
            rd in arb_expr(2),
        ) {
            let mut ctx = Ctx::new_test();
            let t = t.eval(&mut ctx);
            let ra = ra.eval(&mut ctx);
            let rb = rb.eval(&mut ctx);
            let rc = rc.eval(&mut ctx);
            let rd = rd.eval(&mut ctx);
            // Both substitutions bind Var::Free(2).
            let mut first = Substitution::new();
            first.bind(Var::Free(0), ra);
            first.bind(Var::Free(2), rb);
            let mut second = Substitution::new();
            second.bind(Var::Free(1), rc);
            second.bind(Var::Free(2), rd);
            let sequential = ctx.substitute(&first, &t);
            let sequential = ctx.substitute(&second, &sequential);
            let composed = ctx.compose(&first, &second);
            let via_composition = ctx.substitute(&composed, &t);
            assert_semantically_equal(&mut ctx, &sequential, &via_composition);
        }

        #[test]
        fn generalizing_then_instantiating_preserves_meaningful_variables(t in arb_expr(3)) {
            let mut ctx = Ctx::new_test();
            let t = t.eval(&mut ctx);
            let original = ctx.free_vars(&t);
            let meaningful = ctx.meaningful_vars(&t);
            let p = ctx.generalize(&t, &[]);
            // Instantiate at the original variables so that the variable names
            // before and after coincide and the sets can be compared directly.
            let args: Vec<Dnfs> = original.iter().map(|v| ctx.var(v.clone())).collect();
            let s = ctx.instantiate_at(&p, &args);
            let result = ctx.free_vars(&s);
            let result_meaningful = ctx.meaningful_vars(&s);

            // No variable is invented.
            for var in &result {
                prop_assert!(original.contains(var));
            }
            // Every meaningful variable of `t` is present in the result.
            for var in &meaningful {
                prop_assert!(result.contains(var));
            }
            // The meaningful variables are exactly preserved.
            prop_assert_eq!(result_meaningful.len(), meaningful.len());
            for var in &meaningful {
                prop_assert!(result_meaningful.contains(var));
            }
            // Variables outside `meaningful` may or may not survive; the BDD
            // rebuild can drop them, so we do not require their absence.
        }

        #[test]
        fn instantiate_at_the_original_variables_reproduces_the_type(t in arb_expr(3)) {
            let mut ctx = Ctx::new_test();
            let t = t.eval(&mut ctx);
            let original = ctx.free_vars(&t);
            let p = ctx.generalize(&t, &[]);
            let args: Vec<Dnfs> = original.iter().map(|v| ctx.var(v.clone())).collect();
            let s = ctx.instantiate_at(&p, &args);
            assert_semantically_equal(&mut ctx, &s, &t);
        }
    }
}
