//! Remove redundant parts of a type without changing which values it describes.
//!
//! Use [`TypeContext::simplify`] after constructing or transforming a type.
//! For example, a pair with an empty component cannot contain any values, so
//! it can be removed from a union. Simplification also handles redundancies
//! inside pair components, function input/output types, record fields, and
//! reference arguments.
//! It preserves the meaning of type variables rather than assigning them types.
//!
//! Simplification is optional: type construction and constraint solving do not
//! invoke it automatically. To simplify replacements in a returned constraint
//! solution, use
//! [`TallySolution::simplify_replacements`](crate::tally::TallySolution::simplify_replacements).
//!
//! # Limits
//!
//! The result is not guaranteed to be the smallest possible expression, and
//! equivalent inputs need not produce identical stored representations. A later
//! call may find further reductions. Use [`TypeContext::is_equivalent`] to
//! compare the meanings of types, not equality of their handles.
//!
//! # Example
//!
//! Adding an impossible pair to a type does not add any values:
//!
//! ```
//! use phay_typing::types::{TypeConfig, TypeContext};
//!
//! fn remove_impossible_pair<T: TypeConfig>(ctx: &mut TypeContext<T>) {
//!     let a = ctx.fresh_var();
//!     let alpha = ctx.var(a);
//!     let impossible = ctx.product(&alpha, &ctx.bottom()); // alpha x empty
//!     let original = ctx.union(&alpha, &impossible); // alpha | (alpha x empty)
//!     let simplified = ctx.simplify(&original);
//!     // Result: only alpha remains; the impossible pair contributes no values.
//!     assert!(ctx.is_equivalent(&simplified, &alpha));
//! }
//! ```

use crate::bdd::Bdd;
use crate::types::{
    ArrowAtom, BasicAtom, Dnfs, ProductAtom, RecordAtom, RecordOpenness, TypeConfig, TypeContext,
};
use std::collections::HashMap;

/// Selects a kind-local arena and keeps equal BDD indexes in different arenas
/// distinct in memo keys. Component types span all four kinds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Kind {
    Basic,
    Product,
    Arrow,
    Record,
}

impl Kind {
    /// Embeds `field` in a full type with bottom in the other kinds. Semantic
    /// comparisons must retain this restriction, especially for kind-local top.
    fn wrap<T: TypeConfig>(self, context: &TypeContext<T>, field: Bdd) -> Dnfs {
        let mut ty = context.bottom();
        match self {
            Self::Basic => ty.basics = field,
            Self::Product => ty.products = field,
            Self::Arrow => ty.arrows = field,
            Self::Record => ty.records = field,
        }
        ty
    }

    /// Reads high/lazy/low children in their reconstruction order. `field` must
    /// be a nonterminal in this kind's arena; no Boolean expansion is needed.
    fn children<T: TypeConfig>(self, context: &TypeContext<T>, field: Bdd) -> [Bdd; 3] {
        match self {
            Self::Basic => [
                context.basics.high(field),
                context.basics.lazy(field),
                context.basics.low(field),
            ],
            Self::Product => [
                context.products.high(field),
                context.products.lazy(field),
                context.products.low(field),
            ],
            Self::Arrow => [
                context.arrows.high(field),
                context.arrows.lazy(field),
                context.arrows.low(field),
            ],
            Self::Record => [
                context.records.high(field),
                context.records.lazy(field),
                context.records.low(field),
            ],
        }
    }

    /// Reassembles a node with a rewritten condition and children in this arena.
    /// `atom` may be a terminal; component changes may also change atom order.
    /// Delegate to the BDD rebuilder rather than assuming the old layout is valid.
    fn rebuild<T: TypeConfig>(
        self,
        context: &mut TypeContext<T>,
        atom: Bdd,
        children: [Bdd; 3],
    ) -> Bdd {
        let [high, lazy, low] = children;
        match self {
            Self::Basic => context.basics.rebuild_node(atom, high, lazy, low),
            Self::Product => context.products.rebuild_node(atom, high, lazy, low),
            Self::Arrow => context.arrows.rebuild_node(atom, high, lazy, low),
            Self::Record => context.records.rebuild_node(atom, high, lazy, low),
        }
    }

    /// Complements a rewritten condition within this kind, not the full universe.
    fn negate<T: TypeConfig>(self, context: &mut TypeContext<T>, atom: Bdd) -> Bdd {
        match self {
            Self::Basic => context.basics.not(atom),
            Self::Product => context.products.not(atom),
            Self::Arrow => context.arrows.not(atom),
            Self::Record => context.records.not(atom),
        }
    }

    /// Returns the atom's stored full-type components for cost accounting.
    /// `field` must be nonterminal. Include reference arguments but never bodies:
    /// following definitions would both change the score and revisit recursion.
    fn components<T: TypeConfig>(self, context: &TypeContext<T>, field: Bdd) -> Vec<Dnfs> {
        match self {
            Self::Basic => match context.basics.node_atom(field) {
                BasicAtom::Ref(_, args) => args.clone(),
                _ => Vec::new(),
            },
            Self::Product => match context.products.node_atom(field) {
                ProductAtom::Product(a, b) => vec![*a, *b],
                ProductAtom::Ref(_, args) => args.clone(),
                _ => Vec::new(),
            },
            Self::Arrow => match context.arrows.node_atom(field) {
                ArrowAtom::Arrow(a, b) => vec![*a, *b],
                ArrowAtom::Ref(_, args) => args.clone(),
                _ => Vec::new(),
            },
            Self::Record => match context.records.node_atom(field) {
                RecordAtom::Record(record) => record
                    .fields
                    .iter()
                    .map(|(_, field)| field.value_type)
                    .collect(),
                RecordAtom::Ref(_, args) => args.clone(),
                _ => Vec::new(),
            },
        }
    }
}

/// Owns one bottom-up simplification session, optionally spanning several roots.
///
/// All roots must use one context with fixed definitions. Share the session
/// across a solution's replacements, but discard it between public calls so
/// changed definitions cannot reuse semantic answers. Only handles are hashed.
///
/// Field results are unconditional equivalences, never facts inferred from a
/// particular incoming path. Rewriting uses stored nodes, not enumerated paths
/// or normalized BDDs. [`Self::reduce`] selects candidates using [`Self::cost`]'s
/// local ranking, not a global minimization or fixed-point search.
#[derive(Default)]
pub(crate) struct Simplifier {
    /// Original full type to its equivalent rewritten type, including components.
    types: HashMap<Dnfs, Dnfs>,
    /// Original kind-local node to its rewritten expression; sharing is preserved.
    fields: HashMap<(Kind, Bdd), Bdd>,
    /// Completed directional containment checks of whole guarded expressions.
    containment: HashMap<(Kind, Bdd, Bdd), bool>,
    /// Structural ranking of existing expressions, independent of semantic paths.
    costs: HashMap<(Kind, Bdd), usize>,
}

impl<T: TypeConfig> TypeContext<T> {
    /// Returns an equivalent type with redundant parts removed where possible.
    ///
    /// For example, a pair with an empty component becomes the empty type.
    /// Simplification also applies inside pairs, function types, record fields,
    /// and reference arguments. Variables retain their meaning, regardless of
    /// whether they are marked free. References may disappear when redundant,
    /// but definition bodies are neither inlined into the result nor changed.
    ///
    /// Call this explicitly when a smaller representation is useful; constructors
    /// and tallying do not call it automatically. It does not guarantee the
    /// smallest possible type or a representation suitable for handle-based
    /// equality. Another call may simplify the result further.
    ///
    /// The input must belong to this context and meet [`Self::is_subtype`]'s
    /// recursive-input and termination requirements. There is no work or time
    /// limit. Simplification can allocate substantial type storage and generate
    /// internal variables for subtype checks, even when the result is small.
    /// It introduces no new variables in the result, generates no definition
    /// identifiers, and leaves registered definitions unchanged.
    ///
    /// # Panics
    ///
    /// Panics if a reference reached during a semantic check is undefined or
    /// has the wrong number of arguments.
    ///
    /// ```
    /// use phay_typing::types::{Dnfs, TypeConfig, TypeContext};
    ///
    /// fn discard_empty_pair<T: TypeConfig>(ctx: &mut TypeContext<T>, element: Dnfs) {
    ///     let pair = ctx.product(&element, &ctx.bottom()); // element x bottom
    ///     // No pair can have a second component from the empty type.
    ///     assert_eq!(ctx.simplify(&pair), ctx.bottom());
    /// }
    /// ```
    pub fn simplify(&mut self, ty: &Dnfs) -> Dnfs {
        Simplifier::default().simplify(self, ty)
    }
}

impl Simplifier {
    /// Simplifies one full root using this session's existing component/field work.
    /// Context and definitions must match every earlier root. The returned type
    /// is equivalent for all variable assignments; no fresh variables enter it.
    pub(crate) fn simplify<T: TypeConfig>(
        &mut self,
        context: &mut TypeContext<T>,
        ty: &Dnfs,
    ) -> Dnfs {
        if let Some(&result) = self.types.get(ty) {
            return result;
        }
        let result = Dnfs {
            basics: self.field(context, Kind::Basic, ty.basics),
            products: self.field(context, Kind::Product, ty.products),
            arrows: self.field(context, Kind::Arrow, ty.arrows),
            records: self.field(context, Kind::Record, ty.records),
        };
        self.types.insert(*ty, result);
        result
    }

    /// Simplifies an original node's condition and children, then reduces the
    /// rebuilt expression. Memoize by original handle, not by a path assumption.
    /// Newly created candidates are not recursively simplified in this pass.
    fn field<T: TypeConfig>(
        &mut self,
        context: &mut TypeContext<T>,
        kind: Kind,
        field: Bdd,
    ) -> Bdd {
        if field.is_terminal() {
            return field;
        }
        if let Some(&result) = self.fields.get(&(kind, field)) {
            return result;
        }
        let original_children = kind.children(context, field);
        let atom = self.atom(context, kind, field);
        let bottom = context.basics.bottom();
        let top = context.basics.top();
        // Terminals have the same handles in every kind arena. A rewritten
        // terminal condition kills one guarded branch; do not visit references
        // there merely to rebuild an expression that can no longer use them.
        let [high, lazy, low] = original_children;
        let children = [
            if atom == bottom {
                bottom
            } else {
                self.field(context, kind, high)
            },
            self.field(context, kind, lazy),
            if atom == top {
                bottom
            } else {
                self.field(context, kind, low)
            },
        ];
        let rebuilt = kind.rebuild(context, atom, children);
        let result = self.reduce(context, kind, rebuilt, atom, children);
        self.fields.insert((kind, field), result);
        result
    }

    /// Rewrites the root atom's components, returning a positive atom or terminal.
    ///
    /// `field` is nonterminal in `kind`. Empty pair components give bottom;
    /// top x top gives product-local top; an empty arrow domain gives arrow-local
    /// top. Short-circuit these cases before visiting dead components. Do not
    /// collapse A -> top or A -> bottom: the former retains its domain requirement,
    /// and the latter can contain diverging functions.
    ///
    /// Required empty record fields give bottom; optional empty fields mean
    /// absence. Omit only fields equal to the constructor's default. An empty
    /// open constructor gives record-local top, not global top. Never derive
    /// positive operation forms here: their widening is not equivalence.
    ///
    /// Reference arguments are simplified, but bodies are never entered by this
    /// traversal. Semantic reduction may still unfold them through subtyping.
    fn atom<T: TypeConfig>(&mut self, context: &mut TypeContext<T>, kind: Kind, field: Bdd) -> Bdd {
        let bottom = context.bottom();
        let top = context.top();
        match kind {
            Kind::Basic => {
                let atom = context.basics.node_atom(field).clone();
                let atom = match atom {
                    BasicAtom::Ref(id, args) => BasicAtom::Ref(id, self.arguments(context, &args)),
                    atom => atom,
                };
                context.basics.atom(atom)
            }
            Kind::Record => {
                let atom = context.records.node_atom(field).clone();
                let atom =
                    match atom {
                        RecordAtom::Record(mut record) => {
                            // A syntactically empty required field kills the entire
                            // constructor, even if an earlier field is undefined.
                            if record.fields.iter().any(|(_, field)| {
                                !field.allows_absence && field.value_type == bottom
                            }) {
                                return bottom.records;
                            }
                            for (_, field) in &mut record.fields {
                                field.value_type = self.simplify(context, &field.value_type);
                                if !field.allows_absence && field.value_type == bottom {
                                    return bottom.records;
                                }
                            }
                            let open = record.openness == RecordOpenness::Open;
                            let default_value = if open { top } else { bottom };
                            record.fields.retain(|(_, field)| {
                                !field.allows_absence || field.value_type != default_value
                            });
                            if open && record.fields.is_empty() {
                                return top.records;
                            }
                            RecordAtom::Record(record)
                        }
                        RecordAtom::Ref(id, args) => {
                            RecordAtom::Ref(id, self.arguments(context, &args))
                        }
                        atom => atom,
                    };
                context.records.atom(atom)
            }
            Kind::Product => {
                let atom = context.products.node_atom(field).clone();
                let atom = match atom {
                    ProductAtom::Product(a, b) => {
                        if a == bottom || b == bottom {
                            return bottom.products;
                        }
                        let a = self.simplify(context, &a);
                        if a == bottom {
                            return bottom.products;
                        }
                        let b = self.simplify(context, &b);
                        if b == bottom {
                            return bottom.products;
                        }
                        if a == top && b == top {
                            return top.products;
                        }
                        ProductAtom::Product(a, b)
                    }
                    ProductAtom::Ref(id, args) => {
                        ProductAtom::Ref(id, self.arguments(context, &args))
                    }
                    atom => atom,
                };
                context.products.atom(atom)
            }
            Kind::Arrow => {
                let atom = context.arrows.node_atom(field).clone();
                let atom = match atom {
                    ArrowAtom::Arrow(a, b) => {
                        if a == bottom {
                            return top.arrows;
                        }
                        let a = self.simplify(context, &a);
                        if a == bottom {
                            return top.arrows;
                        }
                        let b = self.simplify(context, &b);
                        ArrowAtom::Arrow(a, b)
                    }
                    ArrowAtom::Ref(id, args) => ArrowAtom::Ref(id, self.arguments(context, &args)),
                    atom => atom,
                };
                context.arrows.atom(atom)
            }
        }
    }

    /// Simplifies explicit reference dependencies in positional order without
    /// changing the referenced definition, its arity, or formal parameters.
    fn arguments<T: TypeConfig>(
        &mut self,
        context: &mut TypeContext<T>,
        args: &[Dnfs],
    ) -> Vec<Dnfs> {
        args.iter().map(|arg| self.simplify(context, arg)).collect()
    }

    /// Checks directional containment in one kind and caches the completed answer.
    /// Both expressions must include their literal guards and belong to `kind`.
    /// No incoming path assumption is allowed: results are reused at other uses
    /// of shared nodes. Embedding with bottom elsewhere makes kind top distinct
    /// from global top. Definitions must remain fixed for the session.
    fn contained<T: TypeConfig>(
        &mut self,
        context: &mut TypeContext<T>,
        kind: Kind,
        a: Bdd,
        b: Bdd,
    ) -> bool {
        if a == b || a == context.basics.bottom() || b == context.basics.top() {
            return true;
        }
        if let Some(&result) = self.containment.get(&(kind, a, b)) {
            return result;
        }
        // The public subtype checker owns a fresh query; it receives neither
        // simplifier path assumptions nor conditional proofs from another check.
        let result = context.is_subtype(&kind.wrap(context, a), &kind.wrap(context, b));
        self.containment.insert((kind, a, b), result);
        result
    }

    /// Chooses a cheaper equivalent local expression after component rewriting.
    ///
    /// `field` is the result of rebuilding `atom` with high/lazy/low `children`.
    /// First recognize empty/universal fields; otherwise try the fixed candidate
    /// list in order. Compare both containment directions against the full rebuilt
    /// field, even for an unguarded child candidate. Strictly lower cost prevents
    /// equal-score churn and keeps earlier choices on ties. This is not factoring
    /// or a fixed-point search, and a saturated score may hide useful reductions.
    fn reduce<T: TypeConfig>(
        &mut self,
        context: &mut TypeContext<T>,
        kind: Kind,
        field: Bdd,
        atom: Bdd,
        children: [Bdd; 3],
    ) -> Bdd {
        if field.is_terminal() {
            return field;
        }
        let bottom = context.basics.bottom();
        let top = context.basics.top();
        if self.contained(context, kind, field, bottom) {
            return bottom;
        }
        if self.contained(context, kind, top, field) {
            return top;
        }
        let negative = kind.negate(context, atom);
        let [high, lazy, low] = children;
        let candidates = [
            atom,
            negative,
            high,
            lazy,
            low,
            kind.rebuild(context, atom, [bottom, lazy, low]),
            kind.rebuild(context, atom, [high, bottom, low]),
            kind.rebuild(context, atom, [high, lazy, bottom]),
        ];
        let mut best = field;
        let mut best_cost = self.cost(context, kind, field);
        for candidate in candidates {
            let cost = self.cost(context, kind, candidate);
            if cost < best_cost
                && self.contained(context, kind, field, candidate)
                && self.contained(context, kind, candidate, field)
            {
                best = candidate;
                best_cost = cost;
            }
        }
        best
    }

    /// Ranks a kind-local expression by its expanded node/component count.
    ///
    /// Terminals cost zero; each node costs one plus all three child scores and
    /// all fields of every stored component/argument. Count shared occurrences
    /// repeatedly, but memoize their scores rather than expanding the DAG.
    /// Saturating addition avoids overflow; definition bodies are excluded.
    /// This score ranks local candidates, not unique nodes or total allocations.
    fn cost<T: TypeConfig>(&mut self, context: &TypeContext<T>, kind: Kind, field: Bdd) -> usize {
        if field.is_terminal() {
            return 0;
        }
        if let Some(&cost) = self.costs.get(&(kind, field)) {
            return cost;
        }
        let mut cost = 1usize;
        for child in kind.children(context, field) {
            cost = cost.saturating_add(self.cost(context, kind, child));
        }
        for component in kind.components(context, field) {
            for (kind, field) in [
                (Kind::Basic, component.basics),
                (Kind::Product, component.products),
                (Kind::Arrow, component.arrows),
                (Kind::Record, component.records),
            ] {
                cost = cost.saturating_add(self.cost(context, kind, field));
            }
        }
        self.costs.insert((kind, field), cost);
        cost
    }
}

#[cfg(test)]
mod tests;
