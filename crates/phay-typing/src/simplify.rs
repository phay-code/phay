//! Remove redundant parts of a type without changing which values it describes.
//!
//! Use [`TypeContext::simplify`] after constructing or transforming a type.
//! For example, a pair with an empty component cannot contain any values, so
//! it can be removed from a union. Simplification also handles redundancies
//! inside pair components, function input/output types, record fields, and
//! reference arguments. Required empty fields make a record empty; optional
//! empty fields require absence. Fields matching the open/closed default can
//! be omitted without changing the record's meaning.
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
    /// and reference arguments. Required empty fields make records empty;
    /// optional empty fields require absence. Fields matching the open/closed
    /// default can be omitted. Variables retain their meaning, regardless of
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
    /// Record-operation approximations are not used: exclusions and variable
    /// membership retain their exact meaning under every shared assignment.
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
                                !field.may_be_absent && field.value_type == bottom
                            }) {
                                return bottom.records;
                            }
                            for (_, field) in &mut record.fields {
                                field.value_type = self.simplify(context, &field.value_type);
                                if !field.may_be_absent && field.value_type == bottom {
                                    return bottom.records;
                                }
                            }
                            let open = record.openness == RecordOpenness::Open;
                            let default_value = if open { top } else { bottom };
                            record.fields.retain(|(_, field)| {
                                !field.may_be_absent || field.value_type != default_value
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
mod tests {
    use super::*;
    use crate::testing::{Basic, Ctx, Var, arb_expr, type_node_count};
    use crate::types::FieldType;
    use proptest::prelude::*;

    #[derive(Clone, Debug, PartialEq, Eq)]
    enum Numeric {
        Int,
        Number,
        Other,
    }

    impl std::fmt::Display for Numeric {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str(match self {
                Self::Int => "Int",
                Self::Number => "Number",
                Self::Other => "Other",
            })
        }
    }

    impl crate::types::TypeBasic for Numeric {
        fn conjunction_is_empty(positive: &[&Self], negative: &[&Self]) -> bool {
            Self::containment_conjunction_is_empty(
                positive,
                negative,
                &[Self::Int, Self::Number, Self::Other],
                |a, b| a == b || matches!((a, b), (Self::Int, Self::Number)),
            )
        }
    }

    struct NumericConfig;
    impl TypeConfig for NumericConfig {
        type Label = &'static str;
        type Var = Var;
        type Basic = Numeric;
        type DefId = crate::testing::Name;
        type Vars = crate::testing::TestVars;
        type Defs = crate::testing::TestDefs;
    }

    fn check(context: &mut Ctx, original: Dnfs, expected: Dnfs) -> Dnfs {
        let result = context.simplify(&original);
        assert!(context.is_equivalent(&original, &result));
        assert_eq!(result, expected);
        result
    }

    #[test]
    #[should_panic(expected = "reference to an undefined definition")]
    fn reached_undefined_record_values_follow_the_semantic_check_contract() {
        let mut ctx = Ctx::new_test();
        let unknown = ctx.new_def_id();
        let reference = ctx.reference(unknown, vec![]);
        let record = ctx.record(
            [("x", crate::types::FieldType::optional(reference))],
            crate::types::RecordOpenness::Open,
        );
        ctx.simplify(&record);
    }

    #[test]
    #[should_panic(expected = "reference argument count differs from the definition's arity")]
    fn reached_wrong_arity_record_values_are_rejected() {
        let mut ctx = Ctx::new_test();
        let id = ctx.new_def_id();
        ctx.define(id.clone(), vec![Var::Bound(0)], ctx.top());
        let reference = ctx.reference(id, vec![]);
        let record = ctx.record(
            [("x", FieldType::optional(reference))],
            RecordOpenness::Open,
        );
        ctx.simplify(&record);
    }

    #[test]
    fn record_empty_fields_and_defaults_respect_presence_and_openness() {
        let mut ctx = Ctx::new_test();
        let bottom = ctx.bottom();
        let top = ctx.top();
        let int = ctx.basic(Basic::Int);
        let str_ = ctx.basic(Basic::Str);
        let impossible = ctx.intersect(&int, &str_);
        let empty = ctx.record([], RecordOpenness::Closed);
        let universe = Dnfs {
            records: top.records,
            ..bottom
        };
        let open = ctx.record([], RecordOpenness::Open);
        check(&mut ctx, open, universe);
        check(&mut ctx, empty, empty);
        for openness in [RecordOpenness::Open, RecordOpenness::Closed] {
            for value in [bottom, impossible] {
                let required = ctx.record([("x", FieldType::required(value))], openness);
                check(&mut ctx, required, bottom);
                let negative = ctx.not(&required);
                check(&mut ctx, negative, top);
                let optional = ctx.record([("x", FieldType::optional(value))], openness);
                let absent = ctx.record([("x", ctx.absent_field())], openness);
                let expected = if openness == RecordOpenness::Open {
                    absent
                } else {
                    empty
                };
                let result = check(&mut ctx, optional, expected);
                assert!(!ctx.is_equivalent(&result, &bottom));
            }
            let optional_top = ctx.record([("x", FieldType::optional(top))], openness);
            let expected = if openness == RecordOpenness::Open {
                universe
            } else {
                optional_top
            };
            check(&mut ctx, optional_top, expected);
            let required_top = ctx.record([("x", FieldType::required(top))], openness);
            check(&mut ctx, required_top, required_top);
            assert!(!ctx.is_equivalent(&required_top, &universe));
        }
        let excludes_record = ctx.not(&open);
        let not_universe = ctx.not(&universe);
        check(&mut ctx, excludes_record, not_universe);
        // Record-kind top is not the full default value type of an open field.
        let nested = ctx.record([("x", FieldType::optional(open))], RecordOpenness::Open);
        let expected = ctx.record([("x", FieldType::optional(universe))], RecordOpenness::Open);
        check(&mut ctx, nested, expected);
        assert!(!ctx.is_equivalent(&expected, &open));
    }

    #[test]
    fn record_fields_simplify_all_value_kinds_and_restore_atom_order() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let str_ = ctx.basic(Basic::Str);
        let impossible = ctx.intersect(&int, &str_);
        let absorbed = ctx.union(&int, &impossible);
        let pair = ctx.product(&absorbed, &int);
        let arrow = ctx.arrow(&absorbed, &pair);
        let inner = ctx.record(
            [("x", FieldType::optional(impossible))],
            RecordOpenness::Closed,
        );
        let first = ctx.union(&absorbed, &pair);
        let second = ctx.union(&arrow, &inner);
        let values = ctx.union(&first, &second);
        let old = ctx.record(
            [("value", FieldType::required(values))],
            RecordOpenness::Open,
        );
        let tag = ctx.var(Var::Bound(0));
        let guarded = ctx.intersect(&old, &tag);
        let not_tag = ctx.not(&tag);
        let expression = ctx.union(&guarded, &not_tag);
        // Intern the rewritten atom after the original node and its children.
        let pair = ctx.product(&int, &int);
        let arrow = ctx.arrow(&int, &pair);
        let inner = ctx.record([], RecordOpenness::Closed);
        let first = ctx.union(&int, &pair);
        let second = ctx.union(&arrow, &inner);
        let values = ctx.union(&first, &second);
        let expected = ctx.record(
            [("value", FieldType::required(values))],
            RecordOpenness::Open,
        );
        check(&mut ctx, old, expected);
        let result = ctx.simplify(&expression);
        assert!(ctx.is_equivalent(&expression, &result));
    }

    #[test]
    fn record_boolean_redundancy_is_reduced_without_erasing_existence() {
        for reverse in [false, true] {
            let mut ctx = Ctx::new_test();
            let int = ctx.basic(Basic::Int);
            let (narrow, wide) = if reverse {
                let wide = ctx.record([("x", FieldType::optional(int))], RecordOpenness::Open);
                (
                    ctx.record([("x", FieldType::required(int))], RecordOpenness::Closed),
                    wide,
                )
            } else {
                let narrow = ctx.record([("x", FieldType::required(int))], RecordOpenness::Closed);
                (
                    narrow,
                    ctx.record([("x", FieldType::optional(int))], RecordOpenness::Open),
                )
            };
            let union = ctx.union(&narrow, &wide);
            check(&mut ctx, union, wide);
            let intersection = ctx.intersect(&narrow, &wide);
            check(&mut ctx, intersection, narrow);
            let difference = ctx.diff(&narrow, &wide);
            let bottom = ctx.bottom();
            check(&mut ctx, difference, bottom);
            let all = ctx.record([], RecordOpenness::Open);
            let empty = ctx.record([], RecordOpenness::Closed);
            let nonempty = ctx.diff(&all, &empty);
            let result = ctx.simplify(&nonempty);
            assert!(ctx.is_equivalent(&nonempty, &result));
            assert!(!ctx.is_equivalent(&result, &all));
            assert!(!ctx.is_subtype(&empty, &result));
            let nested = ctx.record(
                [("nested", FieldType::required(nonempty))],
                RecordOpenness::Closed,
            );
            let result = ctx.simplify(&nested);
            assert!(ctx.is_equivalent(&nested, &result));
            let bad = ctx.record(
                [("nested", FieldType::required(empty))],
                RecordOpenness::Closed,
            );
            assert!(!ctx.is_subtype(&bad, &result));
        }
    }

    #[test]
    fn record_outer_and_nested_variables_keep_shared_assignments() {
        let mut ctx = Ctx::new_test();
        let a = ctx.var(Var::Free(0));
        let b = ctx.var(Var::Bound(0));
        let not_a = ctx.not(&a);
        let int = ctx.basic(Basic::Int);
        let record = ctx.record(
            [
                ("x", FieldType::required(not_a)),
                ("y", FieldType::optional(b)),
            ],
            RecordOpenness::Open,
        );
        let positive = ctx.intersect(&a, &record);
        let negative = ctx.intersect(&not_a, &record);
        let expression = ctx.union(&positive, &negative);
        let mut simplifier = Simplifier::default();
        for original in [positive, negative, expression, record] {
            let result = simplifier.simplify(&mut ctx, &original);
            assert!(ctx.is_equivalent(&original, &result));
            for replacement in [ctx.bottom(), ctx.top(), int, record] {
                let mut sigma = crate::poly::Substitution::new();
                sigma.bind(Var::Free(0), replacement);
                sigma.bind(Var::Bound(0), int);
                let before = ctx.substitute(&sigma, &original);
                let after = ctx.substitute(&sigma, &result);
                assert!(ctx.is_equivalent(&before, &after));
            }
        }
        assert!(!ctx.is_equivalent(&positive, &record));
    }

    #[test]
    fn recursive_record_arguments_simplify_without_changing_shared_definitions() {
        let mut ctx = Ctx::new_test();
        let formal = ctx.var(Var::Bound(0));
        let id = ctx.new_def_id();
        let tail = ctx.reference(id.clone(), vec![formal]);
        let body = ctx.record(
            [
                ("value", FieldType::required(formal)),
                ("next", FieldType::optional(tail)),
            ],
            RecordOpenness::Closed,
        );
        ctx.define(id.clone(), vec![Var::Bound(0)], body);
        let int = ctx.basic(Basic::Int);
        let str_ = ctx.basic(Basic::Str);
        let either = ctx.union(&int, &str_);
        let argument = ctx.intersect(&either, &int);
        let reference = ctx.reference(id.clone(), vec![argument]);
        let result = ctx.simplify(&reference);
        assert!(ctx.is_equivalent(&reference, &result));
        match ctx.records.node_atom(result.records) {
            RecordAtom::Ref(actual, args) => {
                assert_eq!(actual, &id);
                assert_eq!(args, &[int]);
            }
            _ => panic!("recursive record body must not be inlined"),
        }
        assert_eq!(ctx.definition(&id), Some((vec![Var::Bound(0)], body)));
        let empty_id = ctx.new_def_id();
        let empty_ref = ctx.reference(empty_id.clone(), vec![]);
        let empty_body = ctx.record(
            [("next", FieldType::required(empty_ref))],
            RecordOpenness::Open,
        );
        ctx.define(empty_id.clone(), vec![], empty_body);
        assert_eq!(ctx.simplify(&empty_ref), ctx.bottom());
        assert_eq!(ctx.definition(&empty_id), Some((vec![], empty_body)));
        let empty = ctx.record([], RecordOpenness::Closed);
        ctx.define(empty_id, vec![], empty);
        let result = ctx.simplify(&empty_ref);
        assert!(ctx.is_equivalent(&result, &empty));
    }

    #[test]
    fn terminals_and_unchanged_atoms_are_reused() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let free = ctx.var(Var::Free(0));
        let fixed = ctx.var(Var::Bound(0));
        for ty in [ctx.bottom(), ctx.top(), int, free, fixed] {
            assert_eq!(ctx.simplify(&ty), ty);
        }
    }

    #[test]
    fn empty_products_and_their_complements_collapse() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let str_ = ctx.basic(Basic::Str);
        let impossible = ctx.intersect(&int, &str_);
        let bottom = ctx.bottom();
        let top = ctx.top();
        check(&mut ctx, impossible, bottom);
        for (a, b) in [
            (bottom, int),
            (int, bottom),
            (impossible, int),
            (int, impossible),
        ] {
            let pair = ctx.product(&a, &b);
            check(&mut ctx, pair, bottom);
            let negative = ctx.not(&pair);
            check(&mut ctx, negative, top);
        }
    }

    #[test]
    fn kind_universes_do_not_become_global_top() {
        let mut ctx = Ctx::new_test();
        let bottom = ctx.bottom();
        let top = ctx.top();
        let int = ctx.basic(Basic::Int);
        let mut product_top = bottom;
        product_top.products = top.products;
        let pair = ctx.product(&top, &top);
        check(&mut ctx, pair, product_top);
        let mut arrow_top = bottom;
        arrow_top.arrows = top.arrows;
        for (a, b) in [(bottom, int), (bottom, top), (bottom, bottom)] {
            let arrow = ctx.arrow(&a, &b);
            check(&mut ctx, arrow, arrow_top);
        }
        let str_ = ctx.basic(Basic::Str);
        let bool_ = ctx.basic(Basic::Bool);
        let either = ctx.union(&int, &str_);
        let basics = ctx.union(&either, &bool_);
        let mut basic_top = bottom;
        basic_top.basics = top.basics;
        check(&mut ctx, basics, basic_top);
        let diverging = ctx.arrow(&top, &bottom);
        let result = ctx.simplify(&diverging);
        assert!(ctx.is_equivalent(&diverging, &result));
        assert!(!ctx.is_equivalent(&result, &bottom));
        assert!(!ctx.is_equivalent(&result, &arrow_top));
        // A top codomain does not eliminate the domain-coverage requirement.
        let constrained = ctx.arrow(&int, &top);
        let result = ctx.simplify(&constrained);
        assert!(ctx.is_equivalent(&result, &constrained));
        assert!(!ctx.is_equivalent(&result, &arrow_top));
    }

    #[test]
    fn constructor_components_are_simplified_and_new_atom_order_is_restored() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let bool_ = ctx.basic(Basic::Bool);
        let str_ = ctx.basic(Basic::Str);
        let impossible = ctx.intersect(&str_, &bool_);
        let absorbed = ctx.union(&int, &impossible);
        let old_pair = ctx.product(&absorbed, &bool_);
        let expected_pair = ctx.product(&int, &bool_);
        assert_ne!(old_pair, expected_pair);
        check(&mut ctx, old_pair, expected_pair);
        let old_arrow = ctx.arrow(&absorbed, &old_pair);
        let expected_arrow = ctx.arrow(&int, &expected_pair);
        check(&mut ctx, old_arrow, expected_arrow);
        // Replacing an early constructor atom with an already/later-interned
        // simplified atom cannot assume its stored children still follow it.
        let tag = ctx.var(Var::Bound(0));
        let early = ctx.product(&absorbed, &int);
        let expression = ctx.union(&early, &tag);
        let result = ctx.simplify(&expression);
        assert!(ctx.is_equivalent(&expression, &result));
    }

    #[test]
    fn semantic_subsumption_removes_union_and_intersection_parts() {
        for reverse in [false, true] {
            let mut ctx = Ctx::new_test();
            let int = ctx.basic(Basic::Int);
            let str_ = ctx.basic(Basic::Str);
            let bool_ = ctx.basic(Basic::Bool);
            let numbers = ctx.union(&int, &str_);
            let (narrow, wide) = if reverse {
                let wide = ctx.product(&numbers, &bool_);
                (ctx.product(&int, &bool_), wide)
            } else {
                let narrow = ctx.product(&int, &bool_);
                (narrow, ctx.product(&numbers, &bool_))
            };
            let union = ctx.union(&narrow, &wide);
            check(&mut ctx, union, wide);
            let intersection = ctx.intersect(&narrow, &wide);
            check(&mut ctx, intersection, narrow);
            let difference = ctx.diff(&narrow, &wide);
            let bottom = ctx.bottom();
            check(&mut ctx, difference, bottom);
        }
    }

    #[test]
    fn semantic_basic_containment_uses_the_consumers_predicate() {
        let mut ctx =
            TypeContext::<NumericConfig>::new(crate::testing::TestVars, crate::testing::TestDefs);
        let int = ctx.basic(Numeric::Int);
        let number = ctx.basic(Numeric::Number);
        let union = ctx.union(&int, &number);
        assert_eq!(ctx.simplify(&union), number);
        let intersection = ctx.intersect(&int, &number);
        assert_eq!(ctx.simplify(&intersection), int);
        let difference = ctx.diff(&int, &number);
        assert_eq!(ctx.simplify(&difference), ctx.bottom());
        let difference = ctx.diff(&number, &int);
        let result = ctx.simplify(&difference);
        assert!(ctx.is_equivalent(&difference, &result));
        assert!(!ctx.is_equivalent(&result, &ctx.bottom()));
    }

    #[test]
    fn shared_children_are_not_simplified_under_path_assumptions() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let str_ = ctx.basic(Basic::Str);
        let impossible = ctx.intersect(&int, &str_);
        let mut simplifier = Simplifier::default();
        assert_eq!(simplifier.simplify(&mut ctx, &impossible), ctx.bottom());
        assert_eq!(simplifier.simplify(&mut ctx, &str_), str_);
        let positive = ctx.var(Var::Free(0));
        let negative = ctx.not(&positive);
        let first = ctx.intersect(&positive, &int);
        let second = ctx.intersect(&negative, &str_);
        let expression = ctx.union(&first, &second);
        let result = simplifier.simplify(&mut ctx, &expression);
        assert!(ctx.is_equivalent(&expression, &result));
        assert!(!ctx.is_equivalent(&result, &int));
        assert!(!ctx.is_equivalent(&result, &str_));
    }

    #[test]
    fn all_three_branches_and_both_variable_polarities_are_preserved() {
        let mut ctx = Ctx::new_test();
        let a = ctx.var(Var::Free(0));
        let b = ctx.var(Var::Bound(0));
        let int = ctx.basic(Basic::Int);
        let bool_ = ctx.basic(Basic::Bool);
        let negative = ctx.not(&a);
        let high = ctx.intersect(&a, &int);
        let low = ctx.intersect(&negative, &bool_);
        let lazy = ctx.product(&b, &int);
        let with_lazy = ctx.union(&high, &lazy);
        let original = ctx.union(&with_lazy, &low);
        let result = ctx.simplify(&original);
        assert!(ctx.is_equivalent(&original, &result));
        for a_value in [ctx.bottom(), ctx.top(), int] {
            let mut sigma = crate::poly::Substitution::new();
            sigma.bind(Var::Free(0), a_value);
            sigma.bind(Var::Bound(0), bool_);
            let original = ctx.substitute(&sigma, &original);
            let result = ctx.substitute(&sigma, &result);
            assert!(ctx.is_equivalent(&original, &result));
        }
    }

    #[test]
    fn dead_constructor_components_do_not_resolve_undefined_references() {
        let mut ctx = Ctx::new_test();
        let id = ctx.new_def_id();
        let reference = ctx.reference(id.clone(), vec![]);
        let bottom = ctx.bottom();
        let top = ctx.top();
        let pair = ctx.product(&bottom, &reference);
        assert_eq!(ctx.simplify(&pair), bottom);
        let pair = ctx.product(&reference, &bottom);
        assert_eq!(ctx.simplify(&pair), bottom);
        let arrow = ctx.arrow(&bottom, &reference);
        let mut arrow_top = bottom;
        arrow_top.arrows = top.arrows;
        assert_eq!(ctx.simplify(&arrow), arrow_top);
        for fields in [
            [
                ("undefined", FieldType::required(reference)),
                ("empty", FieldType::required(bottom)),
            ],
            [
                ("empty", FieldType::required(bottom)),
                ("undefined", FieldType::required(reference)),
            ],
        ] {
            let record = ctx.record(fields, RecordOpenness::Open);
            assert_eq!(ctx.simplify(&record), bottom);
        }
        assert!(ctx.definition(&id).is_none());
    }

    #[test]
    fn reference_arguments_change_without_inlining_or_mutating_recursive_bodies() {
        let mut ctx = Ctx::new_test();
        let formal = ctx.var(Var::Bound(0));
        let int = ctx.basic(Basic::Int);
        let nil = ctx.basic(Basic::Bool);
        let id = ctx.new_def_id();
        let tail = ctx.reference(id.clone(), vec![formal]);
        let pair = ctx.product(&formal, &tail);
        let body = ctx.union(&nil, &pair);
        ctx.define(id.clone(), vec![Var::Bound(0)], body);
        let either = ctx.union(&int, &nil);
        let argument = ctx.intersect(&either, &int);
        let reference = ctx.reference(id.clone(), vec![argument]);
        let result = ctx.simplify(&reference);
        assert!(ctx.is_equivalent(&reference, &result));
        match ctx.products.node_atom(result.products) {
            ProductAtom::Ref(actual_id, args) => {
                assert_eq!(actual_id, &id);
                assert_eq!(args, &[int]);
            }
            _ => panic!("recursive body must not be inlined"),
        }
        assert_eq!(ctx.definition(&id), Some((vec![Var::Bound(0)], body)));
    }

    #[test]
    fn empty_recursive_types_collapse_and_later_calls_use_current_definitions() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let id = ctx.new_def_id();
        let reference = ctx.reference(id.clone(), vec![]);
        let body = ctx.product(&int, &reference);
        ctx.define(id.clone(), vec![], body);
        assert_eq!(ctx.simplify(&reference), ctx.bottom());
        assert_eq!(ctx.definition(&id), Some((vec![], body)));
        let top = ctx.top();
        ctx.define(id.clone(), vec![], top);
        assert_eq!(ctx.simplify(&reference), top);
        ctx.define(id.clone(), vec![], int);
        let result = ctx.simplify(&reference);
        assert!(ctx.is_equivalent(&result, &int));
        assert_eq!(ctx.definition(&id), Some((vec![], int)));
    }

    #[test]
    fn one_session_shares_memoized_work_between_roots() {
        let mut ctx = Ctx::new_test();
        let a = ctx.var(Var::Bound(0));
        let int = ctx.basic(Basic::Int);
        let product = ctx.product(&a, &int);
        let arrow = ctx.arrow(&product, &product);
        let record = ctx.record(
            [
                ("x", FieldType::required(arrow)),
                ("y", FieldType::optional(arrow)),
            ],
            RecordOpenness::Closed,
        );
        let mut simplifier = Simplifier::default();
        let first = simplifier.simplify(&mut ctx, &record);
        let before = (
            simplifier.fields.len(),
            simplifier.containment.len(),
            type_node_count(&ctx),
        );
        assert_eq!(simplifier.simplify(&mut ctx, &record), first);
        assert_eq!(
            (
                simplifier.fields.len(),
                simplifier.containment.len(),
                type_node_count(&ctx)
            ),
            before
        );
        let expected = simplifier.types[&product];
        assert_eq!(simplifier.simplify(&mut ctx, &product), expected);
        assert_eq!(
            (
                simplifier.fields.len(),
                simplifier.containment.len(),
                type_node_count(&ctx)
            ),
            before
        );
    }

    #[test]
    fn adversarial_large_empty_product_unions_collapse_without_expanding_paths() {
        for size in [32, 128, 512] {
            let mut ctx = Ctx::new_test();
            let (original, _) = crate::testing::empty_product_union(&mut ctx, size, None);
            let before = type_node_count(&ctx);
            assert_eq!(ctx.simplify(&original), ctx.bottom());
            assert!(type_node_count(&ctx) - before <= 8 * size);
        }
    }

    #[test]
    fn adversarial_lazy_basic_union_keeps_unchanged_nodes_and_linear_paths() {
        let mut ctx = Ctx::new_test();
        let mut original = ctx.bottom();
        for i in (0..64).rev() {
            let var = ctx.var(Var::Bound(i));
            original = ctx.union(&var, &original);
        }
        // Limit this fixture to the basic kind: all variables remain arbitrary.
        original.products = ctx.products.bottom();
        original.arrows = ctx.arrows.bottom();
        let before = type_node_count(&ctx);
        let result = ctx.simplify(&original);
        assert_eq!(result, original);
        assert!(type_node_count(&ctx) - before <= 64 * 64 * 4);
        let mut paths = ctx.basics.paths(result.basics);
        let mut count = 0;
        while ctx.basics.next_path(&mut paths).is_some() {
            count += 1;
        }
        assert_eq!(count, 64);
    }

    #[test]
    fn adversarial_shared_dag_with_exponential_paths_is_simplified_once_per_node() {
        for size in [8, 128, 512] {
            let mut ctx = Ctx::new_test();
            let atoms: Vec<_> = (0..=size).map(|i| ctx.var(Var::Bound(i))).collect();
            let mut root = atoms[size as usize].basics;
            for atom in atoms[..size as usize].iter().rev() {
                let guarded = ctx.basics.intersect(atom.basics, root);
                root = ctx.basics.union(guarded, root);
                assert_eq!(ctx.basics.high(root), ctx.basics.lazy(root));
            }
            if size == 8 {
                let mut cursor = ctx.basics.paths(root);
                let mut count = 0;
                while ctx.basics.next_path(&mut cursor).is_some() {
                    count += 1;
                }
                assert_eq!(count, 1 << size);
            }
            let mut original = ctx.bottom();
            original.basics = root;
            let before = type_node_count(&ctx);
            let mut simplifier = Simplifier::default();
            let result = simplifier.simplify(&mut ctx, &original);
            let mut expected = ctx.bottom();
            expected.basics = atoms[size as usize].basics;
            assert_eq!(result, expected);
            assert_eq!(simplifier.fields.len(), size as usize + 1);
            assert!(type_node_count(&ctx) - before <= 64 * size as usize);
        }
    }

    #[test]
    fn shared_record_dags_are_rewritten_once_per_node_without_path_expansion() {
        for size in [8, 64, 256] {
            let mut ctx = Ctx::new_test();
            let int = ctx.basic(Basic::Int);
            let atoms: Vec<_> = (0..size).map(|i| ctx.var(Var::Bound(i))).collect();
            let record = ctx.record([("x", FieldType::required(int))], RecordOpenness::Closed);
            let mut root = record.records;
            for atom in atoms.iter().rev() {
                let guarded = ctx.records.intersect(atom.records, root);
                root = ctx.records.union(guarded, root);
                assert_eq!(ctx.records.high(root), ctx.records.lazy(root));
            }
            let original = Dnfs {
                records: root,
                ..ctx.bottom()
            };
            let before = type_node_count(&ctx);
            let mut simplifier = Simplifier::default();
            assert_eq!(simplifier.simplify(&mut ctx, &original), record);
            assert_eq!(simplifier.fields.len(), size as usize + 2); // guards, record, Int
            assert!(type_node_count(&ctx) - before <= 64 * size as usize);
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(256))]

        #[test]
        fn simplifying_finite_types_preserves_semantics_and_introduces_no_variables(expr in arb_expr(3)) {
            let mut ctx = Ctx::new_test();
            let original = expr.eval(&mut ctx);
            let variables = ctx.all_vars(&original);
            let result = ctx.simplify(&original);
            prop_assert!(ctx.is_equivalent(&original, &result));
            prop_assert!(ctx.all_vars(&result).iter().all(|var| variables.contains(var)));
            let again = ctx.simplify(&result);
            prop_assert!(ctx.is_equivalent(&again, &original));
        }
    }
}
