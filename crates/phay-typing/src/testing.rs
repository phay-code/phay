//! Test types, generators, adversarial fixtures, and comparison helpers.
//!
//! [`records`] interprets finite record fixtures independently of the production
//! type representation. It is not a record subtype checker or a tallying solver.

use crate::bdd::Bdd;
use crate::types::{
    ArrowAtom, DefSource, Dnfs, ProductAtom, RecordAtom, TypeBasic, TypeConfig, TypeContext,
    TypeDefId, TypeVar, VarSource,
};
use proptest::prelude::*;
use std::sync::atomic::{AtomicU32, Ordering};

/// A numbered test variable. Generated fresh variables start at 1000;
/// handwritten free variables use lower numbers. Wide fixtures use bound tags
/// instead, so large indices cannot collide with the fresh-variable source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Var {
    Free(u32),
    Bound(u32),
}

impl TypeVar for Var {
    fn is_free(&self) -> bool {
        matches!(self, Var::Free(_))
    }
}

impl std::fmt::Display for Var {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Var::Free(index) => write!(f, "α{index}"),
            Var::Bound(index) => write!(f, "β{index}"),
        }
    }
}

/// Supplies fresh test variables from a process-global counter, so that
/// distinct [`Ctx`] instances never hand out the same variable.
#[derive(Default)]
pub struct TestVars;

impl VarSource for TestVars {
    type Var = Var;

    fn fresh(&mut self) -> Var {
        static FRESH_VAR_BASE: AtomicU32 = AtomicU32::new(1000);
        Var::Free(FRESH_VAR_BASE.fetch_add(1, Ordering::Relaxed))
    }
}

/// Three pairwise-disjoint basic types used by tests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Basic {
    Int,
    Str,
    Bool,
}

impl TypeBasic for Basic {
    fn conjunction_is_empty(positive: &[&Self], negative: &[&Self]) -> bool {
        Self::containment_conjunction_is_empty(
            positive,
            negative,
            &[Basic::Int, Basic::Str, Basic::Bool],
            |a, b| a == b,
        )
    }
}

impl std::fmt::Display for Basic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Basic::Int => "Int",
            Basic::Str => "Str",
            Basic::Bool => "Bool",
        })
    }
}

/// A numbered recursive type definition identifier used by tests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Name(pub u32);

impl TypeDefId for Name {}

impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "def{}", self.0)
    }
}

/// Supplies definition identifiers from one process-global counter, including
/// identifiers reserved before their bodies are registered.
#[derive(Default)]
pub struct TestDefs;

impl DefSource for TestDefs {
    type DefId = Name;

    fn fresh(&mut self) -> Name {
        static FRESH_DEF_BASE: AtomicU32 = AtomicU32::new(0);
        Name(FRESH_DEF_BASE.fetch_add(1, Ordering::Relaxed))
    }
}

pub struct Cfg;

impl TypeConfig for Cfg {
    type Label = &'static str;
    type Var = Var;
    type Basic = Basic;
    type DefId = Name;
    type Vars = TestVars;
    type Defs = TestDefs;
}

pub type Ctx = TypeContext<Cfg>;

/// A linear lazy union of distinct, semantically empty products. An optional
/// inhabited product replaces one arm. Reverse folding preserves creation order
/// without repeatedly rebuilding a growing prefix. Bound tags cannot collide
/// with the fresh source's free variables, even at large fixture sizes.
pub(crate) fn empty_product_union(
    ctx: &mut Ctx,
    size: usize,
    witness: Option<usize>,
) -> (Dnfs, Vec<Dnfs>) {
    assert!(size > 0);
    assert!(witness.is_none_or(|index| index < size));
    let int = ctx.basic(Basic::Int);
    let str_ = ctx.basic(Basic::Str);
    let impossible = ctx.intersect(&int, &str_);
    let arms: Vec<_> = (0..size)
        .map(|i| {
            let tag = ctx.var(Var::Bound(i as u32));
            let first = ctx.intersect(&impossible, &tag);
            if witness == Some(i) {
                ctx.product(&int, &int)
            } else {
                ctx.product(&first, &int)
            }
        })
        .collect();
    let union = arms
        .iter()
        .rev()
        .fold(ctx.bottom(), |root, arm| ctx.union(arm, &root));
    (union, arms)
}

/// Interleaved `(a_i & b_i)` terms whose ordinary BDD is also linear. This keeps
/// materialized graphs small in the fixtures; exhaustive path enumeration can
/// still be exponential and must not be assumed cheap.
pub(crate) fn paired_variable_union(ctx: &mut Ctx, size: usize) -> (Dnfs, Vec<Var>) {
    let variables: Vec<_> = (0..2 * size).map(|i| Var::Bound(i as u32)).collect();
    let atoms: Vec<_> = variables.iter().map(|var| ctx.var(var.clone())).collect();
    let mut union = ctx.bottom();
    for i in (0..size).rev() {
        let term = ctx.intersect(&atoms[2 * i], &atoms[2 * i + 1]);
        union = ctx.union(&term, &union);
    }
    (union, variables)
}

/// Total allocated type-BDD nodes, including historical intermediate nodes.
pub(crate) fn type_node_count(ctx: &Ctx) -> usize {
    ctx.basics.node_count()
        + ctx.products.node_count()
        + ctx.arrows.node_count()
        + ctx.records.node_count()
}

impl TypeContext<Cfg> {
    /// Creates a context using the test variable and definition-ID sources.
    pub fn new_test() -> Self {
        TypeContext::new(TestVars, TestDefs)
    }

    /// Returns a recursive type definition identifier that is distinct from
    /// every other identifier this process has issued.
    pub fn new_def_id(&mut self) -> Name {
        self.fresh_def_id()
    }
}

/// Returns whether `u` and `v` are structurally equal.
///
/// Structural equality normalizes every kind field and then compares the
/// resulting BDDs and their structured atom components recursively. It is
/// **stronger** than semantic equality: product, arrow, and record atoms are opaque
/// to the BDD layer, so semantically equal types can differ structurally. For
/// example `bottom` and `product(bottom, top)` are both empty, and `top` and
/// `not(product(bottom, top))` are both the universal type, yet neither pair
/// is structurally equal. Use mutual [`TypeContext::is_subtype`] when
/// semantic equality is what matters.
///
/// Field normalization removes lazy unions, but structured atoms can still
/// contain equivalent component types with different handles. Those
/// components are compared recursively.
pub fn structurally_equal(ctx: &mut Ctx, u: &Dnfs, v: &Dnfs) -> bool {
    structural_difference(ctx, u, v).is_none()
}

/// Panics unless `u` and `v` are structurally equal.
pub fn assert_structurally_equal(ctx: &mut Ctx, u: &Dnfs, v: &Dnfs) {
    if let Some(field) = structural_difference(ctx, u, v) {
        panic!("types differ in the {field} field");
    }
}

/// Asserts that `u` and `v` are semantically equal, i.e. mutually subtypes.
///
/// Unlike [`structurally_equal`], this compares denotations, so it accepts
/// types that are semantically equal but structurally different. It is the
/// right assertion for algebraic identities over substitution, which rebuilds
/// structured atoms.
pub fn assert_semantically_equal(ctx: &mut Ctx, u: &Dnfs, v: &Dnfs) {
    // Fast path: most results are already structurally equal. Only fall back
    // to the (much more expensive) subtyping check when they are not.
    if structurally_equal(ctx, u, v) {
        return;
    }
    assert!(ctx.is_subtype(u, v), "left is not a subtype of right");
    assert!(ctx.is_subtype(v, u), "right is not a subtype of left");
}

/// Returns the first kind field in which `u` and `v` differ structurally.
fn structural_difference(ctx: &mut Ctx, u: &Dnfs, v: &Dnfs) -> Option<&'static str> {
    let ub = ctx.basics.normalize(u.basics);
    let vb = ctx.basics.normalize(v.basics);
    if !basics_equal(ctx, ub, vb) {
        return Some("basics");
    }
    let up = ctx.products.normalize(u.products);
    let vp = ctx.products.normalize(v.products);
    if !products_equal(ctx, up, vp) {
        return Some("products");
    }
    let ua = ctx.arrows.normalize(u.arrows);
    let va = ctx.arrows.normalize(v.arrows);
    if !arrows_equal(ctx, ua, va) {
        return Some("arrows");
    }
    let ur = ctx.records.normalize(u.records);
    let vr = ctx.records.normalize(v.records);
    if !records_equal(ctx, ur, vr) {
        return Some("records");
    }
    None
}

fn basics_equal(ctx: &mut Ctx, f: Bdd, g: Bdd) -> bool {
    if f == g {
        return true;
    }
    if f.is_terminal() || g.is_terminal() {
        return false;
    }
    ctx.basics.node_atom(f) == ctx.basics.node_atom(g)
        && basics_equal(ctx, ctx.basics.high(f), ctx.basics.high(g))
        && basics_equal(ctx, ctx.basics.low(f), ctx.basics.low(g))
}

fn products_equal(ctx: &mut Ctx, f: Bdd, g: Bdd) -> bool {
    if f == g {
        return true;
    }
    if f.is_terminal() || g.is_terminal() {
        return false;
    }
    let af = ctx.products.node_atom(f).clone();
    let ag = ctx.products.node_atom(g).clone();
    let atoms_match = match (&af, &ag) {
        (ProductAtom::Var(x), ProductAtom::Var(y)) => x == y,
        (ProductAtom::Product(x1, y1), ProductAtom::Product(x2, y2)) => {
            structurally_equal(ctx, x1, x2) && structurally_equal(ctx, y1, y2)
        }
        _ => false,
    };
    atoms_match
        && products_equal(ctx, ctx.products.high(f), ctx.products.high(g))
        && products_equal(ctx, ctx.products.low(f), ctx.products.low(g))
}

fn arrows_equal(ctx: &mut Ctx, f: Bdd, g: Bdd) -> bool {
    if f == g {
        return true;
    }
    if f.is_terminal() || g.is_terminal() {
        return false;
    }
    let af = ctx.arrows.node_atom(f).clone();
    let ag = ctx.arrows.node_atom(g).clone();
    let atoms_match = match (&af, &ag) {
        (ArrowAtom::Var(x), ArrowAtom::Var(y)) => x == y,
        (ArrowAtom::Arrow(x1, y1), ArrowAtom::Arrow(x2, y2)) => {
            structurally_equal(ctx, x1, x2) && structurally_equal(ctx, y1, y2)
        }
        _ => false,
    };
    atoms_match
        && arrows_equal(ctx, ctx.arrows.high(f), ctx.arrows.high(g))
        && arrows_equal(ctx, ctx.arrows.low(f), ctx.arrows.low(g))
}

/// Compares normalized record BDDs and nested field values structurally, not
/// semantically. Absence, openness, and canonical label IDs must all agree.
fn records_equal(ctx: &mut Ctx, f: Bdd, g: Bdd) -> bool {
    if f == g {
        return true;
    }
    if f.is_terminal() || g.is_terminal() {
        return false;
    }
    let left = ctx.records.node_atom(f).clone();
    let right = ctx.records.node_atom(g).clone();
    let same = match (left, right) {
        (RecordAtom::Var(a), RecordAtom::Var(b)) => a == b,
        (RecordAtom::Ref(a, xs), RecordAtom::Ref(b, ys)) => {
            a == b
                && xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(&ys)
                    .all(|(x, y)| structurally_equal(ctx, x, y))
        }
        (RecordAtom::Record(a), RecordAtom::Record(b)) => {
            a.openness == b.openness
                && a.fields.len() == b.fields.len()
                && a.fields.iter().zip(&b.fields).all(|((al, a), (bl, b))| {
                    al == bl
                        && a.may_be_absent == b.may_be_absent
                        && structurally_equal(ctx, &a.value_type, &b.value_type)
                })
        }
        _ => false,
    };
    same && records_equal(ctx, ctx.records.high(f), ctx.records.high(g))
        && records_equal(ctx, ctx.records.low(f), ctx.records.low(g))
}

/// A generated type expression with a recursion-depth limit.
#[derive(Clone, Debug)]
pub enum Expr {
    Top,
    Bottom,
    Var(u8),
    Basic(u8),
    Product(Box<Expr>, Box<Expr>),
    Arrow(Box<Expr>, Box<Expr>),
    Union(Box<Expr>, Box<Expr>),
    Intersect(Box<Expr>, Box<Expr>),
    Not(Box<Expr>),
}

pub fn basic_from(index: u8) -> Basic {
    match index % 3 {
        0 => Basic::Int,
        1 => Basic::Str,
        _ => Basic::Bool,
    }
}

impl Expr {
    pub fn eval(&self, ctx: &mut Ctx) -> Dnfs {
        match self {
            Expr::Top => ctx.top(),
            Expr::Bottom => ctx.bottom(),
            Expr::Var(v) => ctx.var(Var::Free(u32::from(*v))),
            Expr::Basic(b) => ctx.basic(basic_from(*b)),
            Expr::Product(a, b) => {
                let x = a.eval(ctx);
                let y = b.eval(ctx);
                ctx.product(&x, &y)
            }
            Expr::Arrow(a, b) => {
                let x = a.eval(ctx);
                let y = b.eval(ctx);
                ctx.arrow(&x, &y)
            }
            Expr::Union(a, b) => {
                let x = a.eval(ctx);
                let y = b.eval(ctx);
                ctx.union(&x, &y)
            }
            Expr::Intersect(a, b) => {
                let x = a.eval(ctx);
                let y = b.eval(ctx);
                ctx.intersect(&x, &y)
            }
            Expr::Not(a) => {
                let x = a.eval(ctx);
                ctx.not(&x)
            }
        }
    }
}

pub fn arb_expr(depth: u8) -> BoxedStrategy<Expr> {
    if depth == 0 {
        prop_oneof![
            1 => Just(Expr::Top),
            1 => Just(Expr::Bottom),
            3 => (0u8..4).prop_map(Expr::Var),
            3 => (0u8..3).prop_map(Expr::Basic),
        ]
        .boxed()
    } else {
        prop_oneof![
            1 => Just(Expr::Top),
            1 => Just(Expr::Bottom),
            2 => (0u8..4).prop_map(Expr::Var),
            2 => (0u8..3).prop_map(Expr::Basic),
            2 => (arb_expr(depth - 1), arb_expr(depth - 1))
                .prop_map(|(a, b)| Expr::Product(Box::new(a), Box::new(b))),
            2 => (arb_expr(depth - 1), arb_expr(depth - 1))
                .prop_map(|(a, b)| Expr::Arrow(Box::new(a), Box::new(b))),
            3 => (arb_expr(depth - 1), arb_expr(depth - 1))
                .prop_map(|(a, b)| Expr::Union(Box::new(a), Box::new(b))),
            2 => (arb_expr(depth - 1), arb_expr(depth - 1))
                .prop_map(|(a, b)| Expr::Intersect(Box::new(a), Box::new(b))),
            2 => arb_expr(depth - 1).prop_map(|a| Expr::Not(Box::new(a))),
        ]
        .boxed()
    }
}

/// Independent finite record semantics for testing record algorithms.
///
/// Membership follows the tagged model in [Revisiting Row Polymorphism for
/// Set-Theoretic Types], Section 3.2 and Appendix B.2, restricted to finite basic
/// and record values. Tags represent ordinary type-variable membership at each
/// value, independently of its children; they are not runtime fields or labels.
///
/// Membership uses no BDD, subtype, normalization, or tallying code. `eval` only
/// lowers syntax to production inputs. General finite samples do not prove
/// containment over the full semantic domain. Recursive definitions, pairs,
/// and arrows are absent; `flat_values` covers a narrower generated fragment.
///
/// [Revisiting Row Polymorphism for Set-Theoretic Types]: https://doi.org/10.1145/3839505
pub(crate) mod records {
    use super::{Ctx, Dnfs, Var, basic_from};
    use crate::types::{FieldType, RecordOpenness};
    use proptest::prelude::*;
    /// Finite syntax kept separate from `Dnfs` so expected answers do not depend
    /// on the implementation under test. Basic IDs name disjoint basic kinds;
    /// variable IDs are bit positions below eight in [`Value::tags`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) enum Type {
        Top,
        Bottom,
        Basic(u8),
        Var(u8),
        Record {
            fields: Vec<(&'static str, Field)>,
            open: bool,
        },
        Union(Box<Type>, Box<Type>),
        Intersect(Box<Type>, Box<Type>),
        Not(Box<Type>),
    }

    /// A value requirement and an independent absence permission. Absence is
    /// not a basic value; optional bottom accepts absence and nothing else.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct Field {
        pub(crate) value: Type,
        pub(crate) optional: bool,
    }

    impl Field {
        pub(crate) fn required(value: Type) -> Self {
            Self {
                value,
                optional: false,
            }
        }

        pub(crate) fn optional(value: Type) -> Self {
            Self {
                value,
                optional: true,
            }
        }

        pub(crate) fn absent() -> Self {
            Self::optional(Type::Bottom)
        }

        /// Direct field membership, including the distinguished absent case.
        pub(crate) fn contains(&self, value: Option<&Value>) -> bool {
            value.map_or(self.optional, |value| self.value.contains(value))
        }
    }

    /// A finite semantic value with ordinary-variable tags at its root.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct Value {
        pub(crate) tags: u8,
        pub(crate) kind: ValueKind,
    }

    /// Records contain only present fields, with unique labels. Nested values
    /// retain their own tags when the enclosing record's tags change.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) enum ValueKind {
        Basic(u8),
        Record(Vec<(&'static str, Value)>),
        /// A value outside the basic and record kinds (for example a pair).
        Other,
    }

    impl Type {
        /// Lowers independent fixture syntax without performing semantic queries.
        pub(crate) fn eval(&self, ctx: &mut Ctx) -> Dnfs {
            match self {
                Self::Top => ctx.top(),
                Self::Bottom => ctx.bottom(),
                Self::Basic(id) => ctx.basic(basic_from(*id)),
                Self::Var(id) => ctx.var(Var::Free(u32::from(*id))),
                Self::Record { fields, open } => {
                    let fields: Vec<_> = fields
                        .iter()
                        .map(|(label, field)| {
                            (
                                *label,
                                FieldType {
                                    value_type: field.value.eval(ctx),
                                    may_be_absent: field.optional,
                                },
                            )
                        })
                        .collect();
                    ctx.record(
                        fields,
                        if *open {
                            RecordOpenness::Open
                        } else {
                            RecordOpenness::Closed
                        },
                    )
                }
                Self::Union(left, right) => {
                    let left = left.eval(ctx);
                    let right = right.eval(ctx);
                    ctx.union(&left, &right)
                }
                Self::Intersect(left, right) => {
                    let left = left.eval(ctx);
                    let right = right.eval(ctx);
                    ctx.intersect(&left, &right)
                }
                Self::Not(inner) => {
                    let inner = inner.eval(ctx);
                    ctx.not(&inner)
                }
            }
        }

        /// Builds fixture syntax, rejecting duplicate labels as malformed input.
        pub(crate) fn record(fields: Vec<(&'static str, Field)>, open: bool) -> Self {
            assert_unique_labels(&fields);
            Self::Record { fields, open }
        }

        pub(crate) fn and(self, other: Self) -> Self {
            Self::Intersect(Box::new(self), Box::new(other))
        }

        pub(crate) fn or(self, other: Self) -> Self {
            Self::Union(Box::new(self), Box::new(other))
        }

        pub(crate) fn complement(self) -> Self {
            Self::Not(Box::new(self))
        }

        /// Interprets syntax directly on a value, without constructor decomposition.
        pub(crate) fn contains(&self, value: &Value) -> bool {
            match self {
                Self::Top => true,
                Self::Bottom => false,
                Self::Basic(id) => matches!(value.kind, ValueKind::Basic(other) if *id == other),
                Self::Var(id) => {
                    assert!(*id < 8);
                    value.tags & (1 << id) != 0
                }
                Self::Record { fields, open } => {
                    let ValueKind::Record(bindings) = &value.kind else {
                        return false;
                    };
                    fields.iter().all(|(label, field)| {
                        field.contains(
                            bindings
                                .iter()
                                .find(|(key, _)| key == label)
                                .map(|(_, v)| v),
                        )
                    }) && (*open
                        || bindings
                            .iter()
                            .all(|(label, _)| fields.iter().any(|(key, _)| key == label)))
                }
                Self::Union(left, right) => left.contains(value) || right.contains(value),
                Self::Intersect(left, right) => left.contains(value) && right.contains(value),
                Self::Not(inner) => !inner.contains(value),
            }
        }

        /// Checks containment only on the caller's finite sample.
        pub(crate) fn is_subtype_on(&self, other: &Self, values: &[Value]) -> bool {
            values
                .iter()
                .all(|value| !self.contains(value) || other.contains(value))
        }

        /// Simultaneously replaces ordinary variables, without following inserted
        /// replacements. Unlisted variables remain interpreted by their tags.
        pub(crate) fn substitute(&self, replacements: &[(u8, Type)]) -> Self {
            match self {
                Self::Var(id) => replacements
                    .iter()
                    .find(|(key, _)| key == id)
                    .map_or_else(|| self.clone(), |(_, ty)| ty.clone()),
                Self::Record { fields, open } => Self::record(
                    fields
                        .iter()
                        .map(|(label, field)| {
                            (
                                *label,
                                Field {
                                    value: field.value.substitute(replacements),
                                    optional: field.optional,
                                },
                            )
                        })
                        .collect(),
                    *open,
                ),
                Self::Union(left, right) => left
                    .substitute(replacements)
                    .or(right.substitute(replacements)),
                Self::Intersect(left, right) => left
                    .substitute(replacements)
                    .and(right.substitute(replacements)),
                Self::Not(inner) => inner.substitute(replacements).complement(),
                _ => self.clone(),
            }
        }
    }

    /// Enumerates every presence/value combination over `labels`, then every
    /// supplied root tag set. Field values are supplied, not generated recursively.
    /// The result has `tags.len() * (field_values.len() + 1)^labels.len()` entries.
    pub(crate) fn record_values(
        labels: &[&'static str],
        field_values: &[Value],
        tags: &[u8],
    ) -> Vec<Value> {
        let mut rows = vec![Vec::new()];
        for &label in labels {
            let mut next = rows.clone();
            for row in rows {
                for value in field_values {
                    let mut present = row.clone();
                    present.push((label, value.clone()));
                    next.push(present);
                }
            }
            rows = next;
        }
        rows.into_iter()
            .flat_map(|fields| {
                assert_unique_labels(&fields);
                tags.iter().map(move |&tags| Value {
                    tags,
                    kind: ValueKind::Record(fields.clone()),
                })
            })
            .collect()
    }

    /// Checks function-like label uniqueness using equality, not map ordering.
    fn assert_unique_labels<T>(fields: &[(&str, T)]) {
        for (index, (label, _)) in fields.iter().enumerate() {
            assert!(!fields[..index].iter().any(|(key, _)| key == label));
        }
    }

    /// A reusable subtype obligation with a hand-selected semantic answer.
    /// Both production algorithms and the independent membership interpreter
    /// consume these; finite membership checks alone do not prove completeness.
    pub(crate) struct SubtypeCase {
        pub(crate) name: &'static str,
        pub(crate) subtype: Type,
        pub(crate) supertype: Type,
        pub(crate) expected: bool,
    }

    /// Focused record obligations independent of any proposed decomposition rule.
    pub(crate) fn subtyping_cases() -> Vec<SubtypeCase> {
        let one = |field, open| Type::record(vec![("x", field)], open);
        let required = one(Field::required(Type::Basic(0)), false);
        let optional = one(Field::optional(Type::Basic(0)), false);
        let absent = one(Field::absent(), false);
        let open = one(Field::required(Type::Basic(0)), true);
        let all = Type::record(vec![], true);
        let empty = Type::record(vec![], false);
        let nonempty = all.clone().and(empty.clone().complement());
        let two = Type::record(
            vec![
                ("x", Field::required(Type::Basic(0))),
                ("y", Field::required(Type::Basic(1))),
            ],
            false,
        );
        let combined = one(Field::required(Type::Basic(0).or(Type::Basic(1))), false);
        let alternatives = required
            .clone()
            .or(one(Field::required(Type::Basic(1)), false));
        let shared = Type::record(
            vec![
                ("x", Field::required(Type::Var(0))),
                ("y", Field::required(Type::Var(0))),
            ],
            false,
        );
        let mixed = Type::record(
            vec![
                ("x", Field::required(Type::Var(0))),
                ("y", Field::required(Type::Var(1))),
            ],
            false,
        );
        let diagonal = [0, 1].map(|id| {
            Type::record(
                vec![
                    ("x", Field::required(Type::Basic(id))),
                    ("y", Field::required(Type::Basic(id))),
                ],
                false,
            )
        });
        let diagonal = diagonal[0].clone().or(diagonal[1].clone());
        let independent = Type::record(
            vec![
                ("x", Field::required(Type::Basic(0).or(Type::Basic(1)))),
                ("y", Field::required(Type::Basic(0).or(Type::Basic(1)))),
            ],
            false,
        );
        vec![
            ("closed to open", required.clone(), open.clone(), true),
            ("open admits extra labels", open, required.clone(), false),
            (
                "closed width is exact",
                two.clone(),
                required.clone(),
                false,
            ),
            (
                "open width permits extras",
                two,
                one(Field::required(Type::Basic(0)), true),
                true,
            ),
            (
                "required to optional",
                required.clone(),
                optional.clone(),
                true,
            ),
            (
                "optional to required",
                optional.clone(),
                required.clone(),
                false,
            ),
            ("absent to optional", absent.clone(), optional.clone(), true),
            ("optional to absent", optional, absent.clone(), false),
            (
                "required bottom",
                one(Field::required(Type::Bottom), true),
                Type::Bottom,
                true,
            ),
            (
                "optional bottom is absent",
                one(Field::optional(Type::Bottom), false),
                absent.clone(),
                true,
            ),
            (
                "absent is optional bottom",
                absent,
                one(Field::optional(Type::Bottom), false),
                true,
            ),
            (
                "empty record is inhabited",
                empty.clone(),
                Type::Bottom,
                false,
            ),
            (
                "record universe is not global top",
                Type::Top,
                all.clone(),
                false,
            ),
            (
                "record complement includes basics",
                Type::Basic(0),
                empty.clone().complement(),
                true,
            ),
            (
                "negated empty record permits fresh labels",
                nonempty.clone(),
                one(Field::required(Type::Top), true),
                false,
            ),
            (
                "nonempty constraint excludes empty",
                empty,
                nonempty.clone().complement(),
                true,
            ),
            (
                "all-negative record clause",
                all.clone().and(nonempty.clone().complement()),
                Type::record(vec![], false),
                true,
            ),
            (
                "existence outside a forbidden field",
                nonempty.and(one(Field::absent(), true)),
                Type::Bottom,
                false,
            ),
            (
                "forbidden field overrides open default",
                all,
                one(Field::absent(), true),
                false,
            ),
            (
                "negative atom refines field values",
                combined.clone().and(required.clone().complement()),
                one(Field::required(Type::Basic(1)), false),
                true,
            ),
            (
                "negative union covers field union",
                combined.clone(),
                alternatives.clone(),
                true,
            ),
            (
                "field union equals record alternatives",
                alternatives,
                combined,
                true,
            ),
            (
                "shared field variables",
                shared.clone(),
                mixed.clone(),
                false,
            ),
            ("independent field variables", mixed, shared, false),
            (
                "correlated union implies independent fields",
                diagonal.clone(),
                independent.clone(),
                true,
            ),
            (
                "independent fields do not imply correlated union",
                independent,
                diagonal,
                false,
            ),
            (
                "outer and nested positive variable",
                Type::Var(0).and(one(Field::required(Type::Var(0)), true)),
                Type::Bottom,
                false,
            ),
            (
                "outer and nested opposite polarity",
                Type::Var(0).and(one(Field::required(Type::Var(0).complement()), true)),
                Type::Bottom,
                false,
            ),
            (
                "negative outer variable",
                Type::Var(0)
                    .complement()
                    .and(one(Field::required(Type::Var(0)), true)),
                Type::Bottom,
                false,
            ),
            (
                "contradictory outer variables",
                Type::Var(0).and(Type::Var(0).complement()).and(required),
                Type::Bottom,
                true,
            ),
        ]
        .into_iter()
        .map(|(name, subtype, supertype, expected)| SubtypeCase {
            name,
            subtype,
            supertype,
            expected,
        })
        .collect()
    }

    /// Boolean syntax without nested constructors, over two variables and three
    /// disjoint basics. This is the field fragment used by `arb_flat_type`.
    fn arb_field_type() -> BoxedStrategy<Type> {
        prop_oneof![
            Just(Type::Top),
            Just(Type::Bottom),
            (0u8..3).prop_map(Type::Basic),
            (0u8..2).prop_map(Type::Var)
        ]
        .prop_recursive(1, 6, 2, |inner| {
            prop_oneof![
                inner.clone().prop_map(Type::complement),
                (inner.clone(), inner.clone()).prop_map(|(a, b)| a.and(b)),
                (inner.clone(), inner).prop_map(|(a, b)| a.or(b)),
            ]
        })
        .boxed()
    }

    /// Finite Boolean record types over x/y, with constructor-free field values.
    /// Keep this generator aligned with the representative domain in `flat_values`.
    pub(crate) fn arb_flat_type() -> BoxedStrategy<Type> {
        let field = prop::option::of((arb_field_type(), any::<bool>()));
        let record = (field.clone(), field, any::<bool>()).prop_map(|(x, y, open)| {
            Type::record(
                [("x", x), ("y", y)]
                    .into_iter()
                    .filter_map(|(label, field)| {
                        field.map(|(value, optional)| (label, Field { value, optional }))
                    })
                    .collect(),
                open,
            )
        });
        prop_oneof![6 => record, 1 => arb_field_type()]
            .prop_recursive(2, 12, 2, |inner| {
                prop_oneof![
                    inner.clone().prop_map(Type::complement),
                    (inner.clone(), inner.clone()).prop_map(|(a, b)| a.and(b)),
                    (inner.clone(), inner).prop_map(|(a, b)| a.or(b)),
                ]
            })
            .boxed()
    }

    /// Complete representatives for `arb_flat_type`, not for arbitrary types.
    /// Each present child is distinguished only by its basic kind and variable
    /// tags: an empty record represents every nonbasic kind. At the root, x/y
    /// presence and values matter independently; one fresh label represents all
    /// other labels because every constructor has a uniform open/closed tail.
    /// A separate opaque root represents pairs and functions, which root record
    /// constructors distinguish from records but not from each other.
    /// Enumerate all root and child tag combinations, preserving their independence.
    pub(crate) fn flat_values() -> &'static [Value] {
        static VALUES: std::sync::OnceLock<Vec<Value>> = std::sync::OnceLock::new();
        VALUES.get_or_init(|| {
            let mut children: Vec<_> = (0..3)
                .flat_map(|id| {
                    (0..4).map(move |tags| Value {
                        tags,
                        kind: ValueKind::Basic(id),
                    })
                })
                .collect();
            children.extend((0..4).map(|tags| Value {
                tags,
                kind: ValueKind::Record(vec![]),
            }));
            let mut values = children.clone();
            values.extend((0..4).map(|tags| Value {
                tags,
                kind: ValueKind::Other,
            }));
            values.extend(record_values(
                &["x", "y", "fresh"],
                &children,
                &[0, 1, 2, 3],
            ));
            values
        })
    }
}

#[cfg(test)]
mod tests {
    use super::records::{Field, Type, Value, ValueKind, record_values, subtyping_cases};

    /// All root tag sets for two ordinary variables, at both basic and record levels.
    fn values() -> Vec<Value> {
        let basics: Vec<_> = (0..2)
            .flat_map(|id| {
                (0..4).map(move |tags| Value {
                    tags,
                    kind: ValueKind::Basic(id),
                })
            })
            .collect();
        let mut values = basics.clone();
        values.extend(record_values(&["x", "y", "fresh"], &basics, &[0, 1, 2, 3]));
        values
    }

    #[test]
    fn record_semantic_fixtures_have_the_expected_witnesses() {
        let values = values();
        for case in subtyping_cases() {
            assert_eq!(
                case.subtype.is_subtype_on(&case.supertype, &values),
                case.expected,
                "{}",
                case.name
            );
        }
    }

    #[test]
    fn record_field_absence_is_not_an_empty_value_type() {
        let present = Value {
            tags: 0,
            kind: ValueKind::Basic(0),
        };
        assert!(!Field::required(Type::Bottom).contains(None));
        assert!(!Field::required(Type::Bottom).contains(Some(&present)));
        assert!(Field::absent().contains(None));
        assert!(!Field::absent().contains(Some(&present)));
        assert!(Field::optional(Type::Top).contains(None));
        assert!(Field::optional(Type::Top).contains(Some(&present)));
    }

    #[test]
    fn record_outer_variable_erasure_preserves_emptiness_not_membership() {
        let values = values();
        for nested in [
            Type::Var(0),
            Type::Var(0).complement(),
            Type::Var(0).and(Type::Var(1)),
            Type::Bottom,
        ] {
            let constructors = Type::record(vec![("x", Field::required(nested))], true);
            for positive in 0u8..4 {
                for negative in 0u8..4 {
                    let mut clause = constructors.clone();
                    for id in 0..2 {
                        if positive & (1 << id) != 0 {
                            clause = clause.and(Type::Var(id));
                        }
                        if negative & (1 << id) != 0 {
                            clause = clause.and(Type::Var(id).complement());
                        }
                    }
                    let expected_empty = positive & negative != 0
                        || constructors.is_subtype_on(&Type::Bottom, &values);
                    assert_eq!(clause.is_subtype_on(&Type::Bottom, &values), expected_empty);
                }
            }
        }
        let record = Type::record(
            vec![("x", Field::required(Type::Var(0).complement()))],
            true,
        );
        let clause = Type::Var(0).and(record.clone());
        assert!(!record.is_subtype_on(&clause, &values));
        // A global A := top would also change x: ~A to required bottom.
        assert!(!clause.is_subtype_on(&Type::Bottom, &values));
        assert!(
            clause
                .substitute(&[(0, Type::Top)])
                .is_subtype_on(&Type::Bottom, &values)
        );
    }

    #[test]
    fn record_tallying_fixtures_require_shared_bounds_and_presence() {
        let values = values();
        let one = |field| Type::record(vec![("x", field)], false);
        let candidates = [Type::Bottom, Type::Basic(0), Type::Basic(1), Type::Top];
        let two = Type::record(
            vec![
                ("x", Field::required(Type::Var(0))),
                ("y", Field::required(Type::Var(1))),
            ],
            false,
        );
        let both_optional = Type::record(
            vec![
                ("x", Field::optional(Type::Var(0))),
                ("y", Field::optional(Type::Var(1))),
            ],
            false,
        );
        for alpha in &candidates {
            let replacements = [(0, alpha.clone())];
            let required = one(Field::required(Type::Var(0))).substitute(&replacements);
            assert_eq!(
                required.is_subtype_on(&one(Field::required(Type::Basic(0))), &values),
                alpha.is_subtype_on(&Type::Basic(0), &values)
            );
            // Even alpha := bottom cannot make an optional field mandatory.
            assert!(
                !one(Field::optional(Type::Var(0)))
                    .substitute(&replacements)
                    .is_subtype_on(&one(Field::required(Type::Top)), &values)
            );
            for beta in &candidates {
                let replacements = [(0, alpha.clone()), (1, beta.clone())];
                assert_eq!(
                    two.substitute(&replacements)
                        .is_subtype_on(&Type::Bottom, &values),
                    alpha.is_subtype_on(&Type::Bottom, &values)
                        || beta.is_subtype_on(&Type::Bottom, &values)
                );
                assert!(
                    !both_optional
                        .substitute(&replacements)
                        .is_subtype_on(&Type::Bottom, &values)
                );
            }
        }
        let required = one(Field::required(Type::Var(0)));
        // One replacement must satisfy both field constraints. Separate choices
        // of Int and Str are not a solution; the empty replacement is.
        for alpha in &candidates {
            let substituted = required.substitute(&[(0, alpha.clone())]);
            let accepts_both = [0, 1].into_iter().all(|id| {
                substituted.is_subtype_on(&one(Field::required(Type::Basic(id))), &values)
            });
            assert_eq!(accepts_both, alpha.is_subtype_on(&Type::Bottom, &values));
        }
    }

    #[test]
    fn record_isolation_bounds_keep_full_complements_and_correct_polarity() {
        let values = values();
        let record = Type::record(vec![("x", Field::required(Type::Basic(0)))], true);
        for candidate in [
            Type::Bottom,
            Type::Basic(0),
            record.clone(),
            record.clone().complement(),
            Type::Top,
        ] {
            let positive = candidate.clone().and(record.clone());
            assert_eq!(
                positive.is_subtype_on(&Type::Bottom, &values),
                candidate.is_subtype_on(&record.clone().complement(), &values)
            );
            let negative = candidate.clone().complement().and(record.clone());
            assert_eq!(
                negative.is_subtype_on(&Type::Bottom, &values),
                record.is_subtype_on(&candidate, &values)
            );
        }
        assert!(Type::Basic(0).is_subtype_on(&record.complement(), &values));
    }

    #[test]
    fn record_protected_variables_remain_shared_after_candidate_substitution() {
        let values = values();
        let one = |ty| Type::record(vec![("x", Field::required(ty))], false);
        let subject = one(Type::Var(0));
        let target = one(Type::Var(1));
        for (replacement, expected) in [
            (Type::Bottom, true),
            (Type::Basic(0), false),
            (Type::Var(1), true),
            (Type::Top, false),
        ] {
            // Only A is substituted; B remains universally interpreted by tags.
            assert_eq!(
                subject
                    .substitute(&[(0, replacement)])
                    .is_subtype_on(&target, &values),
                expected
            );
        }
    }

    #[test]
    fn record_substitution_is_simultaneous_and_preserves_nested_tags() {
        let original = Type::Var(0).and(Type::record(
            vec![("x", Field::required(Type::Var(1)))],
            false,
        ));
        let swapped = original.substitute(&[(0, Type::Var(1)), (1, Type::Var(0))]);
        let expected = Type::Var(1).and(Type::record(
            vec![("x", Field::required(Type::Var(0)))],
            false,
        ));
        assert_eq!(swapped, expected);
        let leaf = Value {
            tags: 1,
            kind: ValueKind::Basic(0),
        };
        let inner = Value {
            tags: 2,
            kind: ValueKind::Record(vec![("x", leaf)]),
        };
        assert!(swapped.contains(&inner));
        assert!(!original.contains(&inner));
        let outer = Type::record(vec![("y", Field::required(swapped))], false);
        for tags in 0..4 {
            assert!(outer.contains(&Value {
                tags,
                kind: ValueKind::Record(vec![("y", inner.clone())])
            }));
        }
    }
}
