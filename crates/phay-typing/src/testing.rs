//! Test types, generators, adversarial fixtures, and comparison helpers.

use crate::bdd::Bdd;
use crate::types::{
    ArrowAtom, DefSource, Dnfs, ProductAtom, TypeBasic, TypeConfig, TypeContext, TypeDefId,
    TypeVar, VarSource,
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
    ctx.basics.node_count() + ctx.products.node_count() + ctx.arrows.node_count()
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
/// **stronger** than semantic equality: a product or arrow atom is opaque to
/// the BDD layer, so semantically equal types can differ structurally. For
/// example `bottom` and `product(bottom, top)` are both empty, and `top` and
/// `not(product(bottom, top))` are both the universal type, yet neither pair
/// is structurally equal. Use mutual [`TypeContext::is_subtype`] when
/// semantic equality is what matters.
///
/// Field normalization removes lazy unions, but product and arrow atoms can
/// still contain equivalent component types with different handles. Those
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
