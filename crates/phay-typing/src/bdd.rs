//! Binary decision diagrams (BDDs), used by this crate to represent Boolean
//! combinations of types.
//!
//! Users work with types through [`Dnfs`](crate::types::Dnfs). Internally, these
//! types use BDDs to represent unions, intersections, and complements.
//!
//! A type describes a set of possible values. Asking whether a value belongs to
//! a type is a Boolean question, so combinations of types correspond to Boolean
//! formulas. For example, a value belongs to `Integer | String` when it is an
//! integer OR a string. It belongs to `Integer & ~Zero` when it is an integer
//! AND NOT zero. Union corresponds to OR, intersection to AND, complement to
//! NOT, and difference to `A AND NOT B`.
//!
//! A BDD represents these formulas. Supply individual conditions, called
//! **atoms**, to a [`BddContext`], then combine them with its Boolean operations.
//! Each expression is represented by a [`Bdd`] handle. In the type system, an
//! atom can stand for a basic type, a pair type, a function type, a type variable,
//! or a reference to a definition. The BDD API itself is generic: it can also
//! represent Boolean conditions unrelated to types.
//!
//! Atoms are treated as independent conditions. For example, atoms named
//! `Integer` and `Number` do not imply that every integer is a number. For
//! comparisons that account for type relationships, use
//! [`TypeContext`](crate::types::TypeContext) instead.
//!
//! # Comparing and inspecting expressions
//!
//! Equal handles identify the same stored expression, but different handles
//! can describe the same Boolean condition. To check whether two expressions
//! give the same result for every assignment of their atoms, compare their
//! handles after [`normalizing`](BddContext::normalize) both in the same context.
//! Normalization can increase storage exponentially; use it only when needed.
//! Keep all handles in the context that created them.
//!
//! Use [`BddContext::display`] to view an expression as a formula, or
//! [`BddContext::tree`] to inspect its stored structure. Neither output is an
//! equality check.
//!
//! # Example
//!
//! Subtracting `a` from `a OR b` leaves exactly `b AND NOT a`:
//!
//! ```
//! use phay_typing::bdd::BddContext;
//!
//! let mut ctx = BddContext::new();
//! let a = ctx.atom("a");
//! let b = ctx.atom("b");
//! let either = ctx.union(a, b); // a OR b
//! let remaining = ctx.diff(either, a); // (a OR b) AND NOT a
//! let not_a = ctx.not(a);
//! let expected = ctx.intersect(b, not_a); // b AND NOT a
//! // Result: both expressions give the same Boolean result.
//! assert_eq!(ctx.normalize(remaining), ctx.normalize(expected));
//! ```

use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;

/// A copyable handle to a Boolean expression stored in a [`BddContext`].
///
/// Obtain handles from a context's constructors and Boolean operations. Copying
/// a handle does not copy its expression, and adding expressions to the context
/// does not invalidate existing handles. Use each handle only with the context
/// that created it.
///
/// Equality and hashing identify the stored representation, not every expression
/// with the same meaning. Different handles can describe conditions that give
/// the same result in every case. To compare meaning, first
/// [`normalize`](BddContext::normalize) both expressions in the same context,
/// then compare their handles.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Bdd(u32);

impl Bdd {
    /// Recognizes the reserved handles for bottom (0) and top (1).
    /// These handles have no row in the node arena.
    pub(crate) fn is_terminal(self) -> bool {
        self.0 < 2
    }
}

const TOP: Bdd = Bdd(1);
const BOTTOM: Bdd = Bdd(0);

/// A context-local index into the append-only atom vocabulary.
///
/// First registration fixes an atom's position in the decision order. Every
/// nonterminal child, including a lazy child, must have a larger atom index
/// than its parent; consumer atom values need not implement ordering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct AtomId(u32);

/// An immutable decision representing `(atom & high) | lazy | (~atom & low)`.
///
/// All children belong to the same context and are either terminals or rooted
/// at later atoms. The lazy alternative is independent of this node's atom,
/// not a third outcome of its test. Constructors reduce and reuse exact node
/// tuples, but do not identify every Boolean-equivalent representation.
#[derive(Clone, Copy, Debug)]
struct Node {
    atom: AtomId,
    high: Bdd,
    lazy: Bdd,
    low: Bdd,
}

/// The signed atoms on one root-to-top path: all positives and no negatives.
///
/// Paths can overlap, and shared subdiagrams can produce multiple paths with
/// different prefixes. For type atoms, reaching top is not a proof that the
/// conjunction contains values; consumers must still check their semantics.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct BddPath<A> {
    /// Atoms required to be true.
    pub(crate) positive: Vec<A>,
    /// Atoms required to be false.
    pub(crate) negative: Vec<A>,
}

/// Owns a suspended depth-first traversal of root-to-top conjunctions.
///
/// Pending branches share the current literal prefix rather than copying it.
/// LIFO traversal ensures each pending entry's ancestor prefix is still present
/// when that entry is popped. A shared subdiagram must be revisited for each
/// prefix; a global visited set would lose conjunctions.
///
/// Use the original context for every pull. Its immutable nodes and append-only
/// arenas allow additions between pulls without retaining a context borrow.
/// Cloning copies the frontier and prefix, not BDD nodes, so copies advance
/// independently. Exhaustive traversal can be exponential in the node count.
#[derive(Clone)]
pub(crate) struct BddPaths {
    /// LIFO frontier; each entry restores a prefix before applying its edge literal.
    pending: Vec<PendingPath>,
    /// Active prefix, retained across yields and truncated when a sibling resumes.
    literals: Vec<(AtomId, Polarity)>,
}

/// A branch to visit after restoring its ancestor literals.
#[derive(Clone, Copy)]
struct PendingPath {
    bdd: Bdd,
    /// Number of literals to retain before appending this entry's edge literal.
    prefix_len: usize,
    /// Absent for the root and lazy edges, which add no atom requirement.
    literal: Option<(AtomId, Polarity)>,
}

/// Whether a path requires an atom to hold or to be excluded.
#[derive(Clone, Copy)]
enum Polarity {
    Positive,
    Negative,
}

/// Selects binary semantics and distinguishes entries in the operation cache.
/// Difference is directional; its operand order must not be swapped.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Op {
    Union,
    Intersect,
    Diff,
}

/// Stores Boolean expressions and provides operations for combining them.
///
/// Use [`atom`](Self::atom) to register individual conditions of type `A`, then
/// combine their [`Bdd`] handles with [`union`](Self::union) (OR),
/// [`intersect`](Self::intersect) (AND), [`not`](Self::not) (NOT), or
/// [`diff`](Self::diff) (AND NOT). Equal atom values identify the same condition;
/// distinct atoms are treated as independent, regardless of what they represent.
///
/// All handles passed to an operation must belong to this context. Mixing
/// contexts is unsupported and not detected; it can produce incorrect results
/// or panic. Different stored expressions can mean the same thing; use
/// [`normalize`](Self::normalize) when comparing their Boolean meaning.
///
/// # Example
///
/// Build a condition that requires administrator status and excludes blocked users:
///
/// ```
/// use phay_typing::bdd::BddContext;
///
/// let mut ctx = BddContext::new();
/// let admin = ctx.atom("admin");
/// let blocked = ctx.atom("blocked");
/// let allowed = ctx.diff(admin, blocked); // admin AND NOT blocked
/// assert_eq!(ctx.display(allowed).to_string(), "admin & ~blocked");
/// ```
#[derive(Debug)]
pub struct BddContext<A> {
    /// Append-only atom values. Stable indexes define the decision order.
    atoms: Vec<A>,
    /// Immutable decision nodes: handle `n >= 2` refers to row `n - 2`.
    /// Appending never invalidates handles; terminals occupy no rows.
    nodes: Vec<Node>,
    /// Exact reduced node tuples mapped to their handles. Defines structural
    /// sharing, not Boolean equivalence between different tuples.
    unique: HashMap<(AtomId, Bdd, Bdd, Bdd), Bdd>,
    /// Completed binary results keyed by operation and ordered operand handles.
    /// Immutable nodes keep these results valid as the context grows.
    computed: HashMap<(Op, Bdd, Bdd), Bdd>,
    /// Completed complements keyed by the original handle.
    not_cache: HashMap<Bdd, Bdd>,
    /// Completed canonical binary forms keyed by the original handle.
    normalized: HashMap<Bdd, Bdd>,
}

impl<A> Default for BddContext<A> {
    fn default() -> Self {
        BddContext {
            atoms: Vec::new(),
            nodes: Vec::new(),
            unique: HashMap::new(),
            computed: HashMap::new(),
            not_cache: HashMap::new(),
            normalized: HashMap::new(),
        }
    }
}

impl<A> BddContext<A> {
    /// Creates a context with no registered atoms or stored decision nodes.
    ///
    /// The constant expressions [`top`](Self::top) (true) and
    /// [`bottom`](Self::bottom) (false) are available immediately. This is
    /// equivalent to [`Default::default`].
    pub fn new() -> Self {
        BddContext {
            atoms: Vec::new(),
            nodes: Vec::new(),
            unique: HashMap::new(),
            computed: HashMap::new(),
            not_cache: HashMap::new(),
            normalized: HashMap::new(),
        }
    }

    /// Returns the expression that is always true, also called **top**.
    ///
    /// It matches every assignment of the atoms. Combining an expression with
    /// top using OR gives top; combining it with top using AND leaves it unchanged.
    pub fn top(&self) -> Bdd {
        TOP
    }

    /// Returns the expression that is always false, also called **bottom**.
    ///
    /// It matches no assignment of the atoms. Combining an expression with
    /// bottom using OR leaves it unchanged; combining it with bottom using AND
    /// gives bottom.
    pub fn bottom(&self) -> Bdd {
        BOTTOM
    }

    /// Returns the condition tested at the root of a stored expression.
    ///
    /// Use this with [`high`](Self::high), [`low`](Self::low), and
    /// [`lazy`](Self::lazy) to inspect an expression's structure. Each decision
    /// node represents:
    ///
    /// ```text
    /// (atom AND high) OR lazy OR (NOT atom AND low)
    /// ```
    ///
    /// The lazy branch contributes regardless of the atom's value. In particular,
    /// the high and low branches alone are not necessarily the complete results
    /// for true and false assignments of the atom.
    ///
    /// `bdd` must belong to this context. Before inspecting a node, compare its
    /// handle with [`top`](Self::top) and [`bottom`](Self::bottom): those constant
    /// expressions, called **terminals**, do not test an atom or have branches.
    ///
    /// # Example
    ///
    /// Inspect a union whose lazy alternative can match independently of its
    /// root atom:
    ///
    /// ```
    /// use phay_typing::bdd::BddContext;
    ///
    /// let mut ctx = BddContext::new();
    /// let a = ctx.atom("a");
    /// let b = ctx.atom("b");
    /// let either = ctx.union(a, b); // a OR b
    /// assert_eq!(ctx.node_atom(either), &"a");
    /// assert_eq!(ctx.high(either), ctx.top()); // a being true is sufficient.
    /// assert_eq!(ctx.lazy(either), b); // b can match whether a is true or false.
    /// assert_eq!(ctx.low(either), ctx.bottom()); // No additional low alternative.
    /// ```
    ///
    /// # Panics
    ///
    /// Panics if `bdd` is top or bottom.
    pub fn node_atom(&self, bdd: Bdd) -> &A {
        &self.atoms[self.nodes[index(bdd)].atom.0 as usize]
    }

    /// Returns the stored branch guarded by the root atom being true.
    ///
    /// With the root atom set to true, the whole node means `high OR lazy`,
    /// not just `high`. See [`node_atom`](Self::node_atom) for how the branches
    /// combine. `bdd` must belong to this context.
    ///
    /// # Panics
    ///
    /// Panics if `bdd` is [`top`](Self::top) or [`bottom`](Self::bottom).
    pub fn high(&self, bdd: Bdd) -> Bdd {
        self.nodes[index(bdd)].high
    }

    /// Returns the stored branch guarded by the root atom being false.
    ///
    /// With the root atom set to false, the whole node means `low OR lazy`,
    /// not just `low`. See [`node_atom`](Self::node_atom) for how the branches
    /// combine. `bdd` must belong to this context.
    ///
    /// # Panics
    ///
    /// Panics if `bdd` is [`top`](Self::top) or [`bottom`](Self::bottom).
    pub fn low(&self, bdd: Bdd) -> Bdd {
        self.nodes[index(bdd)].low
    }

    /// Returns the alternative that applies regardless of the root atom's value.
    ///
    /// This **lazy branch** is combined with OR, not selected by a third possible
    /// atom value. If it is true, the whole node is true whether the atom is true
    /// or false. A bottom lazy branch contributes nothing. See
    /// [`node_atom`](Self::node_atom) for how the branches combine.
    /// `bdd` must belong to this context.
    ///
    /// # Panics
    ///
    /// Panics if `bdd` is [`top`](Self::top) or [`bottom`](Self::bottom).
    pub fn lazy(&self, bdd: Bdd) -> Bdd {
        self.nodes[index(bdd)].lazy
    }

    /// Returns the total number of decision nodes stored in this context.
    ///
    /// Use this to track node allocation, not the size of one expression. Shared
    /// nodes count once, and the constant expressions top and bottom are excluded.
    /// Nodes remain counted even after callers stop using their handles.
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Reconstructs `(condition & high) | lazy | (~condition & low)` after a rewrite.
    ///
    /// All inputs must be valid diagrams from this context, but rewriting can
    /// change the condition's atom order relative to the children. The condition
    /// may also be a terminal or compound expression, not just a positive atom.
    ///
    /// Direct node construction is valid only for a positive atom whose children
    /// all follow it in the atom order. That fast path retains lazy sharing.
    /// Otherwise Boolean operations restore order; passing the rewritten parts
    /// directly to `mk_node_id` could violate its ordering precondition.
    pub(crate) fn rebuild_node(&mut self, condition: Bdd, high: Bdd, lazy: Bdd, low: Bdd) -> Bdd {
        if condition == TOP {
            return self.apply(Op::Union, high, lazy);
        }
        if condition == BOTTOM {
            return self.apply(Op::Union, low, lazy);
        }
        let node = self.nodes[index(condition)];
        if node.high == TOP
            && node.lazy == BOTTOM
            && node.low == BOTTOM
            && self.child_after(node.atom, high)
            && self.child_after(node.atom, lazy)
            && self.child_after(node.atom, low)
        {
            return self.mk_node_id(node.atom, high, lazy, low);
        }
        let positive = self.apply(Op::Intersect, condition, high);
        let negative = self.apply(Op::Diff, low, condition);
        let with_lazy = self.apply(Op::Union, positive, lazy);
        self.apply(Op::Union, with_lazy, negative)
    }

    /// Creates a cursor over the structural conjunctions of `root`.
    ///
    /// `root` must belong to this context. Pulls visit high, lazy, then low:
    /// high requires the atom, low excludes it, and lazy adds no requirement.
    /// The cursor does not normalize or allocate BDD nodes. See [`BddPaths`]
    /// for the prefix-sharing invariant and rules for resuming traversal.
    pub(crate) fn paths(&self, root: Bdd) -> BddPaths {
        BddPaths {
            pending: vec![PendingPath {
                bdd: root,
                prefix_len: 0,
                literal: None,
            }],
            literals: Vec::new(),
        }
    }

    /// Advances a cursor from this context to its next root-to-top conjunction.
    ///
    /// Top yields the active prefix; bottom contributes no conjunction. An empty
    /// prefix at top is an unconditional alternative. `None` means the frontier
    /// is exhausted and remains exhausted on later pulls.
    ///
    /// Atom values are cloned into the result so callers can use it while
    /// appending to the context. Results need not be disjoint or deduplicated.
    pub(crate) fn next_path(&self, paths: &mut BddPaths) -> Option<BddPath<A>>
    where
        A: Clone,
    {
        while let Some(pending) = paths.pending.pop() {
            paths.literals.truncate(pending.prefix_len);
            if let Some(literal) = pending.literal {
                paths.literals.push(literal);
            }
            if pending.bdd == BOTTOM {
                continue;
            }
            if pending.bdd == TOP {
                let mut positive = Vec::new();
                let mut negative = Vec::new();
                for &(atom, polarity) in &paths.literals {
                    let atom = self.atoms[atom.0 as usize].clone();
                    match polarity {
                        Polarity::Positive => positive.push(atom),
                        Polarity::Negative => negative.push(atom),
                    }
                }
                return Some(BddPath { positive, negative });
            }

            let node = self.nodes[index(pending.bdd)];
            let prefix_len = paths.literals.len();
            // The frontier is LIFO: push low first to visit high, lazy, then low.
            paths.pending.push(PendingPath {
                bdd: node.low,
                prefix_len,
                literal: Some((node.atom, Polarity::Negative)),
            });
            paths.pending.push(PendingPath {
                bdd: node.lazy,
                prefix_len,
                literal: None,
            });
            paths.pending.push(PendingPath {
                bdd: node.high,
                prefix_len,
                literal: Some((node.atom, Polarity::Positive)),
            });
        }
        None
    }

    /// Appends a node and assigns a stable handle, reserving 0 and 1 for terminals.
    /// Callers must handle reductions, ordering, and tuple reuse before allocation.
    fn push(&mut self, node: Node) -> Bdd {
        debug_assert!(self.nodes.len() < (u32::MAX - 2) as usize);
        let id = Bdd(self.nodes.len() as u32 + 2);
        self.nodes.push(node);
        id
    }

    /// Returns the union of `u` and `v` (Boolean OR): true when either expression
    /// is true, including both.
    ///
    /// Both handles must belong to this context. The input expressions remain
    /// unchanged and their handles stay valid.
    pub fn union(&mut self, u: Bdd, v: Bdd) -> Bdd {
        self.apply(Op::Union, u, v)
    }

    /// Returns the intersection of `u` and `v` (Boolean AND): true only when both
    /// expressions are true.
    ///
    /// Both handles must belong to this context. Distinct atoms are not
    /// assumed to exclude one another, so their intersection need not be false.
    pub fn intersect(&mut self, u: Bdd, v: Bdd) -> Bdd {
        self.apply(Op::Intersect, u, v)
    }

    /// Returns the difference of `u` and `v` (Boolean AND NOT): true when `u` is
    /// true and `v` is false.
    ///
    /// Use this to exclude one condition from another. Reversing the operands
    /// can change the result. Both handles must belong to this context.
    pub fn diff(&mut self, u: Bdd, v: Bdd) -> Bdd {
        self.apply(Op::Diff, u, v)
    }

    /// Returns the complement of `u` (Boolean NOT): true exactly when `u` is false.
    ///
    /// This negates the whole expression, not each atom separately.
    /// `u` must belong to this context.
    pub fn not(&mut self, u: Bdd) -> Bdd {
        if u == TOP {
            return BOTTOM;
        }
        if u == BOTTOM {
            return TOP;
        }
        if let Some(&result) = self.not_cache.get(&u) {
            return result;
        }
        let node = self.nodes[index(u)];
        // Lazy applies to both outcomes, so negate each complete outcome.
        let high = self.apply(Op::Union, node.high, node.lazy);
        let low = self.apply(Op::Union, node.low, node.lazy);
        let high = self.not(high);
        let low = self.not(low);
        let result = self.mk_node_id(node.atom, high, BOTTOM, low);
        self.not_cache.insert(u, result);
        result
    }

    /// Returns an equivalent BDD whose structure is unique within this context.
    ///
    /// # Why BDDs are not always normalized
    ///
    /// These BDDs can store an extra [`lazy`](Self::lazy) alternative alongside
    /// each decision's true and false branches. This keeps unions compact, but
    /// allows the same Boolean condition to have different stored structures.
    /// For example, `a OR b` can store `b` as a lazy alternative to `a`, or as
    /// the branch used when `a` is false. Both mean the same thing, but their
    /// handles can differ.
    ///
    /// # What changes structurally
    ///
    /// A lazy alternative contributes whether the tested atom is true or false.
    /// Normalization combines it with both the high and low branches, then
    /// normalizes those branches in turn. Every lazy branch in the result is
    /// bottom, leaving only true/false decisions. Redundant decisions are removed
    /// and identical subexpressions share nodes. This is a **reduced ordered
    /// binary BDD**: with this context's fixed atom order, each Boolean condition
    /// has one normalized representation.
    ///
    /// For a node testing `a`, the union `a OR b` can change like this:
    ///
    /// ```text
    /// Before: high = true, lazy = b,     low = false
    /// After:  high = true, lazy = false, low = b
    /// ```
    ///
    /// # When to use it
    ///
    /// Normalize both expressions before comparing their handles for Boolean
    /// equivalence. The normalized handles are equal exactly when the expressions
    /// give the same result for every assignment of their atoms. You can also
    /// normalize before inspecting an expression if you need only true/false
    /// branches, without lazy alternatives.
    ///
    /// Ordinary Boolean operations do not require normalized inputs.
    /// Normalization can increase storage exponentially, so it is not a routine
    /// cleanup step or a way to guarantee smaller expressions. It builds or
    /// reuses a normalized representation; it does not change the original
    /// expression or reclaim its nodes. Existing handles remain valid.
    /// `u` must belong to this context.
    ///
    /// Atoms are still treated as independent. Normalization does not account
    /// for relationships between types represented by those atoms. To check
    /// whether types describe the same values, use
    /// [`TypeContext::is_equivalent`](crate::types::TypeContext::is_equivalent).
    ///
    /// # Example
    ///
    /// Negating an expression twice preserves its meaning, even if its stored
    /// representation changes:
    ///
    /// ```
    /// use phay_typing::bdd::BddContext;
    ///
    /// let mut ctx = BddContext::new();
    /// let a = ctx.atom("a");
    /// let b = ctx.atom("b");
    /// let either = ctx.union(a, b); // a OR b
    /// let neither = ctx.not(either); // NOT (a OR b)
    /// let twice_negated = ctx.not(neither); // NOT NOT (a OR b)
    /// let normalized = ctx.normalize(either);
    /// // Result: equivalent expressions have the same normalized handle.
    /// assert_eq!(normalized, ctx.normalize(twice_negated));
    /// // The root tests a: true succeeds, false requires b, and nothing is lazy.
    /// assert_eq!(ctx.high(normalized), ctx.top());
    /// assert_eq!(ctx.low(normalized), b);
    /// assert_eq!(ctx.lazy(normalized), ctx.bottom());
    /// ```
    pub fn normalize(&mut self, u: Bdd) -> Bdd {
        if u.is_terminal() {
            return u;
        }
        if let Some(&result) = self.normalized.get(&u) {
            return result;
        }
        let node = self.nodes[index(u)];
        let high = self.apply(Op::Union, node.high, node.lazy);
        let low = self.apply(Op::Union, node.low, node.lazy);
        let high = self.normalize(high);
        let low = self.normalize(low);
        let result = self.mk_node_id(node.atom, high, BOTTOM, low);
        self.normalized.insert(u, result);
        result
    }

    /// Combines ordered diagrams, retaining lazy alternatives where possible.
    ///
    /// Both inputs must belong to this context. Handle terminals before indexing
    /// nodes. For remaining pairs, recurse at the earlier root atom and rebuild
    /// through `mk_node_id`, whose children must remain later in the atom order.
    /// The cache uses the exact ordered `(op, u, v)` handles; in particular,
    /// difference is not commutative.
    ///
    /// Union can retain an independent alternative in a lazy branch. Intersection
    /// keeps the lazy/lazy term shared, while accounting for cross terms in the
    /// ordinary branches. Difference distributes over an earlier left root's
    /// union, but materializes lazy alternatives for equal or earlier right roots.
    /// These cases avoid forced distribution where possible; they do not make
    /// every operation linear or normalize the result.
    ///
    /// The formulas start from [the covariance primer], Section 4.3, with the
    /// lazier intersection/difference cases from [the Elixir article] after its
    /// March 18, 2026 correction.
    ///
    /// [the covariance primer]: https://www.irif.fr/~gc/papers/covcon-again.pdf
    /// [the Elixir article]: https://elixir-lang.org/blog/2025/12/02/lazier-bdds-for-set-theoretic-types/
    fn apply(&mut self, op: Op, u: Bdd, v: Bdd) -> Bdd {
        match op {
            Op::Union => {
                if u == TOP || v == TOP {
                    return TOP;
                }
                if u == BOTTOM {
                    return v;
                }
                if v == BOTTOM {
                    return u;
                }
            }
            Op::Intersect => {
                if u == BOTTOM || v == BOTTOM {
                    return BOTTOM;
                }
                if u == TOP {
                    return v;
                }
                if v == TOP {
                    return u;
                }
            }
            Op::Diff => {
                if v == TOP {
                    return BOTTOM;
                }
                if u == BOTTOM {
                    return BOTTOM;
                }
                if v == BOTTOM {
                    return u;
                }
                if u == TOP {
                    return self.not(v);
                }
            }
        }
        if let Some(&result) = self.computed.get(&(op, u, v)) {
            return result;
        }
        // Terminal handles have no arena rows; only nonterminal pairs reach here.
        let n1 = self.nodes[index(u)];
        let n2 = self.nodes[index(v)];
        let result = match op {
            Op::Union => match n1.atom.cmp(&n2.atom) {
                Ordering::Equal => {
                    let high = self.apply(op, n1.high, n2.high);
                    let lazy = self.apply(op, n1.lazy, n2.lazy);
                    let low = self.apply(op, n1.low, n2.low);
                    self.mk_node_id(n1.atom, high, lazy, low)
                }
                Ordering::Less => {
                    let lazy = self.apply(op, n1.lazy, v);
                    self.mk_node_id(n1.atom, n1.high, lazy, n1.low)
                }
                Ordering::Greater => {
                    let lazy = self.apply(op, u, n2.lazy);
                    self.mk_node_id(n2.atom, n2.high, lazy, n2.low)
                }
            },
            Op::Intersect => match n1.atom.cmp(&n2.atom) {
                Ordering::Equal => {
                    // Both lazy alternatives apply regardless of this atom.
                    // Share their intersection instead of duplicating it into
                    // high and low; the other combinations still need cross terms.
                    let high2 = self.apply(Op::Union, n2.high, n2.lazy);
                    let low2 = self.apply(Op::Union, n2.low, n2.lazy);
                    let high = self.apply(op, n1.high, high2);
                    let high_cross = self.apply(op, n1.lazy, n2.high);
                    let high = self.apply(Op::Union, high, high_cross);
                    let lazy = self.apply(op, n1.lazy, n2.lazy);
                    let low = self.apply(op, n1.low, low2);
                    let low_cross = self.apply(op, n1.lazy, n2.low);
                    let low = self.apply(Op::Union, low, low_cross);
                    self.mk_node_id(n1.atom, high, lazy, low)
                }
                Ordering::Less => {
                    let high = self.apply(op, n1.high, v);
                    let lazy = self.apply(op, n1.lazy, v);
                    let low = self.apply(op, n1.low, v);
                    self.mk_node_id(n1.atom, high, lazy, low)
                }
                Ordering::Greater => {
                    let high = self.apply(op, u, n2.high);
                    let lazy = self.apply(op, u, n2.lazy);
                    let low = self.apply(op, u, n2.low);
                    self.mk_node_id(n2.atom, high, lazy, low)
                }
            },
            Op::Diff => match n1.atom.cmp(&n2.atom) {
                Ordering::Equal => {
                    let high1 = self.apply(Op::Union, n1.high, n1.lazy);
                    let high2 = self.apply(Op::Union, n2.high, n2.lazy);
                    let low1 = self.apply(Op::Union, n1.low, n1.lazy);
                    let low2 = self.apply(Op::Union, n2.low, n2.lazy);
                    let high = self.apply(op, high1, high2);
                    let low = self.apply(op, low1, low2);
                    self.mk_node_id(n1.atom, high, BOTTOM, low)
                }
                Ordering::Less => {
                    // Each left alternative can subtract v independently.
                    // Since v's root is later, retaining the lazy alternative
                    // also preserves atom order without duplicating it.
                    let high = self.apply(op, n1.high, v);
                    let lazy = self.apply(op, n1.lazy, v);
                    let low = self.apply(op, n1.low, v);
                    self.mk_node_id(n1.atom, high, lazy, low)
                }
                Ordering::Greater => {
                    let high2 = self.apply(Op::Union, n2.high, n2.lazy);
                    let low2 = self.apply(Op::Union, n2.low, n2.lazy);
                    let high = self.apply(op, u, high2);
                    let low = self.apply(op, u, low2);
                    self.mk_node_id(n2.atom, high, BOTTOM, low)
                }
            },
        };
        self.computed.insert((op, u, v), result);
        result
    }

    /// Reduces a decision for an interned atom and reuses an identical stored tuple.
    ///
    /// A top lazy branch makes the whole expression top. If high equals low,
    /// the test is redundant, but the lazy alternative must still be included:
    /// return `high | lazy`, not just `high`.
    ///
    /// If the decision survives, every nonterminal child must have a later root
    /// atom; the debug assertion checks this but does not replace the caller's
    /// obligation. Children must already be ordered diagrams from this context.
    /// These local reductions and tuple reuse do not imply full normalization.
    fn mk_node_id(&mut self, atom: AtomId, high: Bdd, lazy: Bdd, low: Bdd) -> Bdd {
        if lazy == TOP {
            return TOP;
        }
        if high == low {
            return self.apply(Op::Union, high, lazy);
        }
        debug_assert!(
            self.child_after(atom, high)
                && self.child_after(atom, lazy)
                && self.child_after(atom, low)
        );
        if let Some(&existing) = self.unique.get(&(atom, high, lazy, low)) {
            return existing;
        }
        let id = self.push(Node {
            atom,
            high,
            lazy,
            low,
        });
        self.unique.insert((atom, high, lazy, low), id);
        id
    }

    /// Accepts terminals or children whose root atom follows `atom`.
    /// Assumes the child already belongs to this context and is internally ordered;
    /// checking its root is then sufficient to attach it below this decision.
    fn child_after(&self, atom: AtomId, child: Bdd) -> bool {
        child.is_terminal() || self.nodes[index(child)].atom > atom
    }

    /// Renders a context-local diagram with caller-provided atom labels.
    /// Used by type rendering to supply labels for structured atoms. Labels are
    /// inserted verbatim; this neither changes nodes nor normalizes the diagram.
    pub(crate) fn format_with<F: Fn(&A) -> String>(&self, bdd: Bdd, format_atom: F) -> String {
        self.render(bdd, Prec::Union, &format_atom)
    }

    /// Renders under the enclosing operator's precedence, grouping unions when
    /// needed inside intersections. Shared subdiagrams are rendered per occurrence,
    /// so the output can be exponentially larger than the stored graph.
    fn render<F: Fn(&A) -> String>(&self, bdd: Bdd, prec: Prec, format_atom: &F) -> String {
        if bdd == TOP {
            return "⊤".to_string();
        }
        if bdd == BOTTOM {
            return "⊥".to_string();
        }
        let node = self.nodes[index(bdd)];
        let text = format_atom(&self.atoms[node.atom.0 as usize]);
        let mut parts: Vec<String> = Vec::new();
        if node.high != BOTTOM {
            parts.push(if node.high == TOP {
                text.clone()
            } else if node.low == TOP {
                // With low = top, the ~atom term makes high's guard redundant:
                // (atom & high) | ~atom = high | ~atom.
                self.render(node.high, Prec::Union, format_atom)
            } else {
                format!(
                    "{text} & {}",
                    self.render(node.high, Prec::Intersect, format_atom)
                )
            });
        }
        if node.lazy != BOTTOM {
            parts.push(self.render(node.lazy, Prec::Union, format_atom));
        }
        if node.low != BOTTOM {
            parts.push(if node.low == TOP {
                format!("~{text}")
            } else if node.high == TOP {
                // With high = top, the atom term makes low's guard redundant:
                // atom | (~atom & low) = atom | low.
                self.render(node.low, Prec::Union, format_atom)
            } else {
                format!(
                    "~{text} & {}",
                    self.render(node.low, Prec::Intersect, format_atom)
                )
            });
        }
        debug_assert!(!parts.is_empty());
        let joined = parts.join(" | ");
        if parts.len() > 1 && prec > Prec::Union {
            format!("({joined})")
        } else {
            joined
        }
    }

    /// Renders stored structure with caller-provided labels.
    ///
    /// Removes the final newline added by the subtree helpers; atom labels are
    /// inserted verbatim.
    /// Branches appear in high/lazy/low order with `1`/`?`/`0` markers. Bottom
    /// children are omitted, but a bottom root still prints `⊥`. Shared nodes
    /// are expanded per occurrence, not collapsed through a visited set.
    pub(crate) fn format_tree_with<F: Fn(&A) -> String>(&self, bdd: Bdd, format_atom: F) -> String {
        let mut out = String::new();
        self.push_tree(bdd, 0, &format_atom, &mut out);
        out.pop();
        out
    }

    /// Appends a complete subtree, starting with indentation before the root label.
    /// `indent` counts two-space levels, not individual spaces.
    fn push_tree<F: Fn(&A) -> String>(
        &self,
        bdd: Bdd,
        indent: usize,
        format_atom: &F,
        out: &mut String,
    ) {
        push_indent(out, indent);
        self.push_label(bdd, indent, format_atom, out);
    }

    /// Appends a label and newline after an already-written indentation or edge marker.
    /// Child lines add one indent level and their marker before recursing here;
    /// going through `push_tree` would incorrectly insert indentation after the marker.
    fn push_label<F: Fn(&A) -> String>(
        &self,
        bdd: Bdd,
        indent: usize,
        format_atom: &F,
        out: &mut String,
    ) {
        if bdd == TOP {
            out.push_str("⊤\n");
            return;
        }
        if bdd == BOTTOM {
            out.push_str("⊥\n");
            return;
        }
        let node = self.nodes[index(bdd)];
        out.push_str(&format_atom(&self.atoms[node.atom.0 as usize]));
        out.push('\n');
        for (marker, child) in [('1', node.high), ('?', node.lazy), ('0', node.low)] {
            if child == BOTTOM {
                continue;
            }
            push_indent(out, indent + 1);
            out.push(marker);
            out.push(' ');
            self.push_label(child, indent + 1, format_atom, out);
        }
    }
}

impl<A: Eq> BddContext<A> {
    /// Returns an expression representing one basic Boolean condition.
    ///
    /// You choose how `A` describes the condition. Equal atom values reuse the
    /// same atom and handle within this context; distinct atoms are independent.
    /// Registering an atom does not evaluate it or infer relationships to others.
    ///
    /// ```
    /// use phay_typing::bdd::BddContext;
    ///
    /// let mut ctx = BddContext::new();
    /// let admin = ctx.atom("admin");
    /// assert_eq!(ctx.atom("admin"), admin); // The same condition, not a new one.
    /// assert_eq!(ctx.display(admin).to_string(), "admin");
    /// ```
    pub fn atom(&mut self, atom: A) -> Bdd {
        self.mk_node(atom, TOP, BOTTOM, BOTTOM)
    }

    /// Eliminates redundant decisions before registering their atom values.
    /// Skipping interning for an eliminated test avoids consuming an atom-order
    /// position. Surviving decisions must satisfy `mk_node_id`'s child-order rules.
    fn mk_node(&mut self, atom: A, high: Bdd, lazy: Bdd, low: Bdd) -> Bdd {
        if lazy == TOP {
            return TOP;
        }
        if high == low {
            return self.apply(Op::Union, high, lazy);
        }
        let atom = self.intern(atom);
        self.mk_node_id(atom, high, lazy, low)
    }

    /// Reuses an equal atom's index or appends a new atom at the end of the order.
    /// Existing indexes must never be reassigned: nodes and caches depend on them.
    /// Equality lookup avoids requiring `Hash` or `Ord` on consumer atom types.
    fn intern(&mut self, atom: A) -> AtomId {
        if let Some(id) = self.atoms.iter().position(|a| a == &atom) {
            return AtomId(id as u32);
        }
        let id = self.atoms.len() as u32;
        self.atoms.push(atom);
        AtomId(id)
    }
}

/// A Boolean-formula view of an expression, returned by [`BddContext::display`].
///
/// Use it with `{}` formatting, or call `.to_string()` for owned text. The view
/// borrows its context and formats atoms using their [`fmt::Display`]
/// implementations. See [`BddContext::display`] for notation and an example.
///
/// Shared portions of the expression are repeated in the output, so the text
/// can be exponentially larger than the stored expression. Matching text is
/// not a substitute for comparing normalized handles.
pub struct Rendered<'a, A> {
    ctx: &'a BddContext<A>,
    bdd: Bdd,
}

/// A tree view of stored expression structure, returned by [`BddContext::tree`].
///
/// Use it with `{}` formatting, or call `.to_string()` for owned text. The view
/// borrows its context and formats atoms using their [`fmt::Display`]
/// implementations. See [`BddContext::tree`] for branch labels and an example.
///
/// Shared portions appear once per occurrence, so the output can be much larger
/// than the stored expression. This is an inspection aid, not an equality check.
pub struct RenderedTree<'a, A> {
    ctx: &'a BddContext<A>,
    bdd: Bdd,
}

/// Binding strength of the operator surrounding a rendered subexpression.
/// Declaration order matters: `Union < Intersect` tells `render` when a union
/// needs parentheses to preserve its meaning inside an intersection.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum Prec {
    Union,
    Intersect,
}

impl<A: fmt::Display> BddContext<A> {
    /// Returns a view of `bdd` as a Boolean formula.
    ///
    /// Use the returned value with `{}` formatting or `.to_string()`. Atoms use
    /// their [`fmt::Display`] implementations. The notation is `|` for OR, `&`
    /// for AND, `~` for NOT, `⊤` for true, and `⊥` for false, with parentheses
    /// where needed.
    ///
    /// This is not a unique or necessarily shortest formula. Do not compare
    /// formatted text to decide Boolean equivalence; compare
    /// [`normalized`](Self::normalize) handles instead. Shared portions of the
    /// expression are repeated, so the text can be exponentially larger than
    /// the stored expression. `bdd` must belong to this context.
    ///
    /// ```
    /// use phay_typing::bdd::BddContext;
    ///
    /// let mut ctx = BddContext::new();
    /// let int = ctx.atom("Int");
    /// let string = ctx.atom("Str");
    /// let either = ctx.union(int, string); // Int OR Str
    /// assert_eq!(ctx.display(either).to_string(), "Int | Str");
    /// ```
    pub fn display(&self, bdd: Bdd) -> Rendered<'_, A> {
        Rendered { ctx: self, bdd }
    }

    /// Returns a tree view for inspecting the stored structure of `bdd`.
    ///
    /// Use the returned value with `{}` formatting or `.to_string()`. Each
    /// decision node shows its atom, followed by indented branches:
    /// - `1`: the high branch, guarded by the atom being true.
    /// - `0`: the low branch, guarded by the atom being false.
    /// - `?`: the lazy alternative, which applies regardless of the atom's value.
    ///
    /// `⊤` means true and `⊥` means false. Branches ending at false are omitted;
    /// an entirely false expression is shown as `⊥`. Atoms use their
    /// [`fmt::Display`] implementations.
    ///
    /// Shared portions appear once per occurrence, so the output can be much
    /// larger than the stored expression. Use this for inspection, not Boolean
    /// equivalence checking. `bdd` must belong to this context.
    ///
    /// ```
    /// use phay_typing::bdd::BddContext;
    ///
    /// let mut ctx = BddContext::new();
    /// let int = ctx.atom("Int");
    /// let string = ctx.atom("Str");
    /// let either = ctx.union(int, string); // Int OR Str; Str is a lazy alternative.
    /// assert_eq!(ctx.tree(either).to_string(), "Int\n  1 ⊤\n  ? Str\n    1 ⊤");
    /// ```
    pub fn tree(&self, bdd: Bdd) -> RenderedTree<'_, A> {
        RenderedTree { ctx: self, bdd }
    }
}

impl<A: fmt::Display> fmt::Display for Rendered<'_, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.ctx.format_with(self.bdd, |atom: &A| atom.to_string()))
    }
}

impl<A: fmt::Display> fmt::Display for RenderedTree<'_, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(
            &self
                .ctx
                .format_tree_with(self.bdd, |atom: &A| atom.to_string()),
        )
    }
}

/// Maps a nonterminal handle to its arena row, skipping reserved handles 0 and 1.
/// Callers must handle terminals first; the debug assertion only diagnoses
/// violations. Bounds and context membership must be ensured by the caller.
fn index(bdd: Bdd) -> usize {
    debug_assert!(!bdd.is_terminal());
    (bdd.0 - 2) as usize
}

/// Appends the tree renderer's two-space indentation unit once per nesting level.
fn push_indent(out: &mut String, indent: usize) {
    for _ in 0..indent {
        out.push_str("  ");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Atom {
        Int,
        Str,
        Bool,
    }

    impl fmt::Display for Atom {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(match self {
                Atom::Int => "Int",
                Atom::Str => "Str",
                Atom::Bool => "Bool",
            })
        }
    }

    fn assert_structurally_equal(ctx: &mut BddContext<Atom>, u: Bdd, v: Bdd) {
        let nu = ctx.normalize(u);
        let nv = ctx.normalize(v);
        assert_eq!(nu, nv);
    }

    fn paired_union(size: usize, blocked: bool) -> (BddContext<usize>, Bdd) {
        let mut ctx = BddContext::new();
        if blocked {
            for atom in 0..2 * size {
                ctx.atom(atom);
            }
        } else {
            for i in 0..size {
                ctx.atom(i);
                ctx.atom(size + i);
            }
        }
        let mut root = ctx.bottom();
        for i in (0..size).rev() {
            let a = ctx.atom(i);
            let b = ctx.atom(size + i);
            let pair = ctx.intersect(a, b);
            root = ctx.union(pair, root);
        }
        (ctx, root)
    }

    fn reachable_nodes<A>(ctx: &BddContext<A>, root: Bdd) -> usize {
        let mut seen = std::collections::HashSet::new();
        let mut pending = vec![root];
        while let Some(node) = pending.pop() {
            if node.is_terminal() || !seen.insert(node) {
                continue;
            }
            let node = &ctx.nodes[index(node)];
            pending.extend([node.high, node.lazy, node.low]);
        }
        seen.len()
    }

    #[test]
    fn adversarial_paired_unions_stay_linear_under_blocked_and_interleaved_orders() {
        // OR_i (a_i & b_i). Blocked ordering makes the ordinary reduced BDD
        // exponential, but the lazy representation and its n paths stay small.
        for size in [32, 128, 512] {
            for blocked in [false, true] {
                let (ctx, root) = paired_union(size, blocked);
                assert!(ctx.node_count() <= 4 * size);
                let before = ctx.node_count();
                let mut paths = ctx.paths(root);
                for i in 0..size {
                    assert_eq!(
                        ctx.next_path(&mut paths),
                        Some(BddPath {
                            positive: vec![i, size + i],
                            negative: vec![],
                        })
                    );
                    assert!(paths.pending.len() <= 4 * size);
                }
                assert_eq!(ctx.next_path(&mut paths), None);
                assert_eq!(ctx.node_count(), before);
            }
        }
    }

    #[test]
    fn adversarial_small_normalization_controls_demonstrate_exponential_growth() {
        // Deliberately normalize only small controls, never the large fixtures.
        for size in [4, 8, 12] {
            for blocked in [false, true] {
                let (mut ctx, root) = paired_union(size, blocked);
                let normalized = ctx.normalize(root);
                let expected = if blocked {
                    (1 << (size + 1)) - 2
                } else {
                    2 * size
                };
                assert_eq!(reachable_nodes(&ctx, normalized), expected);
                if !blocked {
                    let mut paths = ctx.paths(normalized);
                    let mut count = 0;
                    while ctx.next_path(&mut paths).is_some() {
                        count += 1;
                    }
                    // A small ordinary BDD can still have exponentially many
                    // disjoint paths; the unnormalized fixture has only size.
                    assert_eq!(count, (1 << size) - 1);
                }
            }
        }
    }

    #[test]
    fn adversarial_shared_prefixes_do_not_eagerly_enumerate_exponential_paths() {
        for depth in [32, 128, 512] {
            let mut ctx = BddContext::new();
            for atom in 0..=depth {
                ctx.atom(atom);
            }
            let mut root = ctx.atom(depth);
            // Each level offers high/lazy paths to the same tail: 2^depth paths
            // in a linear DAG. Pulling/cloning a prefix must not collect them all.
            for atom in (0..depth).rev() {
                root = ctx.mk_node(atom, root, root, ctx.bottom());
            }
            assert!(ctx.node_count() <= 2 * depth + 1);
            let before = ctx.node_count();
            let mut paths = ctx.paths(root);
            let first = ctx.next_path(&mut paths).unwrap();
            assert_eq!(first.positive, (0..=depth).collect::<Vec<_>>());
            let mut clone = paths.clone();
            let second = ctx.next_path(&mut paths).unwrap();
            assert_eq!(
                second.positive,
                (0..depth - 1).chain([depth]).collect::<Vec<_>>()
            );
            assert_eq!(ctx.next_path(&mut clone), Some(second));
            assert!(paths.pending.len() <= 2 * (depth + 1));
            assert_eq!(ctx.node_count(), before);
        }
    }

    #[test]
    fn terminals_are_distinct_and_stable() {
        let ctx: BddContext<Atom> = BddContext::new();
        assert_ne!(ctx.top(), ctx.bottom());
        assert_eq!(ctx.top(), ctx.top());
        assert_eq!(ctx.bottom(), ctx.bottom());
    }

    #[test]
    fn terminals_do_not_allocate_nodes() {
        let ctx: BddContext<Atom> = BddContext::new();
        let _ = (ctx.top(), ctx.bottom());
        assert!(ctx.nodes.is_empty());
        assert!(ctx.atoms.is_empty());
    }

    #[test]
    fn atom_node_branches_to_both_terminals() {
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        assert_ne!(int, ctx.top());
        assert_ne!(int, ctx.bottom());
        assert_eq!(ctx.node_atom(int), &Atom::Int);
        assert_eq!(ctx.high(int), ctx.top());
        assert_eq!(ctx.lazy(int), ctx.bottom());
        assert_eq!(ctx.low(int), ctx.bottom());
    }

    #[test]
    fn distinct_atoms_get_distinct_handles() {
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        let string = ctx.atom(Atom::Str);
        let boolean = ctx.atom(Atom::Bool);
        assert_ne!(int, string);
        assert_ne!(string, boolean);
        assert_ne!(int, boolean);
        assert_eq!(ctx.atoms.len(), 3);
        assert_eq!(ctx.nodes.len(), 3);
    }

    #[test]
    fn repeated_atoms_deduplicate_to_a_single_handle() {
        let mut ctx = BddContext::new();
        let first = ctx.atom(Atom::Int);
        let second = ctx.atom(Atom::Int);
        assert_eq!(first, second);
        assert_eq!(ctx.atoms.len(), 1);
        assert_eq!(ctx.nodes.len(), 1);
    }

    #[test]
    fn identical_internal_nodes_deduplicate() {
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        let string = ctx.atom(Atom::Str);
        let first = ctx.mk_node(Atom::Int, ctx.top(), string, ctx.bottom());
        let second = ctx.mk_node(Atom::Int, ctx.top(), string, ctx.bottom());
        assert_ne!(int, first);
        assert_eq!(first, second);
        assert_eq!(ctx.nodes.len(), 3);
    }

    #[test]
    fn redundant_node_collapses_to_its_branches() {
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        let nodes_before = ctx.nodes.len();
        let collapsed = ctx.mk_node(Atom::Str, int, ctx.bottom(), int);
        assert_eq!(collapsed, int);
        assert_eq!(ctx.nodes.len(), nodes_before);
        assert!(!ctx.atoms.contains(&Atom::Str));
    }

    #[test]
    fn equal_branches_collapse_to_their_union_with_the_pending_part() {
        // (atom ∧ x) ∪ lazy ∪ (¬atom ∧ x) = x ∪ lazy.
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        let string = ctx.atom(Atom::Str);
        let either = ctx.union(int, string);
        let collapsed = ctx.mk_node(Atom::Int, int, string, int);
        assert_eq!(collapsed, either);
    }

    #[test]
    fn top_pending_part_collapses_the_whole_node() {
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        let string = ctx.atom(Atom::Str);
        let node = ctx.mk_node(Atom::Int, int, ctx.top(), string);
        assert_eq!(node, ctx.top());
    }

    #[test]
    fn atoms_intern_in_first_use_order() {
        let mut ctx = BddContext::new();
        let _ = ctx.atom(Atom::Int);
        let _ = ctx.atom(Atom::Str);
        let _ = ctx.atom(Atom::Int);
        assert_eq!(ctx.atoms, vec![Atom::Int, Atom::Str]);
    }

    #[cfg(debug_assertions)]
    #[should_panic]
    #[test]
    fn out_of_order_nodes_are_rejected() {
        let mut ctx = BddContext::new();
        let string = ctx.atom(Atom::Str);
        let _ = ctx.mk_node(Atom::Int, ctx.top(), string, ctx.bottom());
    }

    fn three_atoms(ctx: &mut BddContext<Atom>) -> (Bdd, Bdd, Bdd) {
        (
            ctx.atom(Atom::Int),
            ctx.atom(Atom::Str),
            ctx.atom(Atom::Bool),
        )
    }

    fn all_paths<A: Clone>(ctx: &BddContext<A>, root: Bdd) -> Vec<BddPath<A>> {
        let mut cursor = ctx.paths(root);
        let mut result = Vec::new();
        while let Some(path) = ctx.next_path(&mut cursor) {
            result.push(path);
        }
        result
    }

    #[test]
    fn paths_of_terminals() {
        let ctx: BddContext<Atom> = BddContext::new();
        assert!(all_paths(&ctx, ctx.bottom()).is_empty());
        assert_eq!(
            all_paths(&ctx, ctx.top()),
            vec![BddPath {
                positive: vec![],
                negative: vec![],
            }]
        );
    }

    #[test]
    fn paths_record_literal_polarity() {
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        let not_int = ctx.not(int);
        assert_eq!(
            all_paths(&ctx, int),
            vec![BddPath {
                positive: vec![Atom::Int],
                negative: vec![],
            }]
        );
        assert_eq!(
            all_paths(&ctx, not_int),
            vec![BddPath {
                positive: vec![],
                negative: vec![Atom::Int],
            }]
        );
    }

    #[test]
    fn lazy_paths_do_not_add_the_current_atom() {
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        let string = ctx.atom(Atom::Str);
        let either = ctx.union(int, string);
        assert_eq!(
            all_paths(&ctx, either),
            vec![
                BddPath {
                    positive: vec![Atom::Int],
                    negative: vec![],
                },
                BddPath {
                    positive: vec![Atom::Str],
                    negative: vec![],
                },
            ]
        );
    }

    #[test]
    fn paths_cover_all_three_branches() {
        let mut ctx = BddContext::new();
        let (_, string, boolean) = three_atoms(&mut ctx);
        let root = ctx.mk_node(Atom::Int, string, boolean, ctx.top());
        assert_eq!(
            all_paths(&ctx, root),
            vec![
                BddPath {
                    positive: vec![Atom::Int, Atom::Str],
                    negative: vec![],
                },
                BddPath {
                    positive: vec![Atom::Bool],
                    negative: vec![],
                },
                BddPath {
                    positive: vec![],
                    negative: vec![Atom::Int],
                },
            ]
        );
    }

    #[test]
    fn nested_lazy_paths_keep_ancestor_literals() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let either = ctx.union(string, boolean);
        let both = ctx.intersect(int, either);
        assert_eq!(
            all_paths(&ctx, both),
            vec![
                BddPath {
                    positive: vec![Atom::Int, Atom::Str],
                    negative: vec![],
                },
                BddPath {
                    positive: vec![Atom::Int, Atom::Bool],
                    negative: vec![],
                },
            ]
        );
    }

    #[test]
    fn shared_subdiagrams_are_visited_under_each_prefix() {
        let mut ctx = BddContext::new();
        let _ = ctx.atom(Atom::Int);
        let string = ctx.atom(Atom::Str);
        let root = ctx.mk_node(Atom::Int, string, string, ctx.bottom());
        assert_eq!(
            all_paths(&ctx, root),
            vec![
                BddPath {
                    positive: vec![Atom::Int, Atom::Str],
                    negative: vec![],
                },
                BddPath {
                    positive: vec![Atom::Str],
                    negative: vec![],
                },
            ]
        );
    }

    #[test]
    fn path_traversal_does_not_allocate_nodes() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let either = ctx.union(int, string);
        let root = ctx.union(either, boolean);
        let before = ctx.node_count();
        let _ = all_paths(&ctx, root);
        assert_eq!(ctx.node_count(), before);
    }

    #[test]
    fn paths_can_resume_after_context_mutation() {
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        let string = ctx.atom(Atom::Str);
        let either = ctx.union(int, string);
        let mut cursor = ctx.paths(either);
        assert_eq!(
            ctx.next_path(&mut cursor),
            Some(BddPath {
                positive: vec![Atom::Int],
                negative: vec![],
            })
        );
        let boolean = ctx.atom(Atom::Bool);
        let _ = ctx.intersect(either, boolean);
        assert_eq!(
            ctx.next_path(&mut cursor),
            Some(BddPath {
                positive: vec![Atom::Str],
                negative: vec![],
            })
        );
        assert_eq!(ctx.next_path(&mut cursor), None);
    }

    #[test]
    fn cloned_paths_resume_independently() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let tail = ctx.union(string, boolean);
        let root = ctx.intersect(int, tail);
        let before = ctx.node_count();
        let mut first = ctx.paths(root);
        assert_eq!(
            ctx.next_path(&mut first),
            Some(BddPath {
                positive: vec![Atom::Int, Atom::Str],
                negative: vec![]
            })
        );
        let mut second = first.clone();
        let expected = Some(BddPath {
            positive: vec![Atom::Int, Atom::Bool],
            negative: vec![],
        });
        assert_eq!(ctx.next_path(&mut first), expected);
        assert_eq!(ctx.next_path(&mut first), None);
        assert_eq!(ctx.next_path(&mut second), expected);
        assert_eq!(ctx.next_path(&mut second), None);
        assert_eq!(ctx.node_count(), before);
    }

    #[test]
    fn union_with_top_and_bottom() {
        let mut ctx = BddContext::new();
        let (int, _, _) = three_atoms(&mut ctx);
        assert_eq!(ctx.union(int, ctx.bottom()), int);
        assert_eq!(ctx.union(ctx.bottom(), int), int);
        assert_eq!(ctx.union(int, ctx.top()), ctx.top());
        assert_eq!(ctx.union(ctx.top(), int), ctx.top());
        assert_eq!(ctx.union(ctx.top(), ctx.bottom()), ctx.top());
    }

    #[test]
    fn intersect_with_top_and_bottom() {
        let mut ctx = BddContext::new();
        let (int, _, _) = three_atoms(&mut ctx);
        assert_eq!(ctx.intersect(int, ctx.top()), int);
        assert_eq!(ctx.intersect(ctx.top(), int), int);
        assert_eq!(ctx.intersect(int, ctx.bottom()), ctx.bottom());
        assert_eq!(ctx.intersect(ctx.bottom(), int), ctx.bottom());
        assert_eq!(ctx.intersect(ctx.top(), ctx.bottom()), ctx.bottom());
    }

    #[test]
    fn union_parks_on_mismatched_heads() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let string_or_bool = ctx.union(string, boolean);
        let before = ctx.nodes.len();
        let either = ctx.union(int, string_or_bool);
        assert_eq!(ctx.nodes.len(), before + 1);
        assert_eq!(ctx.node_atom(either), &Atom::Int);
        assert_eq!(ctx.high(either), ctx.top());
        assert_eq!(ctx.lazy(either), string_or_bool);
        assert_eq!(ctx.low(either), ctx.bottom());
    }

    #[test]
    fn union_of_atoms_is_the_worked_example() {
        // The unequal-root rule yields (Int, Top, Str, Bottom).
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        let string = ctx.atom(Atom::Str);
        let union = ctx.union(int, string);
        assert_eq!(
            union,
            ctx.mk_node(Atom::Int, ctx.top(), string, ctx.bottom())
        );
        assert_eq!(ctx.nodes.len(), 3);
    }

    #[test]
    fn idempotence() {
        let mut ctx = BddContext::new();
        let (int, string, _) = three_atoms(&mut ctx);
        let either = ctx.union(int, string);
        assert_eq!(ctx.union(int, int), int);
        assert_eq!(ctx.intersect(int, int), int);
        // This simple union retains its lazy shape under self-intersection.
        let union = ctx.union(either, either);
        let intersect = ctx.intersect(either, either);
        assert_structurally_equal(&mut ctx, union, either);
        assert_structurally_equal(&mut ctx, intersect, either);
    }

    #[test]
    fn commutativity() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let both = ctx.intersect(int, string);
        assert_eq!(ctx.union(int, string), ctx.union(string, int));
        assert_eq!(ctx.intersect(int, string), ctx.intersect(string, int));
        assert_eq!(ctx.union(both, boolean), ctx.union(boolean, both));
    }

    #[test]
    fn associativity() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let int_or_string = ctx.union(int, string);
        let string_or_boolean = ctx.union(string, boolean);
        assert_eq!(
            ctx.union(int_or_string, boolean),
            ctx.union(int, string_or_boolean),
        );
        let int_and_string = ctx.intersect(int, string);
        let string_and_boolean = ctx.intersect(string, boolean);
        assert_eq!(
            ctx.intersect(int_and_string, boolean),
            ctx.intersect(int, string_and_boolean),
        );
    }

    #[test]
    fn absorption_laws() {
        let mut ctx = BddContext::new();
        let (int, string, _) = three_atoms(&mut ctx);
        let both = ctx.intersect(int, string);
        let either = ctx.union(int, string);
        assert_eq!(ctx.union(int, both), int);
        assert_eq!(ctx.intersect(int, either), int);
    }

    #[test]
    fn distributivity() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let string_or_boolean = ctx.union(string, boolean);
        let int_and_string = ctx.intersect(int, string);
        let int_and_boolean = ctx.intersect(int, boolean);
        assert_eq!(
            ctx.intersect(int, string_or_boolean),
            ctx.union(int_and_string, int_and_boolean),
        );
    }

    #[test]
    fn shortcuts_decide_without_allocating() {
        let mut ctx = BddContext::new();
        let (int, _, _) = three_atoms(&mut ctx);
        let nodes_before = ctx.nodes.len();
        assert_eq!(ctx.union(int, ctx.top()), ctx.top());
        assert_eq!(ctx.union(ctx.bottom(), int), int);
        assert_eq!(ctx.intersect(int, ctx.bottom()), ctx.bottom());
        assert_eq!(ctx.intersect(ctx.top(), int), int);
        assert_eq!(ctx.diff(int, ctx.top()), ctx.bottom());
        assert_eq!(ctx.diff(int, ctx.bottom()), int);
        assert_eq!(ctx.nodes.len(), nodes_before);
    }

    #[test]
    fn distinct_constructions_of_the_same_type_agree() {
        let mut ctx = BddContext::new();
        let (int, string, _) = three_atoms(&mut ctx);
        let union = ctx.union(int, string);
        assert_eq!(ctx.intersect(union, int), int);
    }

    #[test]
    fn atoms_stay_independent_variables() {
        // This layer treats Int and Str as independent propositions.
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        let string = ctx.atom(Atom::Str);
        let both = ctx.intersect(int, string);
        assert_ne!(both, ctx.bottom());
        assert_ne!(both, int);
        assert_ne!(both, string);
        assert_ne!(both, ctx.top());
        assert_eq!(ctx.node_atom(both), &Atom::Int);
        assert_eq!(ctx.high(both), string);
        assert_eq!(ctx.lazy(both), ctx.bottom());
        assert_eq!(ctx.low(both), ctx.bottom());
    }

    #[test]
    fn intersection_preserves_shared_pending_parts_on_equal_heads() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let either = ctx.union(int, string);
        let int_or_bool = ctx.union(int, boolean);
        let both = ctx.intersect(either, int_or_bool);
        assert_eq!(ctx.lazy(both), ctx.intersect(string, boolean));
        // (Int ∪ Str) ∩ (Int ∪ Bool) = Int ∪ (Str ∩ Bool).
        assert_eq!(show(&ctx, both), "Int | Str & Bool");
    }

    #[test]
    fn intersection_keeps_pending_parts_when_heads_differ() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let either = ctx.union(int, string);
        let both = ctx.intersect(either, boolean);
        assert_eq!(ctx.lazy(both), ctx.intersect(string, boolean));
    }

    #[test]
    fn difference_preserves_lazy_unions_when_the_left_head_comes_first() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let either = ctx.union(int, string);
        let without = ctx.diff(either, boolean);
        assert_eq!(ctx.lazy(without), ctx.diff(string, boolean));
        let not_boolean = ctx.not(boolean);
        let intersect = ctx.intersect(either, not_boolean);
        assert_structurally_equal(&mut ctx, without, intersect);
    }

    fn evaluate(ctx: &BddContext<u8>, root: Bdd, assignment: u8) -> bool {
        if root.is_terminal() {
            return root == ctx.top();
        }
        let node = ctx.nodes[index(root)];
        let positive = assignment & (1 << ctx.atoms[node.atom.0 as usize]) != 0;
        evaluate(ctx, if positive { node.high } else { node.low }, assignment)
            || evaluate(ctx, node.lazy, assignment)
    }

    #[test]
    fn rebuilding_nodes_preserves_lazy_sharing_and_restores_changed_atom_order() {
        let mut ctx = BddContext::new();
        let a = ctx.atom(0u8);
        let b = ctx.atom(1);
        let c = ctx.atom(2);
        let pending = ctx.union(b, c);
        let original = ctx.mk_node(0, b, pending, c);
        let before = ctx.node_count();
        assert_eq!(ctx.rebuild_node(a, b, pending, c), original);
        assert_eq!(ctx.node_count(), before);
        let compound = ctx.union(a, c);
        let choices = [ctx.bottom(), ctx.top(), a, b, c, pending, compound];
        for condition in choices {
            for high in choices {
                for lazy in [ctx.bottom(), pending] {
                    for low in choices {
                        let result = ctx.rebuild_node(condition, high, lazy, low);
                        for assignment in 0..8 {
                            let test = evaluate(&ctx, condition, assignment);
                            let expected = (test && evaluate(&ctx, high, assignment))
                                || evaluate(&ctx, lazy, assignment)
                                || (!test && evaluate(&ctx, low, assignment));
                            assert_eq!(evaluate(&ctx, result, assignment), expected);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn equal_root_intersection_preserves_lazy_and_cross_terms_and_memoizes_them() {
        let mut ctx = BddContext::new();
        let atoms: Vec<_> = (0u8..7).map(|atom| ctx.atom(atom)).collect();
        let left = ctx.mk_node(0, atoms[1], atoms[2], atoms[3]);
        let right = ctx.mk_node(0, atoms[4], atoms[5], atoms[6]);
        let result = ctx.intersect(left, right);
        assert_eq!(ctx.node_atom(result), &0);
        assert_eq!(ctx.lazy(result), ctx.intersect(atoms[2], atoms[5]));
        assert_ne!(ctx.high(result), ctx.bottom());
        assert_ne!(ctx.low(result), ctx.bottom());
        for assignment in 0..128 {
            assert_eq!(
                evaluate(&ctx, result, assignment),
                evaluate(&ctx, left, assignment) && evaluate(&ctx, right, assignment)
            );
        }
        let before = ctx.node_count();
        assert_eq!(ctx.intersect(left, right), result);
        assert_eq!(ctx.node_count(), before);
    }

    #[test]
    fn intersection_truth_tables_cover_both_lazy_operands_root_orders_and_terminals() {
        let mut ctx = BddContext::new();
        let a = ctx.atom(0u8);
        let b = ctx.atom(1u8);
        let c = ctx.atom(2u8);
        let not_b = ctx.not(b);
        let either = ctx.union(b, c);
        let both = ctx.intersect(b, c);
        let children = [ctx.bottom(), ctx.top(), b, c, not_b, either, both];
        let mut operands = vec![ctx.bottom(), ctx.top(), a, b, c, not_b, either];
        for high in children {
            for lazy in children {
                for low in children {
                    operands.push(ctx.mk_node(0, high, lazy, low));
                }
            }
        }
        for &left in &operands {
            for &right in &operands {
                let result = ctx.intersect(left, right);
                for assignment in 0..8 {
                    assert_eq!(
                        evaluate(&ctx, result, assignment),
                        evaluate(&ctx, left, assignment) && evaluate(&ctx, right, assignment)
                    );
                }
            }
        }
    }

    #[test]
    fn adversarial_intersection_preserves_large_shared_lazy_unions() {
        // Distinct operands exercise common lazy alternatives without relying
        // on an identical-handle shortcut. Fail at a small size under the old
        // materializing rule before attempting the larger cases.
        for size in [8, 32, 128, 512] {
            let mut ctx = BddContext::new();
            let atoms: Vec<_> = (0..size + 2).map(|atom| ctx.atom(atom)).collect();
            let shared = atoms[..size]
                .iter()
                .rev()
                .fold(ctx.bottom(), |ty, atom| ctx.union(*atom, ty));
            let left = ctx.union(shared, atoms[size]);
            let right = ctx.union(shared, atoms[size + 1]);
            assert_ne!(left, right);
            let before = ctx.node_count();
            let result = ctx.intersect(left, right);
            let tail = ctx.intersect(atoms[size], atoms[size + 1]);
            let expected = ctx.union(shared, tail);
            assert_eq!(result, expected);
            assert!(ctx.node_count() <= before + 4 * size + 4);
            let after = ctx.node_count();
            let mut paths = ctx.paths(result);
            for i in 0..size {
                assert_eq!(
                    ctx.next_path(&mut paths),
                    Some(BddPath {
                        positive: vec![i],
                        negative: vec![],
                    })
                );
            }
            assert_eq!(
                ctx.next_path(&mut paths),
                Some(BddPath {
                    positive: vec![size, size + 1],
                    negative: vec![],
                })
            );
            assert_eq!(ctx.next_path(&mut paths), None);
            assert_eq!(ctx.intersect(left, right), result);
            assert_eq!(ctx.intersect(left, left), left);
            assert_eq!(ctx.node_count(), after);
        }
    }

    #[test]
    fn adversarial_self_intersection_of_paired_unions_avoids_exponential_expansion() {
        for size in [4, 8, 32, 128] {
            for blocked in [false, true] {
                let (mut ctx, root) = paired_union(size, blocked);
                let before = ctx.node_count();
                let result = ctx.intersect(root, root);
                // Cross terms remain: interleaving keeps the original clauses,
                // while blocked order currently retains quadratic redundant
                // positive clauses. Neither should become disjoint exclusions.
                let node_allowance = if blocked { 2 * size * size } else { 2 * size };
                assert!(ctx.node_count() <= before + node_allowance);
                let after = ctx.node_count();
                let path_allowance = if blocked { size * (size + 1) / 2 } else { size };
                let mut found = vec![false; size];
                let mut paths = ctx.paths(result);
                for _ in 0..path_allowance {
                    let Some(path) = ctx.next_path(&mut paths) else {
                        break;
                    };
                    assert!(path.negative.is_empty());
                    // Each emitted clause implies an original pair; every
                    // original pair must also survive as its own clause.
                    let pair = path
                        .positive
                        .iter()
                        .copied()
                        .find(|i| *i < size && path.positive.contains(&(size + i)))
                        .expect("intersection clause must imply an original pair");
                    if path.positive.len() == 2 {
                        found[pair] = true;
                    }
                }
                assert_eq!(ctx.next_path(&mut paths), None);
                assert!(found.into_iter().all(|found| found));
                assert_eq!(ctx.intersect(root, root), result);
                assert_eq!(ctx.node_count(), after);
            }
        }
    }

    #[test]
    fn earlier_left_difference_preserves_all_three_branches_and_memoizes_them() {
        let mut ctx = BddContext::new();
        let atoms: Vec<_> = (0u8..5).map(|atom| ctx.atom(atom)).collect();
        let left = ctx.mk_node(0, atoms[1], atoms[2], atoms[3]);
        let right = atoms[4];
        let result = ctx.diff(left, right);
        assert_eq!(ctx.node_atom(result), &0);
        assert_eq!(ctx.high(result), ctx.diff(atoms[1], right));
        assert_eq!(ctx.lazy(result), ctx.diff(atoms[2], right));
        assert_eq!(ctx.low(result), ctx.diff(atoms[3], right));
        for assignment in 0..32 {
            assert_eq!(
                evaluate(&ctx, result, assignment),
                evaluate(&ctx, left, assignment) && !evaluate(&ctx, right, assignment)
            );
        }
        let before = ctx.node_count();
        assert_eq!(ctx.diff(left, right), result);
        assert_eq!(ctx.node_count(), before);
    }

    #[test]
    fn difference_truth_tables_cover_lazy_branches_root_orders_and_terminals() {
        let mut ctx = BddContext::new();
        let a = ctx.atom(0u8);
        let b = ctx.atom(1u8);
        let c = ctx.atom(2u8);
        let not_b = ctx.not(b);
        let either = ctx.union(b, c);
        let both = ctx.intersect(b, c);
        let children = [ctx.bottom(), ctx.top(), b, c, not_b, either, both];
        let rights = [ctx.bottom(), ctx.top(), a, b, c, either, not_b];
        for high in children {
            for lazy in children {
                for low in children {
                    let left = ctx.mk_node(0, high, lazy, low);
                    for right in rights {
                        for (left, right) in [(left, right), (right, left)] {
                            let result = ctx.diff(left, right);
                            for assignment in 0..8 {
                                assert_eq!(
                                    evaluate(&ctx, result, assignment),
                                    evaluate(&ctx, left, assignment)
                                        && !evaluate(&ctx, right, assignment)
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn adversarial_difference_keeps_large_left_unions_compact_and_paths_unpartitioned() {
        // The small first case fails promptly under the old eager rule, before
        // reaching sizes where materializing the blocked order is exponential.
        for size in [8, 32, 128, 512] {
            for blocked in [false, true] {
                let (mut ctx, root) = paired_union(size, blocked);
                let guard = ctx.atom(2 * size);
                let before = ctx.node_count();
                let result = ctx.diff(root, guard);
                assert!(ctx.node_count() <= before + 2 * size + 1);
                let after = ctx.node_count();
                let mut paths = ctx.paths(result);
                for i in 0..size {
                    assert_eq!(
                        ctx.next_path(&mut paths),
                        Some(BddPath {
                            positive: vec![i, size + i],
                            negative: vec![2 * size],
                        })
                    );
                }
                assert_eq!(ctx.next_path(&mut paths), None);
                assert_eq!(ctx.node_count(), after);
                assert_eq!(ctx.diff(root, guard), result);
                assert_eq!(ctx.node_count(), after);
            }
        }
    }

    #[test]
    fn complement_of_terminals() {
        let mut ctx: BddContext<Atom> = BddContext::new();
        assert_eq!(ctx.not(ctx.top()), ctx.bottom());
        assert_eq!(ctx.not(ctx.bottom()), ctx.top());
    }

    #[test]
    fn complement_of_an_atom_swaps_its_branches() {
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        let not_int = ctx.not(int);
        assert_eq!(ctx.node_atom(not_int), &Atom::Int);
        assert_eq!(ctx.high(not_int), ctx.bottom());
        assert_eq!(ctx.lazy(not_int), ctx.bottom());
        assert_eq!(ctx.low(not_int), ctx.top());
    }

    #[test]
    fn double_negation_is_identity() {
        let mut ctx = BddContext::new();
        let (int, string, _) = three_atoms(&mut ctx);
        let both = ctx.intersect(int, string);
        let not_int = ctx.not(int);
        let not_both = ctx.not(both);
        assert_eq!(ctx.not(not_int), int);
        assert_eq!(ctx.not(not_both), both);
    }

    #[test]
    fn excluded_middle_and_contradiction() {
        let mut ctx = BddContext::new();
        let (int, string, _) = three_atoms(&mut ctx);
        let both = ctx.intersect(int, string);
        let not_int = ctx.not(int);
        let not_both = ctx.not(both);
        assert_eq!(ctx.union(int, not_int), ctx.top());
        assert_eq!(ctx.intersect(int, not_int), ctx.bottom());
        assert_eq!(ctx.union(both, not_both), ctx.top());
        assert_eq!(ctx.intersect(both, not_both), ctx.bottom());
    }

    #[test]
    fn de_morgan() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let either = ctx.union(int, string);
        let both = ctx.intersect(int, string);
        let not_int = ctx.not(int);
        let not_string = ctx.not(string);
        let not_either = ctx.not(either);
        let not_both = ctx.not(both);
        let intersection_of_negations = ctx.intersect(not_int, not_string);
        let union_of_negations = ctx.union(not_int, not_string);
        assert_eq!(not_either, intersection_of_negations);
        // Complement and union can produce different structures for the same
        // Boolean function.
        assert_structurally_equal(&mut ctx, not_both, union_of_negations);
        let all_three = ctx.intersect(both, boolean);
        let not_all = ctx.not(all_three);
        let not_boolean = ctx.not(boolean);
        let union_of_three_negations = ctx.union(union_of_negations, not_boolean);
        assert_structurally_equal(&mut ctx, not_all, union_of_three_negations);
    }

    #[test]
    fn difference_laws() {
        let mut ctx = BddContext::new();
        let (int, _, boolean) = three_atoms(&mut ctx);
        assert_eq!(ctx.diff(int, int), ctx.bottom());
        assert_eq!(ctx.diff(int, ctx.bottom()), int);
        assert_eq!(ctx.diff(int, ctx.top()), ctx.bottom());
        let not_boolean = ctx.not(boolean);
        assert_eq!(ctx.diff(ctx.top(), boolean), not_boolean);
    }

    #[test]
    fn difference_of_a_union_needs_disjointness_knowledge() {
        // Treating atoms as independent gives
        // (Int ∪ Str) \ Str = Int ∩ ¬Str, not Int.
        let mut ctx = BddContext::new();
        let (int, string, _) = three_atoms(&mut ctx);
        let either = ctx.union(int, string);
        let not_string = ctx.not(string);
        let actual = ctx.diff(either, string);
        let expected = ctx.intersect(int, not_string);
        assert_eq!(actual, expected);
        assert_ne!(actual, int);
    }

    #[test]
    fn complement_of_the_worked_example() {
        // Complement materializes Str on both branches, giving
        // (Int, Bottom, Bottom, ¬Str).
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        let string = ctx.atom(Atom::Str);
        let either = ctx.union(int, string);
        let neither = ctx.not(either);
        let not_string = ctx.not(string);
        let expected = ctx.mk_node(Atom::Int, ctx.bottom(), ctx.bottom(), not_string);
        assert_eq!(neither, expected);
    }

    #[test]
    fn normalize_fully_distributes_pending_parts() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let int_or_string = ctx.union(int, string);
        let left = ctx.union(int_or_string, boolean);
        let string_or_boolean = ctx.union(string, boolean);
        let right = ctx.union(int, string_or_boolean);
        let normalized = ctx.normalize(left);
        assert_eq!(normalized, ctx.normalize(right));
        let mut stack = vec![normalized];
        while let Some(u) = stack.pop() {
            if u.is_terminal() {
                continue;
            }
            assert_eq!(ctx.lazy(u), ctx.bottom());
            stack.push(ctx.high(u));
            stack.push(ctx.low(u));
        }
        assert_eq!(ctx.normalize(normalized), normalized);
    }

    #[test]
    fn normalize_recovers_skeleton_equality() {
        // Complement materializes the lazy branch, so double complement can
        // produce a different handle for the same Boolean function.
        let mut ctx = BddContext::new();
        let (int, string, _) = three_atoms(&mut ctx);
        let either = ctx.union(int, string);
        let neither = ctx.not(either);
        let both_ways = ctx.not(neither);
        assert_ne!(both_ways, either);
        assert_structurally_equal(&mut ctx, both_ways, either);
    }

    fn show(ctx: &BddContext<Atom>, bdd: Bdd) -> String {
        ctx.display(bdd).to_string()
    }

    fn show_tree(ctx: &BddContext<Atom>, bdd: Bdd) -> String {
        ctx.tree(bdd).to_string()
    }

    #[test]
    fn tree_of_terminals() {
        let ctx: BddContext<Atom> = BddContext::new();
        assert_eq!(show_tree(&ctx, ctx.top()), "⊤");
        assert_eq!(show_tree(&ctx, ctx.bottom()), "⊥");
    }

    #[test]
    fn tree_of_an_atom_marks_only_its_top_branch() {
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        assert_eq!(show_tree(&ctx, int), "Int\n  1 ⊤");
    }

    #[test]
    fn tree_marks_the_low_branch_of_a_complement() {
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        let not_int = ctx.not(int);
        assert_eq!(show_tree(&ctx, not_int), "Int\n  0 ⊤");
    }

    #[test]
    fn tree_marks_the_lazy_branch() {
        let mut ctx = BddContext::new();
        let int = ctx.atom(Atom::Int);
        let string = ctx.atom(Atom::Str);
        let either = ctx.union(int, string);
        assert_eq!(show_tree(&ctx, either), "Int\n  1 ⊤\n  ? Str\n    1 ⊤");
    }

    #[test]
    fn tree_visits_high_lazy_then_low() {
        let mut ctx = BddContext::new();
        let (_, string, boolean) = three_atoms(&mut ctx);
        let root = ctx.mk_node(Atom::Int, string, boolean, ctx.top());
        assert_eq!(
            show_tree(&ctx, root),
            "Int\n  1 Str\n    1 ⊤\n  ? Bool\n    1 ⊤\n  0 ⊤"
        );
    }

    #[test]
    fn tree_expands_shared_subdiagrams_at_each_occurrence() {
        let mut ctx = BddContext::new();
        let _ = ctx.atom(Atom::Int);
        let string = ctx.atom(Atom::Str);
        let root = ctx.mk_node(Atom::Int, string, string, ctx.bottom());
        assert_eq!(
            show_tree(&ctx, root),
            "Int\n  1 Str\n    1 ⊤\n  ? Str\n    1 ⊤"
        );
    }

    #[test]
    fn display_terminals_and_atoms() {
        let mut ctx = BddContext::new();
        assert_eq!(show(&ctx, ctx.top()), "⊤");
        assert_eq!(show(&ctx, ctx.bottom()), "⊥");
        let int = ctx.atom(Atom::Int);
        assert_eq!(show(&ctx, int), "Int");
    }

    #[test]
    fn display_unions_and_intersections() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let either = ctx.union(int, string);
        assert_eq!(show(&ctx, either), "Int | Str");
        let both = ctx.intersect(int, string);
        assert_eq!(show(&ctx, both), "Int & Str");
        let all = ctx.union(either, boolean);
        assert_eq!(show(&ctx, all), "Int | Str | Bool");
    }

    #[test]
    fn display_complements() {
        let mut ctx = BddContext::new();
        let (int, string, _) = three_atoms(&mut ctx);
        let not_int = ctx.not(int);
        assert_eq!(show(&ctx, not_int), "~Int");
        let either = ctx.union(int, string);
        let neither = ctx.not(either);
        assert_eq!(show(&ctx, neither), "~Int & ~Str");
        let without = ctx.diff(either, string);
        assert_eq!(show(&ctx, without), "Int & ~Str");
    }

    #[test]
    fn display_mixed_precedence() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let either = ctx.union(int, string);
        let both = ctx.intersect(either, boolean);
        // Str remains in the lazy branch and therefore has no ~Int prefix.
        assert_eq!(show(&ctx, both), "Int & Bool | Str & Bool");
        // Factoring: (Int ∪ Str) ∩ (Int ∪ Bool) = Int ∪ (Str ∩ Bool).
        let int_or_bool = ctx.union(int, boolean);
        let factored = ctx.intersect(either, int_or_bool);
        assert_eq!(show(&ctx, factored), "Int | Str & Bool");
    }

    #[test]
    fn display_parenthesizes_nested_unions() {
        let mut ctx = BddContext::new();
        let (int, string, boolean) = three_atoms(&mut ctx);
        let not_int = ctx.not(int);
        let string_or_bool = ctx.union(string, boolean);
        let both = ctx.intersect(not_int, string_or_bool);
        assert_eq!(show(&ctx, both), "~Int & (Str | Bool)");
    }

    #[test]
    fn display_spells_out_the_general_case() {
        let mut ctx = BddContext::new();
        let (_, string, boolean) = three_atoms(&mut ctx);
        let general = ctx.mk_node(Atom::Int, string, ctx.bottom(), boolean);
        assert_eq!(show(&ctx, general), "Int & Str | ~Int & Bool");
    }

    #[derive(Clone, Debug)]
    enum Expr {
        Top,
        Bottom,
        Atom(u8),
        Union(Box<Expr>, Box<Expr>),
        Intersect(Box<Expr>, Box<Expr>),
        Not(Box<Expr>),
    }

    impl Expr {
        fn eval(&self, ctx: &mut BddContext<u8>) -> Bdd {
            match self {
                Expr::Top => ctx.top(),
                Expr::Bottom => ctx.bottom(),
                Expr::Atom(a) => ctx.atom(*a),
                Expr::Union(a, b) => {
                    let x = a.eval(ctx);
                    let y = b.eval(ctx);
                    ctx.union(x, y)
                }
                Expr::Intersect(a, b) => {
                    let x = a.eval(ctx);
                    let y = b.eval(ctx);
                    ctx.intersect(x, y)
                }
                Expr::Not(a) => {
                    let x = a.eval(ctx);
                    ctx.not(x)
                }
            }
        }
    }

    fn arb_expr(depth: u8) -> BoxedStrategy<Expr> {
        if depth == 0 {
            prop_oneof![
                1 => Just(Expr::Top),
                1 => Just(Expr::Bottom),
                3 => (0u8..4).prop_map(Expr::Atom),
            ]
            .boxed()
        } else {
            prop_oneof![
                1 => Just(Expr::Top),
                1 => Just(Expr::Bottom),
                3 => (0u8..4).prop_map(Expr::Atom),
                3 => (arb_expr(depth - 1), arb_expr(depth - 1))
                    .prop_map(|(a, b)| Expr::Union(Box::new(a), Box::new(b))),
                3 => (arb_expr(depth - 1), arb_expr(depth - 1))
                    .prop_map(|(a, b)| Expr::Intersect(Box::new(a), Box::new(b))),
                2 => arb_expr(depth - 1).prop_map(|a| Expr::Not(Box::new(a))),
            ]
            .boxed()
        }
    }

    fn rebuild_paths(ctx: &mut BddContext<u8>, root: Bdd) -> Bdd {
        let paths = all_paths(ctx, root);
        let mut result = ctx.bottom();
        for path in paths {
            let mut conjunction = ctx.top();
            for atom in path.positive {
                let atom = ctx.atom(atom);
                conjunction = ctx.intersect(conjunction, atom);
            }
            for atom in path.negative {
                let atom = ctx.atom(atom);
                let not_atom = ctx.not(atom);
                conjunction = ctx.intersect(conjunction, not_atom);
            }
            result = ctx.union(result, conjunction);
        }
        result
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1024))]

        #[test]
        fn prop_unary_laws(e in arb_expr(3)) {
            let mut ctx = BddContext::new();
            let x = e.eval(&mut ctx);
            let not_x = ctx.not(x);
            let nx = ctx.normalize(x);
            let double = ctx.not(not_x);
            let x_or_x = ctx.union(x, x);
            let x_and_x = ctx.intersect(x, x);
            let x_or_bottom = ctx.union(x, ctx.bottom());
            let x_and_top = ctx.intersect(x, ctx.top());
            let x_or_not_x = ctx.union(x, not_x);
            let x_and_not_x = ctx.intersect(x, not_x);
            let x_minus_x = ctx.diff(x, x);
            let x_minus_bottom = ctx.diff(x, ctx.bottom());
            prop_assert_eq!(ctx.union(x, ctx.top()), ctx.top());
            prop_assert_eq!(ctx.intersect(x, ctx.bottom()), ctx.bottom());
            prop_assert_eq!(ctx.diff(x, ctx.top()), ctx.bottom());
            prop_assert_eq!(ctx.normalize(double), nx);
            prop_assert_eq!(ctx.normalize(x_or_x), nx);
            prop_assert_eq!(ctx.normalize(x_and_x), nx);
            prop_assert_eq!(ctx.normalize(x_or_bottom), nx);
            prop_assert_eq!(ctx.normalize(x_and_top), nx);
            prop_assert_eq!(ctx.normalize(x_or_not_x), ctx.top());
            prop_assert_eq!(ctx.normalize(x_and_not_x), ctx.bottom());
            prop_assert_eq!(ctx.normalize(x_minus_x), ctx.bottom());
            prop_assert_eq!(ctx.normalize(x_minus_bottom), nx);
            prop_assert_eq!(ctx.normalize(nx), nx);
        }

        #[test]
        fn prop_binary_laws(e1 in arb_expr(3), e2 in arb_expr(3)) {
            let mut ctx = BddContext::new();
            let x = e1.eval(&mut ctx);
            let y = e2.eval(&mut ctx);
            let not_x = ctx.not(x);
            let not_y = ctx.not(y);
            let x_or_y = ctx.union(x, y);
            let y_or_x = ctx.union(y, x);
            let x_and_y = ctx.intersect(x, y);
            let y_and_x = ctx.intersect(y, x);
            let not_x_or_y = ctx.not(x_or_y);
            let negations_and = ctx.intersect(not_x, not_y);
            let not_x_and_y = ctx.not(x_and_y);
            let negations_or = ctx.union(not_x, not_y);
            let x_or_both = ctx.union(x, x_and_y);
            let x_and_either = ctx.intersect(x, x_or_y);
            let x_minus_y = ctx.diff(x, y);
            let x_and_not_y = ctx.intersect(x, not_y);
            let nx = ctx.normalize(x);
            prop_assert_eq!(ctx.normalize(x_or_y), ctx.normalize(y_or_x));
            prop_assert_eq!(ctx.normalize(x_and_y), ctx.normalize(y_and_x));
            prop_assert_eq!(ctx.normalize(not_x_or_y), ctx.normalize(negations_and));
            prop_assert_eq!(ctx.normalize(not_x_and_y), ctx.normalize(negations_or));
            prop_assert_eq!(ctx.normalize(x_or_both), nx);
            prop_assert_eq!(ctx.normalize(x_and_either), nx);
            prop_assert_eq!(ctx.normalize(x_minus_y), ctx.normalize(x_and_not_y));
        }

        #[test]
        fn prop_ternary_laws(
            e1 in arb_expr(3),
            e2 in arb_expr(3),
            e3 in arb_expr(3),
        ) {
            let mut ctx = BddContext::new();
            let x = e1.eval(&mut ctx);
            let y = e2.eval(&mut ctx);
            let z = e3.eval(&mut ctx);
            let x_or_y = ctx.union(x, y);
            let y_or_z = ctx.union(y, z);
            let left = ctx.union(x_or_y, z);
            let right = ctx.union(x, y_or_z);
            let x_and_y = ctx.intersect(x, y);
            let y_and_z = ctx.intersect(y, z);
            let left_and = ctx.intersect(x_and_y, z);
            let right_and = ctx.intersect(x, y_and_z);
            let x_and_z = ctx.intersect(x, z);
            let x_or_z = ctx.union(x, z);
            let distributed = ctx.union(x_and_y, x_and_z);
            let factored = ctx.intersect(x, y_or_z);
            let co_distributed = ctx.intersect(x_or_y, x_or_z);
            let co_factored = ctx.union(x, y_and_z);
            prop_assert_eq!(ctx.normalize(left), ctx.normalize(right));
            prop_assert_eq!(ctx.normalize(left_and), ctx.normalize(right_and));
            prop_assert_eq!(ctx.normalize(factored), ctx.normalize(distributed));
            prop_assert_eq!(ctx.normalize(co_factored), ctx.normalize(co_distributed));
        }

        #[test]
        fn prop_repeated_evaluation_is_stable(e in arb_expr(4)) {
            let mut ctx = BddContext::new();
            let first = e.eval(&mut ctx);
            let second = e.eval(&mut ctx);
            prop_assert_eq!(first, second);
        }

        #[test]
        fn prop_paths_preserve_boolean_semantics(e in arb_expr(3)) {
            let mut ctx = BddContext::new();
            let root = e.eval(&mut ctx);
            let rebuilt = rebuild_paths(&mut ctx, root);
            prop_assert_eq!(ctx.normalize(rebuilt), ctx.normalize(root));
        }

        #[test]
        fn prop_fresh_contexts_agree_on_rendering(e in arb_expr(4)) {
            let mut ctx1 = BddContext::new();
            let mut ctx2 = BddContext::new();
            let t1 = e.eval(&mut ctx1);
            let t2 = e.eval(&mut ctx2);
            prop_assert_eq!(
                ctx1.display(t1).to_string(),
                ctx2.display(t2).to_string()
            );
        }
    }
}
