//! Check type containment, type equivalence, and which variables affect a type.
//!
//! [`TypeContext::is_subtype`] checks whether every value in type `A` also
//! belongs to type `B`, written `A <= B`. [`TypeContext::is_equivalent`] checks
//! whether the two types describe exactly the same values, even if their stored
//! representations differ.
//!
//! For types containing variables, both sides use the same assignment to each
//! variable, and the relationship must hold for every possible choice of
//! assignments. These checks do not search for replacements that make a
//! relationship true; use [`tally`](crate::tally) for that task.
//!
//! [`TypeContext::meaningful_vars`] finds free variables that affect which values
//! a type describes, rather than merely occurring in its stored expression.
//! [`TypeContext::is_meaningful`] checks a chosen variable, even if it is not
//! marked free.
//!
//! # Recursive types
//!
//! Checks support recursive definitions as well as finite types. Recursive
//! inputs must have finitely many distinct component types (**regularity**),
//! and every recursive cycle must pass through a pair, function, or record field
//! (**contractivity**). These properties are the caller's responsibility, not
//! validated automatically.
//!
//! # Examples
//!
//! These examples use a context with the caller's [`TypeConfig`]. Here, `&`
//! means intersection (values in both types), and `x` denotes a pair type.
//!
//! Narrowing a pair's first component produces a subtype:
//!
//! ```
//! use phay_typing::types::{TypeConfig, TypeContext};
//!
//! fn narrower_pair<T: TypeConfig>(ctx: &mut TypeContext<T>) {
//!     // Create type variables alpha and beta
//!     let a = ctx.fresh_var();
//!     let b = ctx.fresh_var();
//!     let alpha = ctx.var(a);
//!     let beta = ctx.var(b);
//!     let both = ctx.intersect(&alpha, &beta); // alpha & beta
//!     let narrow = ctx.product(&both, &alpha); // (alpha & beta) x alpha
//!     let wide = ctx.product(&alpha, &alpha);  // alpha x alpha
//!     // Result: true, since in the first components:
//!     //   (alpha & beta) <= alpha
//!     // And in the second components:
//!     //   alpha <= alpha
//!     assert!(ctx.is_subtype(&narrow, &wide));
//! }
//! ```
//!
//! The reverse does not hold for every assignment of the variables: an `alpha`
//! value need not also belong to `beta`.
//!
//! ```
//! use phay_typing::types::{TypeConfig, TypeContext};
//!
//! fn not_a_subtype<T: TypeConfig>(ctx: &mut TypeContext<T>) {
//!     // Create type variables alpha and beta
//!     let a = ctx.fresh_var();
//!     let b = ctx.fresh_var();
//!     let alpha = ctx.var(a);
//!     let beta = ctx.var(b);
//!     let both = ctx.intersect(&alpha, &beta); // alpha & beta
//!     let narrow = ctx.product(&both, &alpha); // (alpha & beta) x alpha
//!     let wide = ctx.product(&alpha, &alpha);  // alpha x alpha
//!     // Result: false, since in the first components:
//!     //   alpha </= (alpha & beta)
//!     // (alpha & beta) may be smaller under some assignments.
//!     assert!(!ctx.is_subtype(&wide, &narrow));
//! }
//! ```
//!
//! Recursive types work too. Define `R(A) = A | (A x R(A))`, whose unfolding
//! continues indefinitely. Then `R(alpha & beta) <= R(alpha)`:
//!
//! ```
//! use phay_typing::types::{TypeConfig, TypeContext};
//!
//! fn recursive_subtype<T: TypeConfig>(ctx: &mut TypeContext<T>) {
//!     // Create type variables alpha and beta
//!     let a = ctx.fresh_var();
//!     let b = ctx.fresh_var();
//!     let alpha = ctx.var(a.clone());
//!     let beta = ctx.var(b);
//!     let def = ctx.fresh_def_id();
//!     let recursive = ctx.reference(def.clone(), vec![alpha]); // R(alpha)
//!     let pair = ctx.product(&alpha, &recursive); // alpha x R(alpha)
//!     let body = ctx.union(&alpha, &pair); // alpha | (alpha x R(alpha))
//!     ctx.define(def.clone(), vec![a], body); // R(A) = A | (A x R(A))
//!
//!     let both = ctx.intersect(&alpha, &beta); // alpha & beta
//!     let narrow = ctx.reference(def, vec![both]); // R(alpha & beta)
//!     // Result: true, since R(alpha & beta) <= R(alpha).
//!     assert!(ctx.is_subtype(&narrow, &recursive));
//! }
//! ```

use crate::bdd::{Bdd, BddPath};
use crate::constraints::{poll_subtype, poll_subtype_of_conjunction_instance};
use crate::poly::Substitution;
use crate::records::RecordComponents;
use crate::types::{
    ArrowAtom, BasicAtom, Dnfs, FieldType, ProductAtom, Record, RecordAtom, TypeBasic, TypeConfig,
    TypeContext, VarSource,
};
use std::collections::HashMap;
use std::task::Poll;

/// An emptiness obligation's result within one bounded exploration pass.
/// Pending is unknown, not nonempty. Logical composition must still evaluate
/// a sibling that could settle the result; otherwise a recursive left branch
/// could permanently hide a finite proof or counterexample on the right.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Decision {
    /// Empty under the active guarded assumptions.
    Proven,
    /// Nonempty; this refutes the enclosing universal emptiness requirement.
    Refuted,
    /// The pass cannot decide with its current constructor-depth allowance.
    Pending,
}

impl From<bool> for Decision {
    fn from(value: bool) -> Self {
        if value { Self::Proven } else { Self::Refuted }
    }
}

impl Decision {
    /// Conjoins obligations, short-circuiting only on a refutation. A pending
    /// left side must evaluate `next`: a refuted sibling still decides AND.
    fn and(self, next: impl FnOnce() -> Self) -> Self {
        match self {
            Self::Refuted => Self::Refuted,
            Self::Proven => next(),
            Self::Pending => match next() {
                Self::Refuted => Self::Refuted,
                _ => Self::Pending,
            },
        }
    }

    /// Combines alternative proofs, short-circuiting only on success. A pending
    /// left side must evaluate `next`: a proven sibling still decides OR.
    fn or(self, next: impl FnOnce() -> Self) -> Self {
        match self {
            Self::Proven => Self::Proven,
            Self::Refuted => next(),
            Self::Pending => match next() {
                Self::Proven => Self::Proven,
                _ => Self::Pending,
            },
        }
    }
}

/// One unfolded BDD path, split by constructor/variable and literal polarity.
/// Vectors preserve path encounter order. Constructor components may still
/// contain variables and references; only top-level references are absent.
/// This is a conjunction, not a collection of alternative clauses.
#[derive(PartialEq, Eq, Clone)]
struct SingleNormalForm<C, V> {
    positive_constructors: Vec<C>,
    negative_constructors: Vec<C>,
    positive_variables: Vec<V>,
    negative_variables: Vec<V>,
}

/// A clause after replacing each top-level negative variable with a fresh
/// positive one. Structured preparation must also apply the returned complement
/// substitution inside both positive and negative constructors. Merely removing
/// the negative-variable vector would lose those nested dependencies.
struct PreparedSingleNormalForm<C, V> {
    positive_constructors: Vec<C>,
    negative_constructors: Vec<C>,
    positive_variables: Vec<V>,
}

/// Constructor-only top-level conjunction consumed by Step 6.
///
/// Step 5 removes top-level variables, not variables in components. `C` selects
/// basic atoms or full-type pairs for products/arrows. Negative constructors
/// are exclusions from the positive intersection; empty positives mean the
/// universe of this kind, not global top.
struct ConstructorNormalForm<C> {
    positive_constructors: Vec<C>,
    negative_constructors: Vec<C>,
}

/// Step 4's prepared clause and `(source, fresh)` variable identities. Each pair
/// means source -> ~fresh in nested components, not source -> fresh. Keeping
/// identities separate lets basic preparation omit component substitution.
type NegativeElimination<C, V> = (PreparedSingleNormalForm<C, V>, Vec<(V, V)>);

/// A conditional emptiness assumption scoped to one constructor clause expansion.
///
/// Install the original clause before variable elimination, so all transformed
/// branches share the same ancestor. Reuse requires a strictly deeper emptiness
/// call through constructor components; alias unfolding is not a guard. Pop the
/// assumption on every normal return, including Pending, before visiting siblings.
struct ClauseAssumption {
    /// Exact original conjunction, with bottom outside its constructor kind.
    clause: Dnfs,
    /// The original clause under the current branch's Step 4/5 substitutions.
    /// This is a known instance, not a completed unconditional emptiness proof.
    /// Restore it before leaving a transformed branch or clause expansion.
    instance: Dnfs,
    /// Ordered conjuncts intersecting to `clause`: kind restriction, positive
    /// constructors, negative constructors, positive variables, negative variables.
    /// Preserve full complements and the restriction even without constructors.
    /// This factoring guides independent matching; it is not another proof cache.
    requirements: Vec<Dnfs>,
    /// Emptiness-call depth at installation; only greater depths may reuse it.
    depth: usize,
}

/// Selects the constructor universe and ancestor stack. Kind-local assumptions
/// must never close clauses from other stacks, even if handles coincide.
#[derive(Clone, Copy)]
enum ClauseKind {
    Product,
    Arrow,
    Record,
}

/// Selects one of the two required Step 5 arrow obligations (Lemma 3.14).
/// Both must be empty; the variant is not an existential search alternative.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ArrowBranch {
    /// `(γ1 → γ2) ∨ α`, with top-level `γ1 → γ2`.
    Plain,
    /// `((γ1 → γ2) \ (1 → 0)) ∨ α`, with top-level `γ1 → γ2` and `¬(1 → 0)`.
    Subtracted,
}

/// Owns guarded ancestor scopes, search allowances, and independent matching facts.
///
/// Use one query with one context and fixed definitions. Ancestor entries are
/// conditional proofs active only while their expansions run. Completed
/// descendants may depend on them, so never cache descendant emptiness across
/// sibling branches. Independent containment answers can survive siblings and
/// iterative-deepening passes, but not public calls or definition changes.
///
/// Each active assumption also retains its instance under branch-local Step 4/5
/// substitutions. Fixed containment checks protect every variable; they do not
/// infer new substitutions or enter the general containment cache. Restore these
/// instances before leaving a branch, including Pending/Refuted returns.
///
/// Only nested emptiness calls increase guard depth. Alias unfolding, variable
/// elimination, and partition recursion do not themselves establish a guard.
/// [`TypeContext::is_empty`] schedules bounded passes; [`Self::assumes_empty`]
/// enforces scope and guard requirements before consulting independent facts.
pub(crate) struct Query<T: TypeConfig> {
    /// Active emptiness-call nesting, restored after each completed bounded call.
    depth: usize,
    /// Absolute depth cutoff for this pass, checked before entering an obligation.
    /// Siblings inherit the same limit rather than consuming a shared depth budget.
    exploration_limit: usize,
    /// Allowance for each independent emptiness check or ancestor match,
    /// not a pass-wide counter.
    /// Pending attempts are restarted with larger allowances in later passes.
    matching_steps: usize,
    /// Test instrumentation for exploration cutoffs, not semantic failures.
    #[cfg(test)]
    depth_cutoffs: usize,
    /// Test-only count of visited partial record partitions, not all possible leaves.
    #[cfg(test)]
    record_partitions: usize,
    /// Optional diagnostic depth guard, separate from the Pending cutoff.
    /// After the exploration-cutoff test, depth >= limit panics; admitted calls
    /// print their unfolded trees.
    /// Absent or unparsable PHAY_EMPTINESS_DEPTH_LIMIT disables both behaviors.
    depth_limit: Option<usize>,
    /// Active product ancestors, oldest first; truncate/pop before leaving a scope.
    products: Vec<ClauseAssumption>,
    /// Active arrow ancestors, scoped across both Step 5 branches of each clause.
    arrows: Vec<ClauseAssumption>,
    /// Active original signed record clauses, before outer-variable erasure.
    records: Vec<ClauseAssumption>,
    /// Completed instance-containment results keyed by ordered original
    /// (current, ancestor) handles before freshening. Both true and false are
    /// independent of ancestor assumptions. Pending must never enter this map.
    containment: HashMap<(Dnfs, Dnfs), bool>,
    /// Test-only independent oracle for finite types: use the original
    /// constructor decomposition without independent solver shortcuts or
    /// ancestor matching.
    #[cfg(test)]
    use_memo: bool,
    /// Keep bounded regression failures small without changing the debug
    /// guard or process-global tracing settings for other tests.
    #[cfg(test)]
    suppress_depth_trace: bool,
    /// Associates the query with its configuration without owning a config value.
    _marker: std::marker::PhantomData<fn() -> T>,
}

impl<T: TypeConfig> Query<T> {
    /// Starts with no ancestor assumptions or containment facts, reading the
    /// diagnostic guard once. The unbounded defaults are replaced temporarily
    /// by `is_empty` or by tests running an explicit bounded pass.
    fn new() -> Self {
        Query {
            depth: 0,
            exploration_limit: usize::MAX,
            matching_steps: usize::MAX,
            #[cfg(test)]
            depth_cutoffs: 0,
            #[cfg(test)]
            record_partitions: 0,
            depth_limit: emptiness_depth_limit(),
            products: Vec::new(),
            arrows: Vec::new(),
            records: Vec::new(),
            containment: HashMap::new(),
            #[cfg(test)]
            use_memo: true,
            #[cfg(test)]
            suppress_depth_trace: false,
            _marker: std::marker::PhantomData,
        }
    }

    /// Requests an internal transformation variable from the context's
    /// [`VarSource`]. The source, not query-local numbering or is_free status,
    /// guarantees separation from all consumer and previously generated variables.
    fn fresh(&mut self, vars: &mut T::Vars) -> T::Var {
        vars.fresh()
    }

    /// Saves one known instance per active assumption, in stable stack order.
    /// Nested expansions must restore their scopes before this snapshot is used.
    fn instance_snapshot(&self) -> Vec<Dnfs> {
        self.products
            .iter()
            .chain(&self.arrows)
            .chain(&self.records)
            .map(|entry| entry.instance)
            .collect()
    }

    /// Restores instances after a Step 4/5 branch, without changing original
    /// clauses, guard depths, or independent containment facts.
    fn restore_instances(&mut self, saved: &[Dnfs]) {
        let entries = self
            .products
            .iter_mut()
            .chain(&mut self.arrows)
            .chain(&mut self.records);
        assert_eq!(entries.size_hint().0, saved.len());
        for (entry, instance) in entries.zip(saved) {
            entry.instance = *instance;
        }
    }

    /// Composes the branch's simultaneous substitution into known instances.
    /// The original assumption remains available for general matching. All
    /// instances retain its guard depth; rewriting is not constructor descent.
    fn instantiate_assumptions(&mut self, context: &mut TypeContext<T>, sigma: &Substitution<T>) {
        if sigma.bindings().is_empty() {
            return;
        }
        for entry in self
            .products
            .iter_mut()
            .chain(&mut self.arrows)
            .chain(&mut self.records)
        {
            entry.instance = context.substitute(sigma, &entry.instance);
        }
    }

    /// Attempts to close a product-only original clause against active product
    /// ancestors. All literals and the kind restriction must still be present.
    fn assumes_product_empty(&mut self, context: &mut TypeContext<T>, clause: &Dnfs) -> bool {
        self.assumes_empty(context, clause, ClauseKind::Product)
    }

    /// Attempts to close an arrow-only original clause before either Step 5
    /// branch changes its syntax. Only guarded arrow ancestors are eligible.
    fn assumes_arrow_empty(&mut self, context: &mut TypeContext<T>, clause: &Dnfs) -> bool {
        self.assumes_empty(context, clause, ClauseKind::Arrow)
    }

    /// Matches original record clauses only after descent through a field value.
    /// Alias unfolding, variable erasure, and partition steps are not guards.
    fn assumes_record_empty(&mut self, context: &mut TypeContext<T>, clause: &Dnfs) -> bool {
        self.assumes_empty(context, clause, ClauseKind::Record)
    }

    /// Tests exact repetition or containment in a substitution instance of an ancestor.
    ///
    /// `clause` must be the complete original conjunction restricted to `kind`.
    /// Filter to strictly shallower active ancestors before exact or cached
    /// lookup. A true containment fact does not prove emptiness without that
    /// scoped, guarded ancestor. Try exact handles first, then known branch
    /// instances with all variables protected, then general matches newest first
    /// using the original ancestor's factored requirements.
    ///
    /// Independent matching protects all current variables and receives no outer
    /// assumptions. Cache only completed answers under original handles; freshened
    /// copies would defeat reuse. A Pending match is unknown: skip it, allowing
    /// ordinary decomposition to decide, and retry in a later pass if needed.
    fn assumes_empty(
        &mut self,
        context: &mut TypeContext<T>,
        clause: &Dnfs,
        kind: ClauseKind,
    ) -> bool {
        #[cfg(test)]
        if !self.use_memo {
            return false;
        }
        let ancestors = match kind {
            ClauseKind::Product => &self.products,
            ClauseKind::Arrow => &self.arrows,
            ClauseKind::Record => &self.records,
        };
        let guarded = |entry: &&ClauseAssumption| entry.depth < self.depth;
        if ancestors
            .iter()
            .filter(guarded)
            .any(|entry| entry.clause == *clause)
        {
            return true;
        }
        // Step 4/5 already supplies these substitutions. Do not ask existential
        // matching to rediscover them after unfolding changes component handles.
        // All variables stay protected in the fixed-instance check; a negative
        // or pending result says nothing about other instances of the ancestor.
        for entry in ancestors.iter().rev().filter(guarded) {
            match self.containment.get(&(*clause, entry.clause)) {
                Some(true) => return true,
                Some(false) => continue,
                None => {}
            }
            if entry.instance != entry.clause
                && poll_subtype(context, clause, &entry.instance, self.matching_steps)
                    == Poll::Ready(true)
            {
                return true;
            }
        }
        for entry in ancestors.iter().rev().filter(guarded) {
            let key = (*clause, entry.clause);
            let result = if let Some(&result) = self.containment.get(&key) {
                result
            } else {
                match poll_subtype_of_conjunction_instance(
                    context,
                    clause,
                    &entry.clause,
                    &entry.requirements,
                    self.matching_steps,
                ) {
                    Poll::Ready(result) => {
                        self.containment.insert(key, result);
                        result
                    }
                    // Do not poison the negative cache on suspension. Dropping
                    // this attempt lets decomposition and decisive siblings run;
                    // iterative deepening can retry the match with more fuel.
                    Poll::Pending => continue,
                }
            };
            if result {
                return true;
            }
        }
        false
    }
}

/// Reads the optional diagnostic nesting limit, not an exploration allowance.
/// A parsed value enables both depth panics and tree tracing; absent or invalid
/// values disable both. Read once per Query so its settings remain stable.
fn emptiness_depth_limit() -> Option<usize> {
    std::env::var("PHAY_EMPTINESS_DEPTH_LIMIT")
        .ok()
        .and_then(|value| value.parse().ok())
}

impl<T: TypeConfig> TypeContext<T> {
    /// Returns whether every value of `s` also belongs to `t`.
    ///
    /// For types containing variables, this must hold for every shared
    /// assignment of their variables, regardless of
    /// [`TypeVar::is_free`](crate::types::TypeVar::is_free).
    /// For example, `A & B` is a subtype of `A`, but `A` is not generally a
    /// subtype of `B`. To find replacements that make a relationship hold,
    /// use [`Self::tally`] instead.
    ///
    /// Both operands must belong to this context. References are interpreted
    /// using their current definitions, which must not change during the call.
    /// For supported types with finite unfolding, the check is sound and complete:
    /// it returns `true` exactly when the subtype relationship holds.
    ///
    /// # Recursive inputs
    ///
    /// Input types must have finitely many distinct components after unfolding
    /// references and substituting their arguments (**regularity**). Every
    /// recursive cycle must pass through a pair component, function component,
    /// or record field value (**contractivity**). Alias unfolding and record
    /// presence/default processing do not satisfy this requirement.
    /// These requirements are not validated. Consumer predicates and primitive
    /// type operations must terminate.
    ///
    /// There is no work or time limit on the call. It may allocate type storage
    /// and generate internal variables through [`VarSource`], but does not
    /// generate definition identifiers or change definitions.
    ///
    /// # Panics
    ///
    /// Panics if a reference reached during the check is undefined or has the
    /// wrong number of arguments. The check can skip irrelevant references;
    /// success is not validation of every definition in the operands.
    pub fn is_subtype(&mut self, s: &Dnfs, t: &Dnfs) -> bool {
        let mut query = Query::new();
        let d = self.diff(s, t);
        self.is_empty(&mut query, &d)
    }

    /// Returns whether `s` and `t` denote the same set of values.
    ///
    /// Unlike [`Dnfs`]'s handle equality, this accepts different representations
    /// of the same type. Variables on both sides use the same assignments, and
    /// equality must hold for every assignment, regardless of
    /// [`TypeVar::is_free`](crate::types::TypeVar::is_free). It does not rename
    /// variables or find replacements that make the types equal.
    ///
    /// Both operands must belong to this context and meet [`Self::is_subtype`]'s
    /// recursive-input and termination requirements. Identical handles return
    /// immediately without validating references. Otherwise this can perform
    /// two subtype checks, with no work or time limit. It may allocate type
    /// storage and internal variables, but does not generate definition
    /// identifiers or change definitions.
    ///
    /// # Panics
    ///
    /// Panics if a reference reached during a subtype check is undefined or has
    /// the wrong number of arguments.
    ///
    /// ```
    /// use phay_typing::types::{TypeConfig, TypeContext};
    ///
    /// fn empty_pair<T: TypeConfig>(ctx: &mut TypeContext<T>) {
    ///     let bottom = ctx.bottom();
    ///     let top = ctx.top();
    ///     let pair = ctx.product(&bottom, &top);
    ///     assert_ne!(pair, bottom); // Different stored representations.
    ///     assert!(ctx.is_equivalent(&pair, &bottom)); // Both are empty.
    /// }
    /// ```
    pub fn is_equivalent(&mut self, s: &Dnfs, t: &Dnfs) -> bool {
        s == t || (self.is_subtype(s, t) && self.is_subtype(t, s))
    }

    /// Lists the free variables that affect which values `t` describes.
    ///
    /// A variable is **meaningful** when replacing it with the empty type
    /// changes the type's meaning. For example, `A` matters in `A x Int` when
    /// `Int` is nonempty, but not in `A x bottom`: that pair type is always empty.
    ///
    /// Results preserve [`Self::free_vars`]'s order and include only variables
    /// marked free by [`TypeVar::is_free`](crate::types::TypeVar::is_free).
    /// Use [`Self::is_meaningful`] to check a particular variable regardless
    /// of that status.
    ///
    /// This is more expensive than collecting occurrences: each candidate may
    /// need two subtype checks. The context, recursive-input, allocation, and
    /// panic contracts of [`Self::is_subtype`] apply.
    pub fn meaningful_vars(&mut self, t: &Dnfs) -> Vec<T::Var> {
        self.free_vars(t)
            .into_iter()
            .filter(|var| self.is_meaningful(t, var))
            .collect()
    }

    /// Returns whether replacing `var` with the empty type changes `t`'s meaning.
    ///
    /// This checks the supplied variable even if
    /// [`TypeVar::is_free`](crate::types::TypeVar::is_free) returns `false`.
    /// A variable absent from `t`, or occurring only in parts that
    /// cannot affect its values, is not meaningful.
    ///
    /// The comparison uses [`Self::is_equivalent`], not handle equality, and
    /// may need two subtype checks. Its input, allocation, and panic contracts
    /// apply. Use [`Self::meaningful_vars`] to collect all meaningful free variables.
    ///
    /// ```
    /// use phay_typing::types::{TypeConfig, TypeContext};
    ///
    /// fn relevance<T: TypeConfig>(ctx: &mut TypeContext<T>, variable: T::Var) {
    ///     let alpha = ctx.var(variable.clone());
    ///     let empty_pair = ctx.product(&alpha, &ctx.bottom()); // A x bottom
    ///     assert!(!ctx.is_meaningful(&empty_pair, &variable)); // Always empty.
    ///     let outside = ctx.not(&alpha); // ~A
    ///     assert!(ctx.is_meaningful(&outside, &variable)); // Depends on A.
    /// }
    /// ```
    pub fn is_meaningful(&mut self, t: &Dnfs, var: &T::Var) -> bool {
        let bottom = self.bottom();
        let mut sigma = Substitution::new();
        sigma.bind(var.clone(), bottom);
        let without = self.substitute(&sigma, t);
        !self.is_equivalent(t, &without)
    }

    /// Runs bounded emptiness passes until one proves or refutes the root.
    ///
    /// Save the caller's allowances, start at eight additional emptiness levels
    /// and 1,024 solver steps per independent check, and double both after Pending.
    /// Every pass restores depth, ancestor stack lengths, and known instances.
    /// Only completed independent containment answers survive. Restore the original
    /// allowances on a decided return. Shallow work and suspended match attempts are redone
    /// instead of retaining a frontier with conditional proofs.
    ///
    /// On supported inputs, depth and per-match bounds make each pass finite:
    /// the remaining path/variable/partition choices are finite and primitive
    /// operations terminate. Increasing both allowances eventually admits any
    /// finite proof or counterexample and its independent checks.
    /// Per-sibling depth and per-match allowances prevent an earlier branch from
    /// consuming every retry's work before a decisive sibling can run.
    ///
    /// `t` and the query belong to this context with fixed definitions. Recursion
    /// and callback termination requirements are those of the public subtype API.
    /// Diagnostic guard panics/tracing are independent of these allowances.
    fn is_empty(&mut self, q: &mut Query<T>, t: &Dnfs) -> bool {
        let original_limit = q.exploration_limit;
        let original_steps = q.matching_steps;
        let scope = (q.depth, q.products.len(), q.arrows.len(), q.records.len());
        let instances = q.instance_snapshot();
        let mut depth = 8usize;
        let mut steps = 1_024usize;
        loop {
            q.exploration_limit = q.depth.saturating_add(depth);
            q.matching_steps = steps;
            let result = self.empty_at_depth(q, t);
            debug_assert_eq!(
                (q.depth, q.products.len(), q.arrows.len(), q.records.len()),
                scope
            );
            debug_assert_eq!(q.instance_snapshot(), instances);
            match result {
                Decision::Proven | Decision::Refuted => {
                    q.exploration_limit = original_limit;
                    q.matching_steps = original_steps;
                    return result == Decision::Proven;
                }
                Decision::Pending => {
                    depth = depth.saturating_mul(2);
                    steps = steps.saturating_mul(2);
                }
            }
        }
    }

    /// Checks one obligation within the current pass, restoring depth on return.
    ///
    /// Test the exploration cutoff before entering; hitting it returns Pending
    /// without changing scopes. Otherwise increment depth once, unfold aliases
    /// until the outer fields contain no references, then conjoin kind results
    /// with pending-aware AND. When references were unfolded, first try a bounded
    /// independent emptiness proof with every variable protected and no outer
    /// assumptions. Only success shortcuts decomposition; failure or suspension
    /// leaves all guarded proofs available. This avoids expanding recursive
    /// arguments through variable elimination when normalization can decide the
    /// original query directly. Unfolding itself cannot justify ancestor reuse.
    /// Definitions must exclude alias-only cycles.
    ///
    /// Callers must propagate Pending with [`Decision::and`] / [`Decision::or`],
    /// not convert it to false or stop before a decisive sibling. The depth limit
    /// does not bound partition enumeration, primitive operations, or callbacks.
    fn empty_at_depth(&mut self, q: &mut Query<T>, t: &Dnfs) -> Decision {
        if q.depth >= q.exploration_limit {
            #[cfg(test)]
            {
                q.depth_cutoffs += 1;
            }
            return Decision::Pending;
        }
        if let Some(limit) = q.depth_limit
            && q.depth >= limit
        {
            panic!("emptiness depth limit reached ({limit})");
        }

        let had_references = self.has_top_level_references(t);
        #[cfg(test)]
        let had_references = had_references && q.use_memo;
        q.depth += 1;
        let mut unfolded = self.unfold_references(t);
        while self.has_top_level_references(&unfolded) {
            unfolded = self.unfold_references(&unfolded);
        }
        let tracing = q.depth_limit.is_some();
        #[cfg(test)]
        let tracing = tracing && !q.suppress_depth_trace;
        if tracing {
            println!("---");
            println!("{}", self.tree(&unfolded));
        }
        // Prove a recursive obligation independently before Step 4/5 expands
        // variables inside its reference arguments. Matching the resulting
        // transformed ancestors can be much harder than this original query.
        // No outer assumptions enter the core, and failure/Pending is not a
        // refutation under the active assumptions. Keep ordinary decomposition.
        let empty = if had_references
            && poll_subtype(self, &unfolded, &self.bottom(), q.matching_steps) == Poll::Ready(true)
        {
            Decision::Proven
        } else {
            Decision::from(self.basics_are_empty(q, unfolded.basics))
                .and(|| self.products_are_empty(q, unfolded.products))
                .and(|| self.arrows_are_empty(q, unfolded.arrows))
                .and(|| self.records_are_empty(q, unfolded.records))
        };
        q.depth -= 1;
        empty
    }

    /// Conjoins unfolded record paths, erasing only their noncontradictory outer
    /// variable literals for universal emptiness (2026 row paper, Section 3.2).
    /// Nested occurrences keep their shared identities. Unlike product/arrow
    /// elimination, this needs no fresh variables or component substitutions.
    /// Match/install the complete signed clause before erasure and keep its
    /// assumption across every partition. Pop on every normal return, including
    /// Pending; completed descendants must not leak proofs into siblings.
    fn records_are_empty(&mut self, q: &mut Query<T>, root: Bdd) -> Decision {
        let mut paths = self.records.paths(root);
        let mut result = Decision::Proven;
        while let Some(path) = self.records.next_path(&mut paths) {
            let clause = Self::record_clause(path);
            let ty = self.record_clause_type(&clause);
            if q.assumes_record_empty(self, &ty) {
                continue;
            }
            let scope = q.records.len();
            q.records.push(ClauseAssumption {
                clause: ty,
                instance: ty,
                requirements: self.record_clause_requirements(&clause),
                depth: q.depth,
            });
            let components = RecordComponents::new(
                self,
                &clause.positive_constructors,
                clause.negative_constructors,
            );
            let empty = self.record_partitions_are_empty(q, &components, &components.fields, 0);
            debug_assert_eq!(q.records.len(), scope + 1);
            q.records.pop();
            result = result.and(|| empty);
            if result == Decision::Refuted {
                return result;
            }
        }
        result
    }

    /// Checks all assignments of remaining negative records to a named-field
    /// violation or the additional-fields case (Proposition 3.6). Fields shrink
    /// monotonically, so an empty accumulator discharges every extension.
    /// A field permitting absence cannot be empty, even with empty values.
    /// Compose field alternatives with pending-aware OR and assignments with
    /// AND. Only value emptiness calls increase constructor depth; partition
    /// recursion and additional-field processing are not guards.
    fn record_partitions_are_empty(
        &mut self,
        q: &mut Query<T>,
        components: &RecordComponents,
        fields: &[FieldType],
        index: usize,
    ) -> Decision {
        #[cfg(test)]
        {
            q.record_partitions += 1;
        }
        let mut empty_field = Decision::Refuted;
        for field in fields.iter().filter(|field| !field.allows_absence) {
            empty_field = empty_field.or(|| self.empty_at_depth(q, &field.value_type));
            if empty_field == Decision::Proven {
                return empty_field;
            }
        }
        empty_field.or(|| {
            if index == components.negative.len() {
                return Decision::Refuted;
            }
            let mut result = Decision::Proven;
            for label in 0..fields.len() {
                result = result.and(|| {
                    let next = components.exclude(self, fields, index, label);
                    self.record_partitions_are_empty(q, components, &next, index + 1)
                });
                if result == Decision::Refuted {
                    return result;
                }
            }
            if !components.extra_is_covered(index) {
                result = result
                    .and(|| self.record_partitions_are_empty(q, components, fields, index + 1));
            }
            result
        })
    }

    /// Decides every basic-kind path after top-level references have been unfolded.
    ///
    /// Steps 4/5 remove top-level variables; the consumer's n-ary basic predicate
    /// then decides the constructor conjunction. There are no component emptiness
    /// calls or depth cutoffs here, so this kind returns bool rather than Decision.
    /// A nonempty path refutes the whole field; exhausted paths prove it empty.
    fn basics_are_empty(&mut self, q: &mut Query<T>, root: Bdd) -> bool {
        let mut paths = self.basics.paths(root);
        while let Some(path) = self.basics.next_path(&mut paths) {
            let prepared = self.prepare_basic_path(q, path);
            let form = Self::eliminate_positive_basic_variables(prepared);
            let positive: Vec<&T::Basic> = form.positive_constructors.iter().collect();
            let negative: Vec<&T::Basic> = form.negative_constructors.iter().collect();
            if !T::Basic::conjunction_is_empty(&positive, &negative) {
                return false;
            }
        }
        true
    }

    /// Conjoins emptiness decisions for unfolded product paths without normalizing.
    ///
    /// Try ancestors against the original signed conjunction before Steps 4/5
    /// change variables. Otherwise install that clause for its own expansion,
    /// then pop it after Step 6 on every normal outcome, including Pending.
    /// With constructor exclusions, first try a bounded independent emptiness
    /// proof of the complete clause. Speculative positive-component checks can
    /// expand recursive variable arguments before exclusions make them empty.
    /// Never retain descendant emptiness as unconditional or let a Pending path
    /// hide a later refuted path. `root` belongs to this context's product arena.
    fn products_are_empty(&mut self, q: &mut Query<T>, root: Bdd) -> Decision {
        let mut paths = self.products.paths(root);
        let mut result = Decision::Proven;
        while let Some(path) = self.products.next_path(&mut paths) {
            let clause = Self::product_clause(path);
            let ty = self.product_clause_type(&clause);
            // Keep the exclusions in this independent question. Asking only
            // whether a positive component is empty can be much harder, and its
            // failure does not prevent the full signed clause from being empty.
            let precheck = !clause.negative_constructors.is_empty();
            #[cfg(test)]
            let precheck = precheck && q.use_memo;
            if precheck
                && poll_subtype(self, &ty, &self.bottom(), q.matching_steps) == Poll::Ready(true)
            {
                continue;
            }
            if q.assumes_product_empty(self, &ty) {
                continue;
            }
            let scope = q.products.len();
            q.products.push(ClauseAssumption {
                clause: ty,
                instance: ty,
                requirements: self.clause_requirements(ClauseKind::Product, &clause),
                depth: q.depth,
            });
            let instances = q.instance_snapshot();
            let prepared = self.prepare_structured_path(q, clause);
            let form = self.eliminate_positive_product_variables(q, prepared);
            let empty = self.solve_product_constructors(
                q,
                form.positive_constructors,
                form.negative_constructors,
            );
            debug_assert_eq!(q.products.len(), scope + 1);
            q.restore_instances(&instances);
            q.products.pop();
            result = result.and(|| empty);
            if result == Decision::Refuted {
                return result;
            }
        }
        result
    }

    /// Conjoins emptiness decisions for unfolded arrow paths without normalizing.
    ///
    /// Match and install the original clause before variable elimination. Its
    /// assumption must enclose both Step 5 obligations, but descendant assumptions
    /// must be gone before another branch or path runs. Variable elimination does
    /// not increase guard depth. Continue after Pending to find a decisive path.
    /// `root` belongs to this context's arrow arena and has no top-level references.
    fn arrows_are_empty(&mut self, q: &mut Query<T>, root: Bdd) -> Decision {
        let mut paths = self.arrows.paths(root);
        let mut result = Decision::Proven;
        while let Some(path) = self.arrows.next_path(&mut paths) {
            let clause = Self::arrow_clause(path);
            let ty = self.arrow_clause_type(&clause);
            if q.assumes_arrow_empty(self, &ty) {
                continue;
            }
            let scope = q.arrows.len();
            q.arrows.push(ClauseAssumption {
                clause: ty,
                instance: ty,
                requirements: self.clause_requirements(ClauseKind::Arrow, &clause),
                depth: q.depth,
            });
            let instances = q.instance_snapshot();
            let prepared = self.prepare_structured_path(q, clause);
            let empty = self.arrow_normal_form_is_empty(
                q,
                prepared.positive_constructors,
                prepared.negative_constructors,
                prepared.positive_variables,
            );
            debug_assert_eq!(q.arrows.len(), scope + 1);
            q.restore_instances(&instances);
            q.arrows.pop();
            result = result.and(|| empty);
            if result == Decision::Refuted {
                return result;
            }
        }
        result
    }

    /// Classifies an unfolded basic path and removes negative top-level variables.
    /// Basic atoms have no nested type components, so discard Step 4's replacement
    /// map here. Encountering a reference means the caller failed to unfold first.
    fn prepare_basic_path(
        &mut self,
        q: &mut Query<T>,
        path: BddPath<BasicAtom<T::Basic, T::Var, T::DefId>>,
    ) -> PreparedSingleNormalForm<T::Basic, T::Var> {
        let normal = split_path(path, |atom| match atom {
            BasicAtom::Basic(basic) => Ok(basic),
            BasicAtom::Var(var) => Err(var),
            BasicAtom::Ref(_, _) => unreachable!("references are unfolded before path splitting"),
        });
        self.eliminate_negative_variables(q, normal).0
    }

    /// Splits an unfolded product path without changing literals or their order.
    /// Use this original clause for ancestor matching before either variable
    /// elimination step. References may remain in components, not at the top level.
    fn product_clause(
        path: BddPath<ProductAtom<T::Var, T::DefId>>,
    ) -> SingleNormalForm<(Dnfs, Dnfs), T::Var> {
        split_path(path, |atom| match atom {
            ProductAtom::Product(first, second) => Ok((first, second)),
            ProductAtom::Var(var) => Err(var),
            ProductAtom::Ref(_, _) => {
                unreachable!("references are unfolded before path splitting")
            }
        })
    }

    /// Reconstructs the complete original conjunction as a product-only full type.
    /// Retain both variable polarities and bottom in the other kinds: matching
    /// only constructors or losing the kind restriction changes containment.
    /// Rebuild just this path, without normalizing or distributing the parent union.
    fn product_clause_type(&mut self, clause: &SingleNormalForm<(Dnfs, Dnfs), T::Var>) -> Dnfs {
        let mut root = self.products.top();
        for &(first, second) in &clause.positive_constructors {
            let atom = self.products.atom(ProductAtom::Product(first, second));
            root = self.products.intersect(root, atom);
        }
        for &(first, second) in &clause.negative_constructors {
            let atom = self.products.atom(ProductAtom::Product(first, second));
            root = self.products.diff(root, atom);
        }
        for variable in &clause.positive_variables {
            let atom = self.products.atom(ProductAtom::Var(variable.clone()));
            root = self.products.intersect(root, atom);
        }
        for variable in &clause.negative_variables {
            let atom = self.products.atom(ProductAtom::Var(variable.clone()));
            root = self.products.diff(root, atom);
        }
        let mut ty = self.bottom();
        ty.products = root;
        ty
    }

    /// Splits a record path before erasing outer variables. Retain every signed
    /// literal for guarded matching; references may remain only in field values.
    fn record_clause(
        path: BddPath<RecordAtom<T::Var, T::DefId>>,
    ) -> SingleNormalForm<Record, T::Var> {
        split_path(path, |atom| match atom {
            RecordAtom::Record(record) => Ok(record),
            RecordAtom::Var(var) => Err(var),
            RecordAtom::Ref(_, _) => unreachable!("references are unfolded before path splitting"),
        })
    }

    /// Rebuilds only this original signed conjunction in the record arena, with
    /// bottom in the other kinds. Nested references stay opaque. Matching a
    /// constructor-only form instead would lose the original variable literals.
    fn record_clause_type(&mut self, clause: &SingleNormalForm<Record, T::Var>) -> Dnfs {
        let mut root = self.records.top();
        for record in &clause.positive_constructors {
            let atom = self.records.atom(RecordAtom::Record(record.clone()));
            root = self.records.intersect(root, atom);
        }
        for record in &clause.negative_constructors {
            let atom = self.records.atom(RecordAtom::Record(record.clone()));
            root = self.records.diff(root, atom);
        }
        for variable in &clause.positive_variables {
            let atom = self.records.atom(RecordAtom::Var(variable.clone()));
            root = self.records.intersect(root, atom);
        }
        for variable in &clause.negative_variables {
            let atom = self.records.atom(RecordAtom::Var(variable.clone()));
            root = self.records.diff(root, atom);
        }
        Dnfs {
            records: root,
            ..self.bottom()
        }
    }

    /// Factors the original signed record clause for one shared independent
    /// matching witness. Keep record-local top first, then positive/negative
    /// constructors, then both variable polarities. Complements are full types.
    fn record_clause_requirements(
        &mut self,
        clause: &SingleNormalForm<Record, T::Var>,
    ) -> Vec<Dnfs> {
        let universe = Dnfs {
            records: self.records.top(),
            ..self.bottom()
        };
        let mut requirements = vec![universe];
        for record in &clause.positive_constructors {
            let records = self.records.atom(RecordAtom::Record(record.clone()));
            requirements.push(Dnfs {
                records,
                ..self.bottom()
            });
        }
        for record in &clause.negative_constructors {
            let records = self.records.atom(RecordAtom::Record(record.clone()));
            let ty = Dnfs {
                records,
                ..self.bottom()
            };
            requirements.push(self.not(&ty));
        }
        for variable in &clause.positive_variables {
            requirements.push(self.var(variable.clone()));
        }
        for variable in &clause.negative_variables {
            let ty = self.var(variable.clone());
            requirements.push(self.not(&ty));
        }
        requirements
    }

    /// Splits an unfolded arrow path before variable transformations. Preserve
    /// every signed literal and its order for the original ancestor conjunction;
    /// top-level references are a caller error, while nested references are allowed.
    fn arrow_clause(
        path: BddPath<ArrowAtom<T::Var, T::DefId>>,
    ) -> SingleNormalForm<(Dnfs, Dnfs), T::Var> {
        split_path(path, |atom| match atom {
            ArrowAtom::Arrow(domain, codomain) => Ok((domain, codomain)),
            ArrowAtom::Var(var) => Err(var),
            ArrowAtom::Ref(_, _) => unreachable!("references are unfolded before path splitting"),
        })
    }

    /// Reconstructs the complete original conjunction as an arrow-only full type.
    /// Include positive and negative variables, not just function constructors.
    /// Bottom outside the arrow kind keeps a constructor-free clause restricted.
    /// Only this path is rebuilt; the parent union is not normalized or distributed.
    fn arrow_clause_type(&mut self, clause: &SingleNormalForm<(Dnfs, Dnfs), T::Var>) -> Dnfs {
        let mut root = self.arrows.top();
        for &(domain, codomain) in &clause.positive_constructors {
            let atom = self.arrows.atom(ArrowAtom::Arrow(domain, codomain));
            root = self.arrows.intersect(root, atom);
        }
        for &(domain, codomain) in &clause.negative_constructors {
            let atom = self.arrows.atom(ArrowAtom::Arrow(domain, codomain));
            root = self.arrows.diff(root, atom);
        }
        for variable in &clause.positive_variables {
            let atom = self.arrows.atom(ArrowAtom::Var(variable.clone()));
            root = self.arrows.intersect(root, atom);
        }
        for variable in &clause.negative_variables {
            let atom = self.arrows.atom(ArrowAtom::Var(variable.clone()));
            root = self.arrows.diff(root, atom);
        }
        let mut ty = self.bottom();
        ty.arrows = root;
        ty
    }

    /// Builds ordered conjuncts whose intersection is the original product/arrow
    /// clause. `kind` must match these paired components; records use
    /// `record_clause_requirements` instead.
    ///
    /// Put the kind restriction first, then positive constructors in path order,
    /// negative constructors, and positive/negative variables. Even without a
    /// positive constructor the restriction is mandatory. Negative requirements
    /// are full complements; intersecting them with the restriction restores the
    /// original kind-local meaning.
    ///
    /// This order prunes expensive independent matches earlier, but all conjuncts
    /// must share one renaming and substitution witness. Do not solve them
    /// separately, distribute unions, or derive registry order from their order.
    fn clause_requirements(
        &mut self,
        kind: ClauseKind,
        clause: &SingleNormalForm<(Dnfs, Dnfs), T::Var>,
    ) -> Vec<Dnfs> {
        let mut universe = self.bottom();
        let constructor = match kind {
            ClauseKind::Product => {
                universe.products = self.products.top();
                Self::product
            }
            ClauseKind::Arrow => {
                universe.arrows = self.arrows.top();
                Self::arrow
            }
            ClauseKind::Record => {
                unreachable!("record clauses have field descriptions, not paired components")
            }
        };
        let mut requirements = vec![universe];
        for (first, second) in &clause.positive_constructors {
            requirements.push(constructor(self, first, second));
        }
        for (first, second) in &clause.negative_constructors {
            let ty = constructor(self, first, second);
            requirements.push(self.not(&ty));
        }
        for variable in &clause.positive_variables {
            requirements.push(self.var(variable.clone()));
        }
        for variable in &clause.negative_variables {
            let ty = self.var(variable.clone());
            requirements.push(self.not(&ty));
        }
        requirements
    }

    /// Applies Step 4 to a product/arrow clause and all nested variable occurrences.
    /// Replace each negative alpha by fresh positive beta at the top level, and
    /// simultaneously substitute alpha -> ~beta in both signs of constructors.
    /// The same substitution spans every component; definitions remain closed
    /// behind their rewritten arguments. No constructor guard is entered here.
    fn prepare_structured_path(
        &mut self,
        q: &mut Query<T>,
        normal: SingleNormalForm<(Dnfs, Dnfs), T::Var>,
    ) -> PreparedSingleNormalForm<(Dnfs, Dnfs), T::Var> {
        let (mut prepared, replacements) = self.eliminate_negative_variables(q, normal);
        if replacements.is_empty() {
            return prepared;
        }

        let mut substitution = Substitution::new();
        for (source, target) in replacements {
            let target = self.var(target);
            let complement = self.not(&target);
            substitution.bind(source, complement);
        }
        q.instantiate_assumptions(self, &substitution);
        prepared.positive_constructors =
            self.substitute_components(&substitution, prepared.positive_constructors);
        prepared.negative_constructors =
            self.substitute_components(&substitution, prepared.negative_constructors);
        prepared
    }

    /// Applies one simultaneous full-type substitution to both components of
    /// each signed constructor supplied by the caller. This rewrites nested
    /// syntax, not the constructor's outer polarity or the enclosing clause.
    fn substitute_components(
        &mut self,
        substitution: &Substitution<T>,
        constructors: Vec<(Dnfs, Dnfs)>,
    ) -> Vec<(Dnfs, Dnfs)> {
        constructors
            .into_iter()
            .map(|(first, second)| {
                (
                    self.substitute(substitution, &first),
                    self.substitute(substitution, &second),
                )
            })
            .collect()
    }

    /// Conjoins full component types, using global top when no positives exist.
    /// Components may describe any kind even though the parent constructor is
    /// kind-restricted. Every handle must belong to this context.
    fn intersect_all(&mut self, parts: impl IntoIterator<Item = Dnfs>) -> Dnfs {
        let mut result = self.top();
        for part in parts {
            result = self.intersect(&result, &part);
        }
        result
    }

    /// Unions full component types, using global bottom for no exclusions or
    /// domains. Do not restrict components to their enclosing constructor's kind.
    fn union_all(&mut self, parts: impl IntoIterator<Item = Dnfs>) -> Dnfs {
        let mut result = self.bottom();
        for part in parts {
            result = self.union(&result, &part);
        }
        result
    }

    /// Drops positive variables after Step 4 for the basic-kind emptiness test.
    ///
    /// With universally quantified assignments, `P & alpha <= N` holds for all
    /// alpha exactly when `P <= N` (Lemma 3.11). Basic atoms have no nested
    /// occurrences to substitute. Do not drop substitutable tally variables by
    /// this rule; the normalizer has a separate rule for protected variables.
    fn eliminate_positive_basic_variables(
        prepared: PreparedSingleNormalForm<T::Basic, T::Var>,
    ) -> ConstructorNormalForm<T::Basic> {
        ConstructorNormalForm {
            positive_constructors: prepared.positive_constructors,
            negative_constructors: prepared.negative_constructors,
        }
    }

    /// Converts positive product variables into fresh pair constructors (Step 5).
    ///
    /// For each alpha, add fresh gamma1 x gamma2 positively and substitute
    /// alpha -> (gamma1 x gamma2) | alpha in all existing positive and negative
    /// components (Lemma 3.13). Build one simultaneous substitution: following
    /// its self-reference would be incorrect. Returned top-level literals are
    /// constructor-only, but arbitrary variables can remain nested.
    fn eliminate_positive_product_variables(
        &mut self,
        q: &mut Query<T>,
        prepared: PreparedSingleNormalForm<(Dnfs, Dnfs), T::Var>,
    ) -> ConstructorNormalForm<(Dnfs, Dnfs)> {
        let PreparedSingleNormalForm {
            positive_constructors,
            negative_constructors,
            positive_variables,
        } = prepared;
        let mut substitution = Substitution::new();
        let mut fresh_products = Vec::with_capacity(positive_variables.len());
        for alpha in positive_variables {
            let first_var = q.fresh(&mut self.vars);
            let second_var = q.fresh(&mut self.vars);
            let first = self.var(first_var);
            let second = self.var(second_var);
            let product = self.product(&first, &second);
            let var_alpha = self.var(alpha.clone());
            let replacement = self.union(&product, &var_alpha);
            substitution.bind(alpha, replacement);
            fresh_products.push((first, second));
        }
        q.instantiate_assumptions(self, &substitution);
        let mut positive = self.substitute_components(&substitution, positive_constructors);
        positive.extend(fresh_products);
        let negative = self.substitute_components(&substitution, negative_constructors);
        ConstructorNormalForm {
            positive_constructors: positive,
            negative_constructors: negative,
        }
    }

    /// Builds one required Step 5 obligation for a positive arrow variable.
    ///
    /// Both variants add fresh gamma1 -> gamma2 positively. Plain substitutes
    /// alpha -> (gamma1 -> gamma2) | alpha in all components. Subtracted uses
    /// alpha -> ((gamma1 -> gamma2) \ (1 -> 0)) | alpha and adds 1 -> 0 negatively
    /// at the top level. Both are needed because the diverging-function type
    /// 1 -> 0 is a subtype of every arrow (Lemma 3.14).
    ///
    /// This helper processes only alpha. Other top-level variables are owned by
    /// `arrow_normal_form_is_empty`, which must check both results at the same
    /// guard depth. Fresh variables must be separate from all existing names.
    fn eliminate_positive_arrow_variable(
        &mut self,
        q: &mut Query<T>,
        positive: &[(Dnfs, Dnfs)],
        negative: &[(Dnfs, Dnfs)],
        alpha: &T::Var,
        branch: ArrowBranch,
    ) -> ConstructorNormalForm<(Dnfs, Dnfs)> {
        let first_var = q.fresh(&mut self.vars);
        let second_var = q.fresh(&mut self.vars);
        let first = self.var(first_var);
        let second = self.var(second_var);
        let arrow = self.arrow(&first, &second);
        let var_alpha = self.var(alpha.clone());

        let (replacement, one_zero) = match branch {
            ArrowBranch::Subtracted => {
                let top = self.top();
                let bottom = self.bottom();
                let one_zero = self.arrow(&top, &bottom);
                let difference = self.diff(&arrow, &one_zero);
                (self.union(&difference, &var_alpha), Some((top, bottom)))
            }
            ArrowBranch::Plain => (self.union(&arrow, &var_alpha), None),
        };

        let mut substitution = Substitution::new();
        substitution.bind(alpha.clone(), replacement);
        q.instantiate_assumptions(self, &substitution);

        let mut new_positive = self.substitute_components(&substitution, positive.to_vec());
        new_positive.push((first, second));
        let mut new_negative = self.substitute_components(&substitution, negative.to_vec());
        if let Some(one_zero) = one_zero {
            new_negative.push(one_zero);
        }
        ConstructorNormalForm {
            positive_constructors: new_positive,
            negative_constructors: new_negative,
        }
    }

    /// Eliminates remaining positive arrow variables, then runs constructor emptiness.
    ///
    /// Inputs have completed Step 4. Each variable creates two conjunctive
    /// obligations, potentially 2^n leaves, explored one variable at a time
    /// without storing a full frontier. Refuted stops the conjunction; Pending
    /// still runs the other branch so a finite counterexample cannot be starved.
    /// Keep the caller's original clause assumption active across both branches.
    /// Transformations do not increment guard depth or carry descendant scopes
    /// into the sibling obligation.
    fn arrow_normal_form_is_empty(
        &mut self,
        q: &mut Query<T>,
        positive: Vec<(Dnfs, Dnfs)>,
        negative: Vec<(Dnfs, Dnfs)>,
        mut variables: Vec<T::Var>,
    ) -> Decision {
        let Some(alpha) = variables.pop() else {
            return self.solve_arrow_constructors(q, positive, negative);
        };
        let instances = q.instance_snapshot();
        let plain = self.eliminate_positive_arrow_variable(
            q,
            &positive,
            &negative,
            &alpha,
            ArrowBranch::Plain,
        );
        let first = self.arrow_normal_form_is_empty(
            q,
            plain.positive_constructors,
            plain.negative_constructors,
            variables.clone(),
        );
        q.restore_instances(&instances);
        let result = first.and(|| {
            let subtracted = self.eliminate_positive_arrow_variable(
                q,
                &positive,
                &negative,
                &alpha,
                ArrowBranch::Subtracted,
            );
            self.arrow_normal_form_is_empty(
                q,
                subtracted.positive_constructors,
                subtracted.negative_constructors,
                variables,
            )
        });
        q.restore_instances(&instances);
        result
    }

    /// Starts product constructor decomposition after top-level variable elimination.
    ///
    /// Intersect positive first and second components separately, then require
    /// coverage for every partition of negative atoms (Step 6, Lemma 3.15).
    /// An empty positive list leaves both accumulators at global top,
    /// representing the whole product universe. Nested variables/references
    /// remain meaningful and are checked by component emptiness calls.
    fn solve_product_constructors(
        &mut self,
        q: &mut Query<T>,
        positive: Vec<(Dnfs, Dnfs)>,
        negative: Vec<(Dnfs, Dnfs)>,
    ) -> Decision {
        let first_positive = self.intersect_all(positive.iter().map(|(first, _)| *first));
        let second_positive = self.intersect_all(positive.iter().map(|(_, second)| *second));
        let covered = (self.bottom(), self.bottom());
        self.product_partitions_are_covered(
            q,
            &first_positive,
            &second_positive,
            &covered,
            &negative,
            0,
        )
    }

    /// Checks all negative-product assignments extending the current partial partition.
    ///
    /// `covered.0` unions first components assigned to one side; `covered.1`
    /// unions second components assigned to the other. `index` is the next
    /// unassigned negative atom. A partition succeeds if either positive
    /// component minus its coverage is empty. Coverage only grows, so proving
    /// either emptiness now discharges every extension of this partition.
    ///
    /// Otherwise both assignments of the next negative atom are required.
    /// Compose component alternatives with pending-aware OR and partition
    /// requirements with AND; a cutoff in one arm must not hide a decisive
    /// sibling. Only component emptiness calls enter a deeper guard scope.
    fn product_partitions_are_covered(
        &mut self,
        q: &mut Query<T>,
        first_positive: &Dnfs,
        second_positive: &Dnfs,
        covered: &(Dnfs, Dnfs),
        negative: &[(Dnfs, Dnfs)],
        index: usize,
    ) -> Decision {
        let uncovered_first = self.diff(first_positive, &covered.0);
        self.empty_at_depth(q, &uncovered_first)
            .or(|| {
                let uncovered_second = self.diff(second_positive, &covered.1);
                self.empty_at_depth(q, &uncovered_second)
            })
            .or(|| {
                let Some(&(first, second)) = negative.get(index) else {
                    return Decision::Refuted;
                };
                let with_first = (self.union(&covered.0, &first), covered.1);
                self.product_partitions_are_covered(
                    q,
                    first_positive,
                    second_positive,
                    &with_first,
                    negative,
                    index + 1,
                )
                .and(|| {
                    let with_second = (covered.0, self.union(&covered.1, &second));
                    self.product_partitions_are_covered(
                        q,
                        first_positive,
                        second_positive,
                        &with_second,
                        negative,
                        index + 1,
                    )
                })
            })
    }

    /// Searches for a negative arrow excluded by the positive conjunction (Step 6).
    ///
    /// A witness t0 -> s0 requires both domain coverage by all positive domains
    /// and `arrow_phi(t0, ~s0, positives)` (Lemma 3.16). No negative arrows means
    /// no witness. A Pending candidate must not hide a later successful one.
    ///
    /// Keep coverage separate: Phi's non-strict condition permits the codomain
    /// disjunct even for the full positive subset. That subset must instead
    /// cover t0. Without this additional requirement, s0 = top would accept an
    /// uncovered domain merely because ~s0 is empty.
    fn solve_arrow_constructors(
        &mut self,
        q: &mut Query<T>,
        positive: Vec<(Dnfs, Dnfs)>,
        negative: Vec<(Dnfs, Dnfs)>,
    ) -> Decision {
        let all_domains = self.union_all(positive.iter().map(|(domain, _)| *domain));
        let mut result = Decision::Refuted;
        for (domain, codomain) in negative {
            let uncovered = self.diff(&domain, &all_domains);
            let candidate = self.empty_at_depth(q, &uncovered).and(|| {
                let not_codomain = self.not(&codomain);
                self.arrow_phi(q, domain, not_codomain, &positive)
            });
            result = result.or(|| candidate);
            if result == Decision::Proven {
                return result;
            }
        }
        result
    }

    /// Evaluates Phi^0 for all subsets of the remaining positive arrows.
    ///
    /// `t1` is the negative domain minus selected positive domains. `t2` is the
    /// negated negative codomain intersected with omitted positive codomains.
    /// Both shrink as choices are made, so either proven empty accumulator
    /// discharges every extension. Otherwise both inclusion/omission branches
    /// are mandatory. Pending-aware OR/AND preserves decisive siblings.
    ///
    /// The caller must separately check full-subset domain coverage; this helper
    /// alone deliberately accepts the non-strict codomain alternative there.
    fn arrow_phi(
        &mut self,
        q: &mut Query<T>,
        t1: Dnfs,
        t2: Dnfs,
        positive: &[(Dnfs, Dnfs)],
    ) -> Decision {
        self.empty_at_depth(q, &t1)
            .or(|| self.empty_at_depth(q, &t2))
            .or(|| {
                let Some(&(domain, codomain)) = positive.first() else {
                    return Decision::Refuted;
                };
                let rest = &positive[1..];
                let t2_with_codomain = self.intersect(&t2, &codomain);
                self.arrow_phi(q, t1, t2_with_codomain, rest).and(|| {
                    let t1_without_domain = self.diff(&t1, &domain);
                    self.arrow_phi(q, t1_without_domain, t2, rest)
                })
            })
    }

    /// Replaces each negative top-level alpha literal with fresh positive beta.
    /// Returns alpha/beta identities so structured preparation can also apply
    /// alpha -> ~beta inside constructors (Step 4, Lemma 3.10). Existing positive
    /// variables and constructor vectors retain their order and syntax here.
    /// Consumer free/bound status does not affect this universally quantified rule.
    fn eliminate_negative_variables<C>(
        &mut self,
        q: &mut Query<T>,
        normal: SingleNormalForm<C, T::Var>,
    ) -> NegativeElimination<C, T::Var> {
        let mut positive_variables = normal.positive_variables;
        let mut replacements = Vec::with_capacity(normal.negative_variables.len());
        for source in normal.negative_variables {
            let target = q.fresh(&mut self.vars);
            positive_variables.push(target.clone());
            replacements.push((source, target));
        }
        (
            PreparedSingleNormalForm {
                positive_constructors: normal.positive_constructors,
                negative_constructors: normal.negative_constructors,
                positive_variables,
            },
            replacements,
        )
    }
}

/// Classifies each signed atom of one unfolded path without interpreting it.
/// `Ok` identifies constructors and `Err` variables. Preserve encounter order
/// within each polarity/category. The kind-specific classifier must reject
/// top-level references, which should already have been unfolded; nested
/// components remain opaque here.
fn split_path<A, C, V>(
    path: BddPath<A>,
    mut classify: impl FnMut(A) -> Result<C, V>,
) -> SingleNormalForm<C, V> {
    let mut positive_constructors = Vec::new();
    let mut negative_constructors = Vec::new();
    let mut positive_variables = Vec::new();
    let mut negative_variables = Vec::new();
    for atom in path.positive {
        match classify(atom) {
            Ok(constructor) => positive_constructors.push(constructor),
            Err(var) => positive_variables.push(var),
        }
    }
    for atom in path.negative {
        match classify(atom) {
            Ok(constructor) => negative_constructors.push(constructor),
            Err(var) => negative_variables.push(var),
        }
    }
    SingleNormalForm {
        positive_constructors,
        negative_constructors,
        positive_variables,
        negative_variables,
    }
}

#[cfg(test)]
mod tests;
