//! Configure, construct, and combine types for your language.
//!
//! A [`TypeContext`] owns your types and their definitions. Each constructed
//! type is represented by a [`Dnfs`] handle. Types describe sets of possible
//! values; you can build basic types, pairs (product types), functions (arrow
//! types), structural records, type variables, and references to parameterized
//! definitions.
//!
//! # Supplying your language's types
//!
//! Implement [`TypeConfig`] to select the representations your context uses:
//! - [`TypeBasic`] describes basic types, such as your numbers or strings, and
//!   defines how they overlap or contain one another.
//! - [`TypeVar`] identifies type variables using a representation you choose.
//!   [`VarSource`] lets library operations generate additional unique variables.
//! - [`TypeDefId`] identifies type definitions using a representation you choose.
//!   [`DefSource`] supplies unique identifiers when tallying needs to create
//!   anonymous recursive types.
//! - [`TypeConfig::Label`] identifies compile-time record fields; it is separate
//!   from value types and requires no hashing or ordering.
//!
//! Construct a context with [`TypeContext::new`], supplying both sources. The
//! crate provides no built-in basic types; their meaning comes from you.
//! You can construct your own variables and definition identifiers directly,
//! without using either source. Keep consumer-chosen and generated names from
//! colliding, for example by using separate namespaces or enum variants.
//!
//! # Building types
//!
//! Combine types with union (values in either type), intersection (values in
//! both), complement (values outside a type), or difference (values in the
//! first but not the second). [`TypeContext::top`] contains every supported
//! value; [`TypeContext::bottom`] is empty. Basic values, pairs, functions, and
//! records are distinct categories: for example, intersecting a basic type with
//! a pair type gives the empty type.
//!
//! Use [`TypeContext::basic`], [`TypeContext::product`], [`TypeContext::arrow`],
//! and [`TypeContext::record`] to construct types of each kind.
//!
//! Register type definitions with [`TypeContext::define`] and refer to them
//! with [`TypeContext::reference`]. You choose their identifiers, such as fully
//! qualified names from your language. Recursive definitions can reference
//! their own identifiers before their bodies are registered. A body can use
//! only its declared type parameters; pass other variables explicitly as
//! reference arguments. Callers must ensure recursion meets the requirements
//! of the operations they use; see [`TypeContext::is_subtype`].
//!
//! # Keeping and comparing types
//!
//! Keep each handle in the context that created it. Mixing contexts is
//! unsupported and is not detected. Handle equality compares stored
//! representations, not the sets of values they describe. To compare meaning,
//! use [`TypeContext::is_subtype`] or [`TypeContext::is_equivalent`]. To inspect
//! a type, use [`TypeContext::display`] for a formula or [`TypeContext::tree`]
//! for its stored structure.

use crate::bdd::{Bdd, BddContext};
use std::fmt;

/// Selects your language's basic types, field labels, variable names, definition
/// names, and sources for generated names.
///
/// Implement this trait to configure a [`TypeContext`]. The crate supplies the
/// type operations; you supply the meaning of basic types through [`TypeBasic`].
pub trait TypeConfig {
    /// Field-label identities and diagnostic names. Labels are not value types;
    /// equality identifies the same field. No hashing or ordering is required.
    type Label: Clone + Eq + fmt::Debug + fmt::Display;
    /// Variable identities and their free/bound status.
    type Var: TypeVar;
    /// Basic types and the relationships between them.
    type Basic: TypeBasic;
    /// Identities of named or generated type definitions.
    type DefId: TypeDefId;
    /// Generates additional unique variables for library operations.
    type Vars: VarSource<Var = Self::Var>;
    /// Generates unique identifiers for anonymous recursive types from tallying.
    type Defs: DefSource<DefId = Self::DefId>;
}

/// Generates unique variables for instantiation, subtyping, and tallying.
///
/// Pass a source to [`TypeContext::new`]. You can also construct variables
/// directly and pass them to [`TypeContext::var`]; your language's chosen names
/// do not have to come from this source.
///
/// Keep generated variables distinct from all variables already in use, including
/// consumer-chosen ones. Separate namespaces or enum variants can prevent
/// collisions. Do not later reuse a generated name for an unrelated variable.
/// The context does not check variable uniqueness.
pub trait VarSource {
    /// The variable representation selected by your [`TypeConfig`].
    type Var: TypeVar;
    /// Returns a variable distinct from every previous result and every variable
    /// the consumer considers in use.
    ///
    /// The implementation also chooses its [`TypeVar::is_free`] status; the
    /// context does not change that status.
    fn fresh(&mut self) -> Self::Var;
}

/// Generates unique definition identifiers when tallying produces recursive types.
///
/// Pass a source to [`TypeContext::new`]. Your own definitions can use identifiers
/// you choose, such as fully qualified names, without calling this source.
///
/// Generated identifiers must avoid consumer-chosen names, previous results,
/// and reserved names whose definitions have not yet been registered. A reserved
/// namespace such as `AnonType#1`, or separate enum variants, can prevent
/// collisions. Coordinate sources if contexts share an identifier namespace.
///
/// [`TypeContext::fresh_def_id`] rejects identifiers already known to its context
/// and reserves successful results. The source remains responsible for avoiding
/// names used elsewhere.
pub trait DefSource {
    /// The definition identifier representation selected by your [`TypeConfig`].
    type DefId: TypeDefId;
    /// Returns an identifier distinct from every previous result and every
    /// identifier the consumer considers in use, including reserved names.
    /// The consumer must not later use it for an unrelated definition.
    fn fresh(&mut self) -> Self::DefId;
}

/// The identity and free/bound status of a type variable in your language.
///
/// Equality identifies occurrences of the same variable. Construct variables
/// however your language requires and pass them to [`TypeContext::var`]. They
/// need not come from [`VarSource`], but must not collide with generated names
/// for unrelated variables.
///
/// [`Self::is_free`] controls variable collection and generalization, not whether
/// a variable can be substituted or solved for. [`fmt::Display`] supplies the
/// variable's name in rendered types. No hashing or ordering is required.
pub trait TypeVar: Clone + Eq + fmt::Debug + fmt::Display {
    /// Returns whether this variable is eligible for free-variable collection
    /// and generalization.
    ///
    /// [`TypeContext::free_vars`], [`TypeContext::meaningful_vars`], and
    /// [`TypeContext::generalize`] select only variables for which this is `true`.
    /// Substitution and tallying can replace either kind of variable; use
    /// tallying's `protected` argument to prevent replacement.
    fn is_free(&self) -> bool;
}

/// The identity of a named or generated type definition.
///
/// Choose identifiers however your language requires, such as fully qualified
/// names, and register bodies with [`TypeContext::define`]. Your identifiers
/// need not come from [`DefSource`], but must not collide with generated names
/// for unrelated definitions.
///
/// Equality identifies references to the same definition. The library does not
/// interpret the identifier's structure. [`fmt::Display`] supplies its name in
/// rendered types; no hashing or ordering is required.
pub trait TypeDefId: Clone + Eq + fmt::Debug + fmt::Display {}

/// A basic type in your language, such as numbers, strings, or a tag.
///
/// Basic types describe values other than pairs and functions. They can overlap
/// or contain one another; for example, integers can be a subtype of numbers.
/// Implement [`Self::conjunction_is_empty`] to define these relationships.
/// Subtyping and constraint solving rely on its answers being exact.
///
/// Equality identifies the same basic type; distinct values may still describe
/// overlapping or equivalent types. [`fmt::Display`] supplies their names in
/// rendered types. The library does not inspect their internal representation.
///
/// # Hierarchy without partial overlaps
///
/// Use [`Self::containment_conjunction_is_empty`] when overlapping types always
/// contain one another and the helper's other requirements hold. Here, `Integer`
/// is wholly inside `Number`, while `Text` is disjoint from both. These are the
/// only basic types; numbers include non-integers, and all three are nonempty.
///
/// ```
/// use phay_typing::types::TypeBasic;
///
/// #[derive(Clone, Debug, PartialEq, Eq)]
/// enum Basics {
///     Number,
///     Integer,
///     Text,
/// }
///
/// impl std::fmt::Display for Basics {
///     fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
///         write!(f, "{self:?}")
///     }
/// }
///
/// impl TypeBasic for Basics {
///     fn conjunction_is_empty(positive: &[&Self], negative: &[&Self]) -> bool {
///         Self::containment_conjunction_is_empty(
///             positive,
///             negative,
///             &[Self::Number, Self::Text], // Together, all basic values.
///             |a, b| a == b || matches!((a, b), (Self::Integer, Self::Number)),
///         )
///     }
/// }
///
/// use Basics::{Integer, Number, Text};
///
/// assert!(Integer.is_subtype_of(&Number)); // Every integer is a number.
/// assert!(!Number.is_subtype_of(&Integer)); // Not every number is an integer.
/// assert!(!Integer.overlaps(&Text)); // No value is both an integer and text.
///
/// // Starting with all basic values, excluding Number and Text leaves nothing.
/// assert!(Basics::conjunction_is_empty(&[], &[&Number, &Text]));
/// ```
///
/// # Partially overlapping types
///
/// Implement [`Self::conjunction_is_empty`] directly when types share values
/// without either containing the other. This example's entire basic universe
/// is `{0, 1, 2}`: `Low` contains `{0, 1}`, and `High` contains `{1, 2}`.
/// Neither contains the other, so the containment helper cannot be used. For
/// this tiny universe, testing every value gives a simple exact implementation:
///
/// ```
/// use phay_typing::types::TypeBasic;
///
/// #[derive(Clone, Debug, PartialEq, Eq)]
/// enum Basics {
///     Low,
///     High,
/// }
///
/// impl Basics {
///     fn contains(&self, value: u8) -> bool {
///         match self {
///             Self::Low => matches!(value, 0 | 1),
///             Self::High => matches!(value, 1 | 2),
///         }
///     }
/// }
///
/// impl std::fmt::Display for Basics {
///     fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
///         write!(f, "{self:?}")
///     }
/// }
///
/// impl TypeBasic for Basics {
///     fn conjunction_is_empty(positive: &[&Self], negative: &[&Self]) -> bool {
///         // Empty means no value is in every positive type and no negative type.
///         !(0..=2).any(|value| {
///             positive.iter().all(|ty| ty.contains(value))
///                 && negative.iter().all(|ty| !ty.contains(value))
///         })
///     }
/// }
///
/// use Basics::{High, Low};
///
/// assert!(Low.overlaps(&High)); // Both contain 1.
/// assert!(!Low.is_subtype_of(&High)); // Low also contains 0.
/// assert!(!High.is_subtype_of(&Low)); // High also contains 2.
/// assert!(!Basics::conjunction_is_empty(&[&Low, &High], &[])); // {1} remains.
/// assert!(!Basics::conjunction_is_empty(&[&Low], &[&High])); // {0} remains.
/// assert!(Basics::conjunction_is_empty(&[], &[&Low, &High])); // Nothing remains.
/// ```
pub trait TypeBasic: Clone + Eq + fmt::Debug + fmt::Display {
    /// Returns whether no basic value belongs to every `positive` type while
    /// belonging to none of the `negative` types.
    ///
    /// For example, with positives `[Number]` and negatives `[Integer]`, return
    /// `true` only if there are no non-integer numbers. With no positives, start
    /// from all basic values; with no negatives, exclude nothing. Neither pairs
    /// nor functions are part of this universe.
    ///
    /// The answer must be exact for any combination, not just pairs of types.
    /// The method must terminate and agree with any overrides of
    /// [`Self::is_subtype_of`] and [`Self::overlaps`].
    fn conjunction_is_empty(positive: &[&Self], negative: &[&Self]) -> bool;

    /// Returns whether every value of this basic type also belongs to `other`.
    fn is_subtype_of(&self, other: &Self) -> bool {
        Self::conjunction_is_empty(&[self], &[other])
    }

    /// Returns whether at least one value belongs to both basic types.
    fn overlaps(&self, other: &Self) -> bool {
        !Self::conjunction_is_empty(&[self, other], &[])
    }

    /// Answers [`Self::conjunction_is_empty`] using a containment predicate
    /// when basic types form a hierarchy without partial overlaps.
    ///
    /// `is_subtype(a, b)` must return whether every value of `a` belongs to `b`.
    /// Use a direct predicate: calling the default [`Self::is_subtype_of`] here
    /// would recurse if `conjunction_is_empty` delegates to this helper.
    /// The entire family of basic types must satisfy all these requirements:
    ///
    /// - every basic type contains at least one value;
    /// - any two basic types are disjoint or one contains the other;
    /// - no basic type is covered by finitely many basic types strictly
    ///   contained in it (`Integer` with single-value types qualifies; a
    ///   finite enumeration like `Bool = True | False` does not, if all three
    ///   are basic types);
    /// - `universe_roots` lists the largest basic types, none contained in a
    ///   larger basic type. These roots are pairwise disjoint and together
    ///   contain every basic value.
    ///
    /// These requirements are not validated. For partial overlaps, empty basic
    /// types, or finite covers by smaller types, implement
    /// [`Self::conjunction_is_empty`] directly instead.
    fn containment_conjunction_is_empty(
        positive: &[&Self],
        negative: &[&Self],
        universe_roots: &[Self],
        is_subtype: impl Fn(&Self, &Self) -> bool,
    ) -> bool {
        if positive.is_empty() {
            return universe_roots.iter().all(|root| {
                negative
                    .iter()
                    .copied()
                    .any(|excluded| is_subtype(root, excluded))
            });
        }

        let mut included = positive[0];
        for &candidate in &positive[1..] {
            if is_subtype(included, candidate) {
                continue;
            }
            if is_subtype(candidate, included) {
                included = candidate;
                continue;
            }
            return true;
        }

        negative
            .iter()
            .copied()
            .any(|excluded| is_subtype(included, excluded))
    }
}

/// Whether labels not explicitly listed by a record constructor may be present.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecordOpenness {
    /// Additional fields may contain values of any type.
    Open,
    /// Additional fields must be absent.
    Closed,
}

/// Possible field values and an independent permission for absence.
///
/// The two fields describe the allowed outcomes together:
///
/// | `value_type` | `allows_absence` | Meaning |
/// | --- | --- | --- |
/// | Nonempty `T` | `false` | Present, with a value of type `T` |
/// | Nonempty `T` | `true` | Either present with `T`, or missing |
/// | Bottom | `true` | Missing only: must be absent |
/// | Bottom | `false` | No possible outcome |
///
/// Bottom means no values. Setting `allows_absence` to `false` excludes the
/// missing outcome; it does not guarantee that a present value is possible.
/// Projecting from a bottom record type gives no possible outcome because
/// there are no records to read from, not because a field is missing.
///
/// Absence is not an ordinary value and does not add a consumer-defined nil
/// type. All value handles must belong to the context constructing the record.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FieldType {
    /// Allowed values when the field is present, as a full type.
    pub value_type: Dnfs,
    /// Whether a missing field is allowed.
    pub allows_absence: bool,
}

impl FieldType {
    /// Requires the field to be present with a value of `value_type`.
    pub fn required(value_type: Dnfs) -> Self {
        Self {
            value_type,
            allows_absence: false,
        }
    }

    /// Permits absence or a present value of `value_type`.
    /// Use [`TypeContext::absent_field`] for a field that must be absent.
    pub fn optional(value_type: Dnfs) -> Self {
        Self {
            value_type,
            allows_absence: true,
        }
    }
}

/// An operand is outside the domain of a [`TypeContext`] record operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordOperationError {
    /// At least one operand can contain a non-record value under a shared
    /// variable assignment. Restrict it to records before applying the operation.
    NotRecord,
}

impl fmt::Display for RecordOperationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("record operation requires record-only operands")
    }
}

impl std::error::Error for RecordOperationError {}

/// A type constructed by a [`TypeContext`], describing basic values, pairs,
/// functions, records, or a combination of them.
///
/// This is a copyable handle, not an independently owned copy of type storage.
/// Use it only with the context that created it. Mixing contexts is unsupported
/// and is not detected.
///
/// Equality and hashing compare stored representations, not meaning. Different
/// handles can describe the same values; use [`TypeContext::is_equivalent`] to
/// check that. [`TypeContext::simplify`] may reduce the representation but does
/// not make handle equality a semantic comparison. Hashing this handle does not
/// require your variables, basic types, or definition identifiers to implement
/// `Hash`.
///
/// # Representation
///
/// The four fields describe disjoint portions of the complete type; their
/// union is the type's full set of values. Each field is a BDD handle in its
/// own kind-specific arena. Top in a field means every value of that kind,
/// not every supported value. Nonterminal handles from different fields are
/// not interchangeable, even when their indexes are equal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Dnfs {
    /// Basic-value condition in the owning context's basic arena.
    pub(crate) basics: Bdd,
    /// Pair-value condition in the owning context's product arena.
    pub(crate) products: Bdd,
    /// Function-value condition in the owning context's arrow arena.
    pub(crate) arrows: Bdd,
    /// Record-value condition in the owning context's record arena.
    pub(crate) records: Bdd,
}

/// Conditions interned in the basic BDD arena, interpreted only for basic values.
/// Variables and references also occur in the other arenas as restrictions of
/// the same full type, not as independent per-kind assignments. Equality is
/// structural; semantic relationships between Basic values come from TypeBasic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum BasicAtom<B, V, D> {
    /// Opaque consumer type; no nested Dnfs components are inspected here.
    Basic(B),
    /// Basic-valued portion of a full consumer variable.
    Var(V),
    /// Basic-valued portion of a definition instance. Arguments are full types
    /// in the owning context; the body is resolved only when semantically reached.
    Ref(D, Vec<Dnfs>),
}

/// Conditions interned in the product arena, interpreted only for pairs.
/// Components and arguments are full context-local types. Interning compares
/// their handles rather than semantic equivalence, so equivalent product atoms
/// need not share an identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ProductAtom<V, D> {
    /// First and second component requirements, not kind-local BDD handles.
    Product(Dnfs, Dnfs),
    /// Pair-valued portion of the same variable used in other kind arenas.
    Var(V),
    /// Pair-valued portion of a definition instance, with positional full-type args.
    Ref(D, Vec<Dnfs>),
}

/// Conditions interned in the arrow arena, interpreted only for functions.
/// Domain/codomain variance is handled by semantic algorithms, not BDD ordering
/// or atom equality. Components and arguments use full types in the same context.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ArrowAtom<V, D> {
    /// Domain and codomain requirements in the reference arrow semantics.
    Arrow(Dnfs, Dnfs),
    /// Function-valued portion of the same variable used in other kind arenas.
    Var(V),
    /// Function-valued portion of a definition instance; bodies stay out of atoms.
    Ref(D, Vec<Dnfs>),
}

/// Stable context-local label index. Ordering is private first-intern order,
/// not a requirement on consumer labels or a claim about their semantics.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct LabelId(usize);

/// A record constructor's explicit fields in strictly increasing label-ID order.
/// Values are full context-local types; absence and openness are independent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Record {
    /// Explicit field overrides, sorted by stable internal label identity.
    pub(crate) fields: Vec<(LabelId, FieldType)>,
    /// Default presence policy for every label outside `fields`.
    pub(crate) openness: RecordOpenness,
}

/// Conditions in the record arena. Variables and references restrict the same
/// full types as their counterparts in every other arena.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RecordAtom<V, D> {
    /// Immutable record constructor; field values may contain any value kind.
    Record(Record),
    /// Record portion of an ordinary full-type variable.
    Var(V),
    /// Record portion of a named definition instantiated with full-type arguments.
    Ref(D, Vec<Dnfs>),
}

/// Stores your types and definitions and provides operations for working with them.
///
/// Create a context with [`Self::new`], using a [`TypeConfig`] that selects your
/// language's representations. You can supply your own variable and definition
/// names to [`Self::var`], [`Self::define`], and [`Self::reference`]. The configured
/// [`VarSource`] and [`DefSource`] supply additional names for library operations.
///
/// Every type operand must come from this context. The same applies to types
/// stored in substitutions, generic types, constraints, and solutions. Mixing
/// contexts is unsupported and not checked. Dropping the context drops the
/// storage needed to interpret its [`Dnfs`] handles.
///
/// Constructors and set operations build types without checking their meaning
/// or simplifying them semantically. Call [`Self::is_subtype`],
/// [`Self::is_equivalent`], or [`Self::simplify`] explicitly when needed.
/// Building or rewriting types may allocate storage that remains owned by the
/// context even after individual handles are no longer used.
pub struct TypeContext<T: TypeConfig> {
    /// Independent arenas with kind-local atom order and nonterminal handles.
    /// Full-type operations must route each field to its corresponding arena.
    pub(crate) basics: BddContext<BasicAtom<T::Basic, T::Var, T::DefId>>,
    pub(crate) products: BddContext<ProductAtom<T::Var, T::DefId>>,
    pub(crate) arrows: BddContext<ArrowAtom<T::Var, T::DefId>>,
    pub(crate) records: BddContext<RecordAtom<T::Var, T::DefId>>,
    /// Append-only label identities; the registry does not bound open records.
    labels: Vec<T::Label>,
    /// Consumer source used by instantiation, subtype transformations, and tallying.
    /// There is no context-local variable registry enforcing its freshness.
    pub(crate) vars: T::Vars,
    /// Consumer source called only when generated definition identifiers are needed.
    defs: T::Defs,
    /// Append-only unique IDs issued, registered, or referenced in this context.
    /// Includes reservations and undefined forward references, not just bodies.
    /// Track these before generated IDs can silently capture an existing reference.
    definition_ids: Vec<T::DefId>,
    /// Unique identifier -> (ordered formal variables, full body) entries.
    /// Every body variable must be a formal, including non-free variables and
    /// occurrences in nested components/arguments. Bodies may be replaced, so
    /// semantic memo tables cannot outlive the period with fixed definitions.
    definitions: Vec<(T::DefId, Vec<T::Var>, Dnfs)>,
}

impl<T: TypeConfig> TypeContext<T> {
    /// Creates a context with no registered definitions, taking ownership of
    /// both sources for generated names.
    ///
    /// `vars` supplies additional variables for library operations; `defs`
    /// supplies identifiers for anonymous recursive definitions from tallying.
    /// Neither source is called during construction. You can still construct
    /// your own variables and definition identifiers independently.
    pub fn new(vars: T::Vars, defs: T::Defs) -> Self {
        TypeContext {
            basics: BddContext::new(),
            products: BddContext::new(),
            arrows: BddContext::new(),
            records: BddContext::new(),
            labels: Vec::new(),
            vars,
            defs,
            definition_ids: Vec::new(),
            definitions: Vec::new(),
        }
    }

    /// Generates a variable using the configured [`VarSource`].
    ///
    /// The source is responsible for uniqueness and chooses the variable's
    /// [`TypeVar::is_free`] status. This does not construct a type; pass the
    /// result to [`Self::var`] for that. You can also pass your own variables to
    /// `var` without calling this method.
    pub fn fresh_var(&mut self) -> T::Var {
        self.vars.fresh()
    }

    /// Generates and reserves a definition identifier using [`DefSource`].
    ///
    /// No body is registered until you call [`Self::define`]. For mutually
    /// recursive generated definitions, obtain every identifier before building
    /// their bodies with [`Self::reference`]. This allocates no type storage.
    ///
    /// Tallying uses this method for anonymous recursive types. Your own
    /// definitions can use identifiers you choose without calling it. The source
    /// remains responsible for avoiding names used outside this context.
    ///
    /// # Panics
    ///
    /// Panics if the source returns an identifier already generated, registered,
    /// or referenced here, including forward references. Existing definitions
    /// and reservations stay unchanged on failure, but the source has been called.
    pub fn fresh_def_id(&mut self) -> T::DefId {
        let def = self.defs.fresh();
        assert!(
            !self.definition_ids.contains(&def),
            "definition-ID source returned an identifier already in use: {def}"
        );
        self.definition_ids.push(def.clone());
        def
    }

    /// Adds an identifier to the context's used-name set if absent, without
    /// allocating a body or assuming the name came from DefSource. Equality-only
    /// lookup keeps consumer IDs free of Hash/Ord requirements. Call only after
    /// validation succeeds so a failed definition/reference does not reserve a name.
    fn remember_def_id(&mut self, def: &T::DefId) {
        if !self.definition_ids.contains(def) {
            self.definition_ids.push(def.clone());
        }
    }

    /// Registers a type definition, replacing any definition with the same identifier.
    ///
    /// `params` lists the variables replaced by positional arguments to
    /// [`Self::reference`]; `body` is the type those references expand to.
    /// `body` must belong to this context. You can choose `def` and parameter
    /// variables yourself; neither needs to come from a name source.
    ///
    /// Every variable occurring in the stored body, including inside components
    /// and reference arguments, must appear in `params`, regardless of
    /// [`TypeVar::is_free`]. Unused parameters are allowed. Other definitions'
    /// bodies are not inspected; pass their variable dependencies as arguments.
    ///
    /// For recursion, construct references to `def` before registering the body.
    /// For mutual recursion, construct all bodies using the chosen identifiers,
    /// then register each one. Registration does not validate reference arities,
    /// resolve forward references, or check the recursive-input requirements of
    /// [`Self::is_subtype`]; you must ensure those requirements hold before use.
    ///
    /// Replacing a definition also affects existing references to it, including
    /// ones using generated identifiers. Do not redefine types used by an
    /// active [`Tally`](crate::tally::Tally) while still requesting its results.
    ///
    /// # Panics
    ///
    /// Panics if the body contains a variable absent from `params`. An existing
    /// definition stays unchanged if validation fails.
    pub fn define(&mut self, def: T::DefId, params: Vec<T::Var>, body: Dnfs) {
        // Check closure before remembering the ID or replacing a body. Keeping
        // even non-free and semantically dead dependencies explicit lets later
        // substitution/collection use reference arguments without opening bodies.
        for var in self.all_vars(&body) {
            assert!(
                params.contains(&var),
                "definition {def} captures undeclared type variable {var}"
            );
        }
        self.remember_def_id(&def);
        let existing = self
            .definitions
            .iter()
            .position(|(known, _, _)| known == &def);
        match existing {
            Some(index) => self.definitions[index] = (def, params, body),
            None => self.definitions.push((def, params, body)),
        }
    }

    /// Returns a copy of the registered parameter list and a handle to its body,
    /// or `None` if no body is registered for `def`.
    ///
    /// Reserved identifiers and undefined forward references also return `None`.
    /// This does not substitute arguments or unfold the body.
    pub fn definition(&self, def: &T::DefId) -> Option<(Vec<T::Var>, Dnfs)> {
        self.definitions
            .iter()
            .find(|(known, _, _)| known == def)
            .map(|(_, params, body)| (params.clone(), *body))
    }

    /// Constructs a reference to a type definition with positional type arguments.
    ///
    /// It denotes the registered body with `args[i]` replacing parameter `i`.
    /// All arguments must belong to this context. The body is not unfolded by
    /// this call, and the resulting type may describe any supported kind of value.
    ///
    /// You may reference an identifier before registering its definition, which
    /// allows self-recursion and mutual recursion. It must be defined with the
    /// right number of parameters before a semantic operation reaches it.
    /// Referencing an identifier records it as in use for [`Self::fresh_def_id`]'s
    /// uniqueness checks, even when no body is registered yet.
    ///
    /// # Panics
    ///
    /// Panics if `def` is already defined and `args.len()` differs from its
    /// parameter count. Undefined references are not checked until later use.
    pub fn reference(&mut self, def: T::DefId, args: Vec<Dnfs>) -> Dnfs {
        // A forward reference has no arity yet. Check registered definitions
        // before reserving the ID; unfolding rechecks after later registration
        // or replacement. Building a reference must not unfold recursive bodies.
        if let Some((params, _)) = self.definition(&def) {
            assert_eq!(
                args.len(),
                params.len(),
                "reference argument count differs from the definition's arity"
            );
        }
        self.remember_def_id(&def);
        let basics = self.basics.atom(BasicAtom::Ref(def.clone(), args.clone()));
        let products = self
            .products
            .atom(ProductAtom::Ref(def.clone(), args.clone()));
        let arrows = self.arrows.atom(ArrowAtom::Ref(def.clone(), args.clone()));
        let records = self.records.atom(RecordAtom::Ref(def, args));
        Dnfs {
            basics,
            products,
            arrows,
            records,
        }
    }

    /// Returns the universal type: every basic value, pair, function, and record.
    ///
    /// This is the identity for intersection. It requires no new type storage.
    pub fn top(&self) -> Dnfs {
        Dnfs {
            basics: self.basics.top(),
            products: self.products.top(),
            arrows: self.arrows.top(),
            records: self.records.top(),
        }
    }

    /// Returns the empty type, containing no values of any kind.
    ///
    /// This is the identity for union. It requires no new type storage.
    pub fn bottom(&self) -> Dnfs {
        Dnfs {
            basics: self.basics.bottom(),
            products: self.products.bottom(),
            arrows: self.arrows.bottom(),
            records: self.records.bottom(),
        }
    }

    /// Constructs the type described by `basic`.
    ///
    /// Its meaning and relationships to other basic types come from your
    /// [`TypeBasic`] implementation. It contains no pairs or functions.
    pub fn basic(&mut self, basic: T::Basic) -> Dnfs {
        let bdd = self.basics.atom(BasicAtom::Basic(basic));
        Dnfs {
            basics: bdd,
            products: self.products.bottom(),
            arrows: self.arrows.bottom(),
            records: self.records.bottom(),
        }
    }

    /// Constructs a type described by the supplied variable.
    ///
    /// A variable can stand for any type, including combinations of basic values,
    /// pairs, and functions. Equal variables identify the same unknown type.
    /// You may construct the variable directly; this does not call [`VarSource`].
    pub fn var(&mut self, var: T::Var) -> Dnfs {
        let basics = self.basics.atom(BasicAtom::Var(var.clone()));
        let products = self.products.atom(ProductAtom::Var(var.clone()));
        let arrows = self.arrows.atom(ArrowAtom::Var(var.clone()));
        let records = self.records.atom(RecordAtom::Var(var));
        Dnfs {
            basics,
            products,
            arrows,
            records,
        }
    }

    /// Returns the type containing values that belong to `u`, `v`, or both.
    ///
    /// Both operands must belong to this context. This does not search for
    /// semantic redundancies; use [`Self::simplify`] explicitly if needed.
    pub fn union(&mut self, u: &Dnfs, v: &Dnfs) -> Dnfs {
        let basics = self.basics.union(u.basics, v.basics);
        let products = self.products.union(u.products, v.products);
        let arrows = self.arrows.union(u.arrows, v.arrows);
        let records = self.records.union(u.records, v.records);
        Dnfs {
            basics,
            products,
            arrows,
            records,
        }
    }

    /// Constructs the type of pairs whose components belong to `first` and `second`.
    ///
    /// Both components must belong to this context. The result contains only
    /// pairs. If either component is empty, the pair type is
    /// empty too, though its handle need not equal [`Self::bottom`].
    pub fn product(&mut self, first: &Dnfs, second: &Dnfs) -> Dnfs {
        let bdd = self.products.atom(ProductAtom::Product(*first, *second));
        Dnfs {
            basics: self.basics.bottom(),
            products: bdd,
            arrows: self.arrows.bottom(),
            records: self.records.bottom(),
        }
    }

    /// Constructs a function type with input type `domain` and output type `codomain`.
    ///
    /// Both types must belong to this context. The result contains only functions.
    /// Narrower input requirements and wider allowed outputs give a larger
    /// function type: `A -> B` is a subtype of `(A & C) -> (B | D)`.
    ///
    /// These are not ordinary total-function types: `A -> bottom` can include
    /// functions that never return, and `A -> top` is not generally every function
    /// because it still imposes an input-domain requirement. An empty domain
    /// gives the type of all functions, not the universal type of all values.
    pub fn arrow(&mut self, domain: &Dnfs, codomain: &Dnfs) -> Dnfs {
        let bdd = self.arrows.atom(ArrowAtom::Arrow(*domain, *codomain));
        Dnfs {
            basics: self.basics.bottom(),
            products: self.products.bottom(),
            arrows: bdd,
            records: self.records.bottom(),
        }
    }

    /// Describes a field that must be absent, without introducing a nil value.
    pub fn absent_field(&self) -> FieldType {
        FieldType::optional(self.bottom())
    }

    /// Constructs an immutable structural record type.
    ///
    /// Explicit fields override the open/closed policy for other labels. Open
    /// records permit arbitrary extra fields, including labels not yet used in
    /// this context. Closed records forbid unlisted fields. Field order does
    /// not affect the constructor. All field value types must belong here.
    ///
    /// Construction does not check emptiness or simplify fields: required
    /// bottom makes a record impossible but need not produce the bottom handle.
    ///
    /// # Panics
    ///
    /// Panics on duplicate labels, before interning labels or allocating atoms.
    pub fn record(
        &mut self,
        fields: impl IntoIterator<Item = (T::Label, FieldType)>,
        openness: RecordOpenness,
    ) -> Dnfs {
        let fields: Vec<_> = fields.into_iter().collect();
        for (index, (label, _)) in fields.iter().enumerate() {
            assert!(
                !fields[..index].iter().any(|(known, _)| known == label),
                "duplicate record label: {label}"
            );
        }
        let mut fields: Vec<_> = fields
            .into_iter()
            .map(|(label, field)| (self.intern_label(label), field))
            .collect();
        fields.sort_unstable_by_key(|(label, _)| *label);
        self.intern_record(Record { fields, openness })
    }

    /// Interns a consumer field identity without making the registry a universe
    /// of all labels. Public record construction checks duplicates before calling.
    pub(crate) fn intern_label(&mut self, label: T::Label) -> LabelId {
        match self.labels.iter().position(|known| *known == label) {
            Some(index) => LabelId(index),
            None => {
                let id = LabelId(self.labels.len());
                self.labels.push(label);
                id
            }
        }
    }

    /// Embeds an internally constructed record without resolving consumer labels.
    /// Explicit fields must have unique, strictly increasing context-local IDs.
    pub(crate) fn intern_record(&mut self, record: Record) -> Dnfs {
        debug_assert!(record.fields.windows(2).all(|pair| pair[0].0 < pair[1].0));
        let records = self.records.atom(RecordAtom::Record(record));
        Dnfs {
            records,
            ..self.bottom()
        }
    }

    /// Returns the type containing only values that belong to both `u` and `v`.
    ///
    /// Both operands must belong to this context. Intersecting disjoint types
    /// gives an empty type, but the handle need not equal [`Self::bottom`].
    pub fn intersect(&mut self, u: &Dnfs, v: &Dnfs) -> Dnfs {
        let basics = self.basics.intersect(u.basics, v.basics);
        let products = self.products.intersect(u.products, v.products);
        let arrows = self.arrows.intersect(u.arrows, v.arrows);
        let records = self.records.intersect(u.records, v.records);
        Dnfs {
            basics,
            products,
            arrows,
            records,
        }
    }

    /// Returns the type containing every supported value outside `t`.
    ///
    /// `t` must belong to this context. Complement is relative to [`Self::top`],
    /// not just the kinds present in `t`. For example, the complement of a basic
    /// type includes all pairs and functions as well as the other basic values.
    pub fn not(&mut self, t: &Dnfs) -> Dnfs {
        let basics = self.basics.not(t.basics);
        let products = self.products.not(t.products);
        let arrows = self.arrows.not(t.arrows);
        let records = self.records.not(t.records);
        Dnfs {
            basics,
            products,
            arrows,
            records,
        }
    }

    /// Returns the type containing values in `u` that are not in `v`.
    ///
    /// Both operands must belong to this context. This describes the same values
    /// as intersecting `u` with the complement of `v`; it does not compare the
    /// operands' handle identities.
    pub fn diff(&mut self, u: &Dnfs, v: &Dnfs) -> Dnfs {
        let basics = self.basics.diff(u.basics, v.basics);
        let products = self.products.diff(u.products, v.products);
        let arrows = self.arrows.diff(u.arrows, v.arrows);
        let records = self.records.diff(u.records, v.records);
        Dnfs {
            basics,
            products,
            arrows,
            records,
        }
    }

    /// Returns a formula view of `d` for use with formatting macros or `to_string`.
    ///
    /// Uses `|`, `&`, and `~` for union, intersection, and complement; `x` for
    /// pairs; and `->` for functions. Records use `{ x: T }` for required fields,
    /// `x?: T` for optional fields (including `x?: ⊥` for absence), and `...` for
    /// openness. Field order follows context-local label registration, not the
    /// consumer's lexical order. `⊤` and `⊥` denote the universe of a kind
    /// and the empty type. Identical consecutive kind renderings are collapsed,
    /// so a variable is normally shown once rather than once per kind.
    ///
    /// References show the identifier and arguments, not the definition body.
    /// Nested components and arguments are depth-limited, with deeper structure
    /// shown as `...`. Output reflects the stored expression, not a simplified
    /// or unique spelling of the type. Use [`Self::tree`] to inspect storage.
    /// `d` must belong to this context. Rendering does not allocate type storage.
    pub fn display<'a>(&'a self, d: &'a Dnfs) -> RenderedDnfs<'a, T> {
        RenderedDnfs {
            ctx: self,
            ty: d,
            depth: DISPLAY_DEPTH,
        }
    }

    /// Returns a tree view of `d`'s stored structure for debugging.
    ///
    /// Sections `basics`, `products`, `arrows`, and `records` show the kind fields,
    /// omitting those stored as bottom. Nodes show a type condition and branches:
    /// `1` requires the condition, `0` requires its complement, and `?` adds an
    /// alternative without either requirement. `⊤` ends a branch with no further
    /// requirements; empty branches are omitted. Stored bottom prints `⊥`.
    ///
    /// Labels use the notation and depth limit of [`Self::display`]; references
    /// are not unfolded. Shared structure is printed at each occurrence, so
    /// output can be much larger than storage. This is not a semantic emptiness
    /// check or a simplified type. `d` must belong to this context; rendering
    /// does not allocate type storage.
    pub fn tree<'a>(&'a self, d: &'a Dnfs) -> RenderedDnfTrees<'a, T> {
        RenderedDnfTrees { ctx: self, ty: d }
    }
}

/// Budget for nested constructor/argument labels, shared by formula and tree
/// views. BDD branch traversal does not consume this budget; nested full-type
/// rendering does. Definitions are never unfolded to produce labels.
const DISPLAY_DEPTH: usize = 4;

/// A borrowed formula view of a type, implementing [`fmt::Display`].
///
/// Obtain one with [`TypeContext::display`]. Formatting does not simplify the
/// type or unfold its definitions. The view borrows both the type and its context.
pub struct RenderedDnfs<'a, T: TypeConfig> {
    /// Resolves handles and consumer labels for the borrowed type's own context.
    ctx: &'a TypeContext<T>,
    /// Original expression, not a simplified or unfolded snapshot.
    ty: &'a Dnfs,
    /// Positive initial label budget; render_dnfs handles the zero-depth cutoff.
    depth: usize,
}

impl<T: TypeConfig> fmt::Display for RenderedDnfs<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&render_dnfs(self.ctx, self.ty, self.depth))
    }
}

/// A borrowed debugging view of a type's stored structure, implementing [`fmt::Display`].
///
/// Obtain one with [`TypeContext::tree`]. Formatting does not simplify the type
/// or unfold its definitions. Shared structure can appear repeatedly in the
/// output. The view borrows both the type and its context.
pub struct RenderedDnfTrees<'a, T: TypeConfig> {
    /// Must own every kind-local handle in ty and its nested atoms.
    ctx: &'a TypeContext<T>,
    /// Root whose non-bottom stored fields become output sections.
    ty: &'a Dnfs,
}

impl<T: TypeConfig> fmt::Display for RenderedDnfTrees<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ctx = self.ctx;
        let ty = self.ty;
        let mut sections: Vec<String> = Vec::new();
        if ty.basics != ctx.basics.bottom() {
            let tree = ctx
                .basics
                .format_tree_with(ty.basics, |atom| basic_atom_label(ctx, atom, DISPLAY_DEPTH));
            sections.push(format!("basics\n{}", indent_lines(&tree, 1)));
        }
        if ty.products != ctx.products.bottom() {
            let tree = ctx.products.format_tree_with(ty.products, |atom| {
                product_atom_label(ctx, atom, DISPLAY_DEPTH)
            });
            sections.push(format!("products\n{}", indent_lines(&tree, 1)));
        }
        if ty.arrows != ctx.arrows.bottom() {
            let tree = ctx
                .arrows
                .format_tree_with(ty.arrows, |atom| arrow_atom_label(ctx, atom, DISPLAY_DEPTH));
            sections.push(format!("arrows\n{}", indent_lines(&tree, 1)));
        }
        if ty.records != ctx.records.bottom() {
            let tree = ctx.records.format_tree_with(ty.records, |atom| {
                record_atom_label(ctx, atom, DISPLAY_DEPTH)
            });
            sections.push(format!("records\n{}", indent_lines(&tree, 1)));
        }
        if sections.is_empty() {
            f.write_str("⊥")
        } else {
            f.write_str(&sections.join("\n"))
        }
    }
}

/// Indents a complete kind-local tree beneath its section header. Keep every
/// branch line aligned relative to the original BDD tree, including shared uses.
fn indent_lines(text: &str, levels: usize) -> String {
    let pad = "  ".repeat(levels);
    text.lines()
        .map(|line| format!("{pad}{line}"))
        .collect::<Vec<_>>()
        .join("\n")
}

/// Renders a stored full type with a nesting budget, not a semantic canonical form.
/// Stop at zero before visiting atoms. Omit bottom fields and combine remaining
/// formulas in basic/product/arrow/record order. No definitions or sources are
/// consulted.
/// All nonterminal handles in d and nested components must belong to ctx.
fn render_dnfs<T: TypeConfig>(ctx: &TypeContext<T>, d: &Dnfs, depth: usize) -> String {
    if depth == 0 {
        return "...".to_string();
    }
    let mut parts = Vec::new();
    if d.basics != ctx.basics.bottom() {
        parts.push(render_basics(ctx, d.basics, depth));
    }
    if d.products != ctx.products.bottom() {
        parts.push(render_products(ctx, d.products, depth));
    }
    if d.arrows != ctx.arrows.bottom() {
        parts.push(render_arrows(ctx, d.arrows, depth));
    }
    if d.records != ctx.records.bottom() {
        parts.push(
            ctx.records
                .format_with(d.records, |atom| record_atom_label(ctx, atom, depth)),
        );
    }
    // Variables and references appear in every kind arena with identical labels.
    // Deduplicate consecutive strings for readability, not semantic equivalence:
    // labels need not uniquely identify atoms or kind-restricted universes.
    parts.dedup();
    match parts.len() {
        0 => "⊥".to_string(),
        1 => parts.remove(0),
        _ => format!("({})", parts.join(" | ")),
    }
}

/// Formats a basic field's Boolean structure, delegating only atom labels to
/// the type renderer. depth limits nested arguments, not Boolean branches.
fn render_basics<T: TypeConfig>(ctx: &TypeContext<T>, root: Bdd, depth: usize) -> String {
    ctx.basics
        .format_with(root, |atom| basic_atom_label(ctx, atom, depth))
}

/// Labels a basic atom using consumer Display or an unexpanded named reference.
/// depth must be positive when a label can descend into reference arguments.
fn basic_atom_label<T: TypeConfig>(
    ctx: &TypeContext<T>,
    atom: &BasicAtom<T::Basic, T::Var, T::DefId>,
    depth: usize,
) -> String {
    match atom {
        BasicAtom::Basic(basic) => basic.to_string(),
        BasicAtom::Var(var) => var.to_string(),
        BasicAtom::Ref(def, args) => render_reference(ctx, def, args, depth),
    }
}

/// Formats a product field with depth-limited full-type labels, without changing
/// the Boolean structure or interpreting constructor emptiness.
fn render_products<T: TypeConfig>(ctx: &TypeContext<T>, root: Bdd, depth: usize) -> String {
    ctx.products
        .format_with(root, |atom| product_atom_label(ctx, atom, depth))
}

/// Labels a pair's full components or a named reference, consuming one nesting
/// level before descending. depth must be positive; callers handle the cutoff.
fn product_atom_label<T: TypeConfig>(
    ctx: &TypeContext<T>,
    atom: &ProductAtom<T::Var, T::DefId>,
    depth: usize,
) -> String {
    match atom {
        ProductAtom::Var(var) => var.to_string(),
        ProductAtom::Ref(def, args) => render_reference(ctx, def, args, depth),
        ProductAtom::Product(first, second) => format!(
            "({} x {})",
            render_dnfs(ctx, first, depth - 1),
            render_dnfs(ctx, second, depth - 1)
        ),
    }
}

/// Formats an arrow field with depth-limited full-type labels. This view does
/// not apply function-subtyping reductions or expand recursive definitions.
fn render_arrows<T: TypeConfig>(ctx: &TypeContext<T>, root: Bdd, depth: usize) -> String {
    ctx.arrows
        .format_with(root, |atom| arrow_atom_label(ctx, atom, depth))
}

/// Labels a function's domain/codomain or a named reference. Consume one
/// nesting level for components; depth must be positive to avoid subtraction
/// underflow before render_dnfs can apply its zero-depth cutoff.
fn arrow_atom_label<T: TypeConfig>(
    ctx: &TypeContext<T>,
    atom: &ArrowAtom<T::Var, T::DefId>,
    depth: usize,
) -> String {
    match atom {
        ArrowAtom::Var(var) => var.to_string(),
        ArrowAtom::Ref(def, args) => render_reference(ctx, def, args, depth),
        ArrowAtom::Arrow(domain, codomain) => format!(
            "({} -> {})",
            render_dnfs(ctx, domain, depth - 1),
            render_dnfs(ctx, codomain, depth - 1)
        ),
    }
}

/// Labels record fields without unfolding references or inspecting their meaning.
/// Optional bottom is shown explicitly, not detected through semantic checking.
fn record_atom_label<T: TypeConfig>(
    ctx: &TypeContext<T>,
    atom: &RecordAtom<T::Var, T::DefId>,
    depth: usize,
) -> String {
    match atom {
        RecordAtom::Var(var) => var.to_string(),
        RecordAtom::Ref(def, args) => render_reference(ctx, def, args, depth),
        RecordAtom::Record(record) => {
            let mut fields: Vec<_> = record
                .fields
                .iter()
                .map(|(label, field)| {
                    format!(
                        "{}{}: {}",
                        ctx.labels[label.0],
                        if field.allows_absence { "?" } else { "" },
                        render_dnfs(ctx, &field.value_type, depth - 1)
                    )
                })
                .collect();
            if record.openness == RecordOpenness::Open {
                fields.push("...".to_owned());
            }
            if fields.is_empty() {
                "{}".to_owned()
            } else {
                format!("{{ {} }}", fields.join(", "))
            }
        }
    }
}

/// Renders only an identifier and positional arguments, never a registered body.
/// Nonempty arguments consume one label level; depth must be positive then.
/// Parameterless references render even if undefined, so formatting does not
/// validate resolution, arity, regularity, or contractivity.
fn render_reference<T: TypeConfig>(
    ctx: &TypeContext<T>,
    def: &T::DefId,
    args: &[Dnfs],
    depth: usize,
) -> String {
    if args.is_empty() {
        return def.to_string();
    }
    let args: Vec<String> = args
        .iter()
        .map(|arg| render_dnfs(ctx, arg, depth - 1))
        .collect();
    format!("{def}({})", args.join(", "))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::{Basic, Ctx, Name, TestVars, Var, arb_expr, assert_structurally_equal};
    use proptest::prelude::*;

    struct ScriptedDefs(std::vec::IntoIter<Name>);

    impl DefSource for ScriptedDefs {
        type DefId = Name;

        fn fresh(&mut self) -> Name {
            self.0.next().expect("unexpected definition-ID request")
        }
    }

    struct ScriptedCfg;

    // Deliberately no Hash or Ord; display text need not identify a field.
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct Label(u8);

    impl fmt::Display for Label {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("field")
        }
    }

    impl TypeConfig for ScriptedCfg {
        type Label = Label;
        type Var = Var;
        type Basic = Basic;
        type DefId = Name;
        type Vars = TestVars;
        type Defs = ScriptedDefs;
    }

    fn scripted_context(ids: &[u32]) -> TypeContext<ScriptedCfg> {
        let ids: Vec<_> = ids.iter().copied().map(Name).collect();
        TypeContext::new(TestVars, ScriptedDefs(ids.into_iter()))
    }

    fn assert_fresh_def_id_rejected(ctx: &mut TypeContext<ScriptedCfg>) {
        let ids = ctx.definition_ids.clone();
        let definitions = ctx.definitions.clone();
        let before = (
            ctx.basics.node_count(),
            ctx.products.node_count(),
            ctx.arrows.node_count(),
            ctx.records.node_count(),
        );
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            ctx.fresh_def_id();
        }));
        let panic = result.expect_err("definition source must not reuse an identifier");
        assert!(
            panic
                .downcast_ref::<String>()
                .unwrap()
                .contains("identifier already in use")
        );
        assert_eq!(ctx.definition_ids, ids);
        assert_eq!(ctx.definitions, definitions);
        assert_eq!(
            before,
            (
                ctx.basics.node_count(),
                ctx.products.node_count(),
                ctx.arrows.node_count(),
                ctx.records.node_count()
            )
        );
    }

    #[test]
    fn fresh_definition_ids_reserve_without_bodies_or_bdd_allocation() {
        let mut ctx = scripted_context(&[7, 9, 11]);
        assert_eq!(ctx.defs.0.len(), 3, "construction must not call the source");
        let before = (
            ctx.basics.node_count(),
            ctx.products.node_count(),
            ctx.arrows.node_count(),
            ctx.records.node_count(),
        );
        for expected in [Name(7), Name(9), Name(11)] {
            let def = ctx.fresh_def_id();
            assert_eq!(def, expected);
            assert!(ctx.definition(&def).is_none());
        }
        assert_eq!(ctx.definition_ids, vec![Name(7), Name(9), Name(11)]);
        assert_eq!(
            before,
            (
                ctx.basics.node_count(),
                ctx.products.node_count(),
                ctx.arrows.node_count(),
                ctx.records.node_count()
            )
        );
    }

    #[test]
    fn fresh_definition_ids_reject_duplicate_reservations() {
        let mut ctx = scripted_context(&[7, 7, 9]);
        assert_eq!(ctx.fresh_def_id(), Name(7));
        assert_fresh_def_id_rejected(&mut ctx);
        assert_eq!(ctx.fresh_def_id(), Name(9));
    }

    #[test]
    fn fresh_definition_ids_cannot_overwrite_consumer_definitions() {
        let mut ctx = scripted_context(&[7, 9]);
        let int = ctx.basic(Basic::Int);
        ctx.define(Name(7), vec![], int);
        assert_fresh_def_id_rejected(&mut ctx);
        assert_eq!(ctx.definition(&Name(7)), Some((vec![], int)));
        let fresh = ctx.fresh_def_id();
        let bool_ = ctx.basic(Basic::Bool);
        ctx.define(fresh, vec![], bool_);
        assert_eq!(ctx.definition(&Name(7)), Some((vec![], int)));
    }

    #[test]
    fn fresh_definition_ids_reject_consumer_forward_references() {
        let mut ctx = scripted_context(&[7, 9]);
        let forward = ctx.reference(Name(7), vec![]);
        assert_fresh_def_id_rejected(&mut ctx);
        assert!(ctx.definition(&Name(7)).is_none());
        let int = ctx.basic(Basic::Int);
        ctx.define(Name(7), vec![], int);
        assert_eq!(ctx.unfold_references(&forward), int);
        assert_eq!(ctx.fresh_def_id(), Name(9));
    }

    #[test]
    fn rejected_consumer_definitions_do_not_reserve_unused_identifiers() {
        let mut ctx = scripted_context(&[7]);
        let alpha = ctx.var(Var::Free(0));
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            ctx.define(Name(7), vec![], alpha);
        }));
        assert!(result.is_err());
        assert!(ctx.definition_ids.is_empty());
        assert_eq!(ctx.fresh_def_id(), Name(7));
    }

    #[test]
    fn generated_definition_ids_support_self_recursion_before_registration() {
        let mut ctx = scripted_context(&[7]);
        let def = ctx.fresh_def_id();
        let recursive = ctx.reference(def.clone(), vec![]);
        assert!(ctx.definition(&def).is_none());
        let int = ctx.basic(Basic::Int);
        let nil = ctx.basic(Basic::Bool);
        let pair = ctx.product(&int, &recursive);
        let body = ctx.union(&nil, &pair);
        ctx.define(def.clone(), vec![], body);
        assert_eq!(ctx.unfold_references(&recursive), body);
        assert!(ctx.is_subtype(&nil, &recursive));
        assert!(ctx.is_subtype(&pair, &recursive));
        let str_ = ctx.basic(Basic::Str);
        assert!(!ctx.is_subtype(&str_, &recursive));
        assert_eq!(ctx.definition_ids, vec![def]);
    }

    #[test]
    fn generated_definition_ids_support_parameterized_mutual_recursion() {
        let mut ctx = scripted_context(&[7, 9]);
        let f = ctx.fresh_def_id();
        let g = ctx.fresh_def_id();
        let alpha = ctx.var(Var::Free(0));
        let beta = ctx.var(Var::Bound(0));
        let g_alpha = ctx.reference(g.clone(), vec![alpha]);
        let f_beta = ctx.reference(f.clone(), vec![beta]);
        let f_body = ctx.product(&alpha, &g_alpha);
        let nil = ctx.basic(Basic::Bool);
        let g_pair = ctx.product(&beta, &f_beta);
        let g_body = ctx.union(&nil, &g_pair);
        assert!(ctx.definition(&f).is_none());
        assert!(ctx.definition(&g).is_none());
        ctx.define(f.clone(), vec![Var::Free(0)], f_body);
        ctx.define(g.clone(), vec![Var::Bound(0)], g_body);

        let int = ctx.basic(Basic::Int);
        let f_int = ctx.reference(f.clone(), vec![int]);
        let g_int = ctx.reference(g.clone(), vec![int]);
        let expected_f = ctx.product(&int, &g_int);
        let expected_g_pair = ctx.product(&int, &f_int);
        let expected_g = ctx.union(&nil, &expected_g_pair);
        assert_eq!(ctx.unfold_references(&f_int), expected_f);
        assert_eq!(ctx.unfold_references(&g_int), expected_g);
        assert_eq!(ctx.definition_ids, vec![f, g]);
    }

    #[test]
    fn generated_definition_ids_still_allow_explicit_definition_replacement() {
        let mut ctx = scripted_context(&[7, 7]);
        let def = ctx.fresh_def_id();
        let reference = ctx.reference(def.clone(), vec![]);
        let int = ctx.basic(Basic::Int);
        ctx.define(def.clone(), vec![], int);
        let bool_ = ctx.basic(Basic::Bool);
        ctx.define(def.clone(), vec![], bool_);
        assert_eq!(ctx.definition(&def), Some((vec![], bool_)));
        assert_eq!(ctx.unfold_references(&reference), bool_);
        assert_fresh_def_id_rejected(&mut ctx);
    }

    fn assert_definition_rejected(ctx: &mut Ctx, params: Vec<Var>, body: Dnfs) {
        let def = ctx.new_def_id();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            ctx.define(def.clone(), params, body);
        }));
        let panic = result.expect_err("definition must reject an undeclared variable");
        let message = panic.downcast_ref::<String>().unwrap();
        assert!(message.contains("captures undeclared type variable"));
        assert!(ctx.definition(&def).is_none());
    }

    #[test]
    fn define_accepts_parameterless_closed_bodies() {
        let mut ctx = Ctx::new_test();
        let def = ctx.new_def_id();
        let int = ctx.basic(Basic::Int);
        ctx.define(def.clone(), vec![], int);
        assert_eq!(ctx.definition(&def), Some((vec![], int)));
    }

    #[test]
    fn define_accepts_declared_variables_unused_parameters_and_open_arguments() {
        let mut ctx = Ctx::new_test();
        let def = ctx.new_def_id();
        let alpha = ctx.var(Var::Free(0));
        let beta = ctx.var(Var::Bound(0));
        let body = ctx.product(&alpha, &beta);
        ctx.define(
            def.clone(),
            vec![Var::Free(0), Var::Bound(0), Var::Bound(1)],
            body,
        );

        let int = ctx.basic(Basic::Int);
        let open = ctx.var(Var::Bound(2));
        let unused_arg = ctx.basic(Basic::Bool);
        let reference = ctx.reference(def, vec![int, open, unused_arg]);
        let expected = ctx.product(&int, &open);
        assert_eq!(ctx.unfold_references(&reference), expected);
    }

    #[test]
    fn define_rejects_undeclared_variables_in_each_field() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        for body in [
            Dnfs {
                basics: alpha.basics,
                ..ctx.bottom()
            },
            Dnfs {
                products: alpha.products,
                ..ctx.bottom()
            },
            Dnfs {
                arrows: alpha.arrows,
                ..ctx.bottom()
            },
            Dnfs {
                records: alpha.records,
                ..ctx.bottom()
            },
        ] {
            assert_definition_rejected(&mut ctx, vec![], body);
        }
    }

    #[test]
    fn define_rejects_undeclared_bound_variables() {
        let mut ctx = Ctx::new_test();
        let beta = ctx.var(Var::Bound(0));
        assert!(ctx.free_vars(&beta).is_empty());
        assert_definition_rejected(&mut ctx, vec![], beta);
    }

    #[test]
    fn define_rejects_undeclared_constructor_component_variables() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);
        for body in [
            ctx.product(&alpha, &int),
            ctx.product(&int, &alpha),
            ctx.arrow(&alpha, &int),
            ctx.arrow(&int, &alpha),
        ] {
            assert_definition_rejected(&mut ctx, vec![], body);
        }
    }

    #[test]
    fn define_rejects_undeclared_reference_argument_variables() {
        let mut ctx = Ctx::new_test();
        let other = ctx.new_def_id();
        let alpha = ctx.var(Var::Bound(0));
        let int = ctx.basic(Basic::Int);
        let argument = ctx.product(&int, &alpha);
        let body = ctx.reference(other, vec![argument]);
        assert_definition_rejected(&mut ctx, vec![], body);
    }

    #[test]
    fn define_checks_lazy_branches_without_allocating_bdd_nodes() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let alpha = ctx.var(Var::Free(0));
        let either = ctx.union(&int, &alpha);
        let body = Dnfs {
            basics: either.basics,
            ..ctx.bottom()
        };
        assert_eq!(ctx.basics.lazy(body.basics), alpha.basics);
        let before = (
            ctx.basics.node_count(),
            ctx.products.node_count(),
            ctx.arrows.node_count(),
            ctx.records.node_count(),
        );
        assert_definition_rejected(&mut ctx, vec![], body);
        assert_eq!(
            before,
            (
                ctx.basics.node_count(),
                ctx.products.node_count(),
                ctx.arrows.node_count(),
                ctx.records.node_count(),
            )
        );
    }

    #[test]
    fn define_checks_low_branches() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let beta = ctx.var(Var::Bound(0));
        let body = ctx.diff(&beta, &alpha);
        assert_eq!(ctx.basics.low(body.basics), beta.basics);
        assert_definition_rejected(&mut ctx, vec![Var::Free(0)], body);
    }

    #[test]
    fn define_rejects_semantically_irrelevant_undeclared_variables() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);
        let either = ctx.union(&alpha, &int);
        let body = ctx.intersect(&either, &int);
        assert_eq!(ctx.free_vars(&body), vec![Var::Free(0)]);
        assert_definition_rejected(&mut ctx, vec![], body);
    }

    #[test]
    fn define_accepts_explicit_parameters_in_mutually_recursive_definitions() {
        let mut ctx = Ctx::new_test();
        let f = ctx.new_def_id();
        let g = ctx.new_def_id();
        let alpha = ctx.var(Var::Free(0));
        let beta = ctx.var(Var::Bound(0));
        let f_body = ctx.reference(g.clone(), vec![alpha]);
        ctx.define(f.clone(), vec![Var::Free(0)], f_body);
        let f_beta = ctx.reference(f.clone(), vec![beta]);
        let g_body = ctx.product(&beta, &f_beta);
        ctx.define(g.clone(), vec![Var::Bound(0)], g_body);
        assert_eq!(ctx.definition(&f), Some((vec![Var::Free(0)], f_body)));
        assert_eq!(ctx.definition(&g), Some((vec![Var::Bound(0)], g_body)));
    }

    #[test]
    fn rejected_definition_replacement_leaves_previous_definition_unchanged() {
        let mut ctx = Ctx::new_test();
        let def = ctx.new_def_id();
        let int = ctx.basic(Basic::Int);
        ctx.define(def.clone(), vec![], int);
        let alpha = ctx.var(Var::Free(0));
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            ctx.define(def.clone(), vec![], alpha);
        }));
        assert!(result.is_err());
        assert_eq!(ctx.definition(&def), Some((vec![], int)));
    }

    #[test]
    fn basic_lands_in_one_field() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        assert_ne!(int.basics, ctx.basics.bottom());
        assert_eq!(int.products, ctx.products.bottom());
        assert_eq!(int.arrows, ctx.arrows.bottom());
        assert_eq!(int.records, ctx.records.bottom());
    }

    #[test]
    fn var_lands_in_all_fields() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        assert_ne!(alpha.basics, ctx.basics.bottom());
        assert_ne!(alpha.products, ctx.products.bottom());
        assert_ne!(alpha.arrows, ctx.arrows.bottom());
        assert_ne!(alpha.records, ctx.records.bottom());
    }

    #[test]
    fn cross_kind_intersection_is_empty() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let domain = ctx.basic(Basic::Bool);
        let codomain = ctx.basic(Basic::Str);
        let function = ctx.arrow(&domain, &codomain);
        let both = ctx.intersect(&int, &function);
        assert_eq!(both.basics, ctx.basics.bottom());
        assert_eq!(both.products, ctx.products.bottom());
        assert_eq!(both.arrows, ctx.arrows.bottom());
        assert_eq!(both.records, ctx.records.bottom());
    }

    #[test]
    fn var_and_basic_field_shapes() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let int = ctx.basic(Basic::Int);

        let either = ctx.union(&alpha, &int);
        assert_ne!(either.basics, ctx.basics.bottom());
        assert_eq!(either.products, alpha.products);
        assert_eq!(either.arrows, alpha.arrows);
        assert_eq!(either.records, alpha.records);

        let both = ctx.intersect(&alpha, &int);
        assert_ne!(both.basics, ctx.basics.bottom());
        assert_eq!(both.products, ctx.products.bottom());
        assert_eq!(both.arrows, ctx.arrows.bottom());
        assert_eq!(both.records, ctx.records.bottom());
    }

    #[test]
    fn union_of_basics_costs_one_node() {
        // Only the basic-field operation creates a node.
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let string = ctx.basic(Basic::Str);
        let before = ctx.basics.node_count();
        let either = ctx.union(&int, &string);
        assert_eq!(ctx.basics.node_count(), before + 1);
        assert_eq!(
            ctx.basics.node_atom(either.basics),
            &BasicAtom::Basic(Basic::Int)
        );
        assert_eq!(ctx.basics.high(either.basics), ctx.basics.top());
        assert_eq!(ctx.basics.lazy(either.basics), string.basics);
        assert_eq!(ctx.basics.low(either.basics), ctx.basics.bottom());
        assert_eq!(either.products, ctx.products.bottom());
        assert_eq!(either.arrows, ctx.arrows.bottom());
        assert_eq!(either.records, ctx.records.bottom());
    }

    #[test]
    fn product_atoms_are_shared() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let string = ctx.basic(Basic::Str);
        let first = ctx.product(&int, &string);
        let second = ctx.product(&int, &string);
        assert_eq!(first, second);
        assert_eq!(ctx.products.node_count(), 1);
    }

    #[test]
    fn record_labels_use_equality_and_canonical_internal_order() {
        let mut ctx = scripted_context(&[]);
        let field = FieldType::required(ctx.top());
        let first = ctx.record(
            [(Label(2), field), (Label(1), field)],
            RecordOpenness::Closed,
        );
        let before = ctx.records.node_count();
        let second = ctx.record(
            [(Label(1), field), (Label(2), field)],
            RecordOpenness::Closed,
        );
        assert_eq!(first, second);
        assert_eq!(ctx.records.node_count(), before);
        assert_eq!(ctx.labels, vec![Label(2), Label(1)]);
        let RecordAtom::Record(record) = ctx.records.node_atom(first.records) else {
            panic!("expected record")
        };
        assert_eq!(
            record.fields.iter().map(|(id, _)| id.0).collect::<Vec<_>>(),
            vec![0, 1]
        );
        assert_eq!(record.fields.len(), 2); // Equal display names are distinct labels.
    }

    #[test]
    fn duplicate_record_labels_are_rejected_without_context_changes() {
        let mut ctx = Ctx::new_test();
        let field = FieldType::optional(ctx.top());
        ctx.record([("existing", field)], RecordOpenness::Open);
        let before = crate::testing::type_node_count(&ctx);
        let labels = ctx.labels.clone();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            ctx.record(
                [("new", field), ("existing", field), ("new", field)],
                RecordOpenness::Closed,
            );
        }));
        assert!(result.is_err());
        assert_eq!(ctx.labels, labels);
        assert_eq!(crate::testing::type_node_count(&ctx), before);
    }

    #[test]
    fn record_storage_keeps_presence_openness_and_full_value_types() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let function = ctx.arrow(&int, &ctx.top());
        let pair = ctx.product(&int, &function);
        let value = ctx.union(&pair, &int);
        let fields = [
            ("required", FieldType::required(value)),
            ("optional", FieldType::optional(value)),
            ("absent", ctx.absent_field()),
        ];
        let closed = ctx.record(fields, RecordOpenness::Closed);
        let open = ctx.record(fields, RecordOpenness::Open);
        assert_ne!(closed, open);
        assert_eq!(closed.basics, ctx.basics.bottom());
        assert_eq!(closed.products, ctx.products.bottom());
        assert_eq!(closed.arrows, ctx.arrows.bottom());
        let RecordAtom::Record(record) = ctx.records.node_atom(closed.records) else {
            panic!("expected record")
        };
        assert_eq!(
            record
                .fields
                .iter()
                .map(|(_, field)| *field)
                .collect::<Vec<_>>(),
            fields.map(|(_, field)| field)
        );
        assert_eq!(ctx.absent_field(), FieldType::optional(ctx.bottom()));
        let impossible = ctx.record(
            [("x", FieldType::required(ctx.bottom()))],
            RecordOpenness::Closed,
        );
        assert_ne!(impossible, ctx.bottom()); // Construction does no semantic checking.
    }

    #[test]
    fn record_boolean_operations_keep_the_fourth_kind() {
        let mut ctx = Ctx::new_test();
        let r = ctx.record([], RecordOpenness::Closed);
        let s = ctx.record([], RecordOpenness::Open);
        let int = ctx.basic(Basic::Int);
        let pair = ctx.product(&int, &int);
        let arrow = ctx.arrow(&int, &int);
        for other in [int, pair, arrow] {
            assert_eq!(ctx.intersect(&r, &other), ctx.bottom());
            let union = ctx.union(&r, &other);
            assert_eq!(union.records, r.records);
        }
        let not_r = ctx.not(&r);
        assert_eq!(not_r.basics, ctx.basics.top());
        assert_eq!(not_r.products, ctx.products.top());
        assert_eq!(not_r.arrows, ctx.arrows.top());
        assert_eq!(ctx.union(&r, &not_r), ctx.top());
        assert_eq!(ctx.intersect(&r, &not_r), ctx.bottom());
        assert_eq!(ctx.diff(&r, &r), ctx.bottom());
        assert_eq!(ctx.not(&not_r), r);
        let union = ctx.union(&r, &s);
        assert_eq!(ctx.records.lazy(union.records), s.records);
        assert_eq!(ctx.records.high(union.records), ctx.records.top());
        let both = ctx.intersect(&r, &s);
        assert_ne!(both.records, ctx.records.bottom());
        assert_eq!(both.basics, ctx.basics.bottom());
    }

    #[test]
    fn record_rendering_shows_presence_openness_and_nested_values() {
        let mut ctx = Ctx::new_test();
        let empty = ctx.record([], RecordOpenness::Closed);
        let any = ctx.record([], RecordOpenness::Open);
        assert_eq!(ctx.display(&empty).to_string(), "{}");
        assert_eq!(ctx.display(&any).to_string(), "{ ... }");
        let int = ctx.basic(Basic::Int);
        let record = ctx.record(
            [
                ("x", FieldType::required(int)),
                ("y", FieldType::optional(empty)),
                ("z", ctx.absent_field()),
            ],
            RecordOpenness::Open,
        );
        let label = "{ x: Int, y?: {}, z?: ⊥, ... }";
        let before = crate::testing::type_node_count(&ctx);
        assert_eq!(ctx.display(&record).to_string(), label);
        assert_eq!(
            ctx.tree(&record).to_string(),
            format!("records\n  {label}\n    1 ⊤")
        );
        assert_eq!(crate::testing::type_node_count(&ctx), before);
        let mut nested = empty;
        for _ in 0..8 {
            nested = ctx.record([("x", FieldType::required(nested))], RecordOpenness::Closed);
        }
        assert!(ctx.display(&nested).to_string().contains("..."));
    }

    #[test]
    fn record_definitions_reject_hidden_undeclared_variables() {
        let mut ctx = Ctx::new_test();
        let free = ctx.var(Var::Free(0));
        let bound = ctx.var(Var::Bound(0));
        let undefined = ctx.new_def_id();
        let reference = ctx.reference(undefined, vec![bound]);
        for value in [free, bound, reference] {
            let body = ctx.record([("x", FieldType::optional(value))], RecordOpenness::Open);
            assert_definition_rejected(&mut ctx, vec![], body);
            let complement = ctx.not(&body);
            assert_definition_rejected(&mut ctx, vec![], complement);
        }
    }

    #[test]
    fn display_renders_each_kind() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let string = ctx.basic(Basic::Str);
        let pair = ctx.product(&int, &string);
        let arrow = ctx.arrow(&int, &string);
        let either = ctx.union(&pair, &arrow);
        assert_eq!(
            ctx.display(&either).to_string(),
            "((Int x Str) | (Int -> Str))"
        );
    }

    #[test]
    fn display_caps_recursive_expansion() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let mut nested = int;
        for _ in 0..6 {
            nested = ctx.product(&nested, &int);
        }
        assert!(ctx.display(&nested).to_string().contains("..."));
    }

    #[test]
    fn display_terminals_use_symbols() {
        let ctx = Ctx::new_test();
        assert_eq!(ctx.display(&ctx.top()).to_string(), "⊤");
        assert_eq!(ctx.display(&ctx.bottom()).to_string(), "⊥");
    }

    #[test]
    fn display_collapses_identical_kind_fields() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        assert_eq!(ctx.display(&alpha).to_string(), "α0");
    }

    #[test]
    fn display_renders_reference_arguments_compactly() {
        let mut ctx = Ctx::new_test();
        let alpha = ctx.var(Var::Free(0));
        let def = ctx.new_def_id();
        let reference = ctx.reference(def.clone(), vec![alpha]);
        assert_eq!(ctx.display(&reference).to_string(), format!("{def}(α0)"));
    }

    #[test]
    fn tree_renders_bottom_without_a_field_header() {
        let ctx = Ctx::new_test();
        assert_eq!(ctx.tree(&ctx.bottom()).to_string(), "⊥");
    }

    #[test]
    fn tree_omits_bottom_fields() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        assert_eq!(ctx.tree(&int).to_string(), "basics\n  Int\n    1 ⊤");
    }

    #[test]
    fn tree_renders_each_kind_under_its_header() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let string = ctx.basic(Basic::Str);
        let pair = ctx.product(&int, &string);
        let arrow = ctx.arrow(&int, &string);
        let either = ctx.union(&pair, &arrow);
        assert_eq!(
            ctx.tree(&either).to_string(),
            "products\n  (Int x Str)\n    1 ⊤\narrows\n  (Int -> Str)\n    1 ⊤"
        );
    }

    #[test]
    fn complement_laws_hold_per_field() {
        let mut ctx = Ctx::new_test();
        let t = ctx.var(Var::Free(0));
        let not_t = ctx.not(&t);

        let either = ctx.union(&t, &not_t);
        assert_eq!(either.basics, ctx.basics.top());
        assert_eq!(either.products, ctx.products.top());
        assert_eq!(either.arrows, ctx.arrows.top());
        assert_eq!(either.records, ctx.records.top());

        let both = ctx.intersect(&t, &not_t);
        assert_eq!(both.basics, ctx.basics.bottom());
        assert_eq!(both.products, ctx.products.bottom());
        assert_eq!(both.arrows, ctx.arrows.bottom());
        assert_eq!(both.records, ctx.records.bottom());
    }

    #[test]
    fn top_and_bottom_laws() {
        let mut ctx = Ctx::new_test();
        let int = ctx.basic(Basic::Int);
        let top = ctx.top();
        let bottom = ctx.bottom();

        let all = ctx.union(&int, &top);
        assert_eq!(all.basics, ctx.basics.top());
        assert_eq!(all.products, ctx.products.top());
        assert_eq!(all.arrows, ctx.arrows.top());
        assert_eq!(all.records, ctx.records.top());

        let same = ctx.intersect(&int, &top);
        assert_eq!(same, int);

        let nothing = ctx.intersect(&int, &bottom);
        assert_eq!(nothing.basics, ctx.basics.bottom());
        assert_eq!(nothing.products, ctx.products.bottom());
        assert_eq!(nothing.arrows, ctx.arrows.bottom());
        assert_eq!(nothing.records, ctx.records.bottom());
    }

    #[test]
    fn derived_pairwise_queries_follow_conjunctions() {
        let int = &Basic::Int;
        let string = &Basic::Str;
        assert!(int.is_subtype_of(int));
        assert!(!int.is_subtype_of(string));
        assert!(int.overlaps(int));
        assert!(!int.overlaps(string));
    }

    #[test]
    fn conjunctions_of_unrelated_basics() {
        let int = &Basic::Int;
        let string = &Basic::Str;
        let boolean = &Basic::Bool;
        assert!(Basic::conjunction_is_empty(&[int, string], &[]));
        assert!(Basic::conjunction_is_empty(&[int], &[int]));
        assert!(!Basic::conjunction_is_empty(&[int], &[string]));
        assert!(!Basic::conjunction_is_empty(&[], &[int, string]));
        assert!(Basic::conjunction_is_empty(&[], &[int, string, boolean]));
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(1024))]

        #[test]
        fn regrouped_unions_agree(
            a in arb_expr(3),
            b in arb_expr(3),
            c in arb_expr(3),
        ) {
            let mut ctx = Ctx::new_test();
            let ea = a.eval(&mut ctx);
            let eb = b.eval(&mut ctx);
            let ec = c.eval(&mut ctx);
            let ab = ctx.union(&ea, &eb);
            let left = ctx.union(&ab, &ec);
            let bc = ctx.union(&eb, &ec);
            let right = ctx.union(&ea, &bc);
            assert_structurally_equal(&mut ctx, &left, &right);
        }

        #[test]
        fn evaluation_is_deterministic(e in arb_expr(4)) {
            let mut ctx = Ctx::new_test();
            let first = e.eval(&mut ctx);
            let second = e.eval(&mut ctx);
            prop_assert_eq!(first, second);
        }

        #[test]
        fn intersection_commutes(a in arb_expr(3), b in arb_expr(3)) {
            let mut ctx = Ctx::new_test();
            let ea = a.eval(&mut ctx);
            let eb = b.eval(&mut ctx);
            let ab = ctx.intersect(&ea, &eb);
            let ba = ctx.intersect(&eb, &ea);
            assert_structurally_equal(&mut ctx, &ab, &ba);
        }
    }
}
