# Implementation details

This document explains how `phay-typing` fits together and where it differs
from its reference algorithms. Start with the [README](README.md) for
capabilities and configuration. Rustdoc owns the precise API contracts and
local invariants; the [references](#references) below provide the theory and
derivations.

For unfinished work, limitations, and performance investigations, see the
[implementation notes](../../IMPLEMENTATION.md).

## Representation

Types are sets of values, so union, intersection, and complement have their
ordinary set meanings. Pairs, functions, basic values, and records form four
disjoint value kinds. [`Dnfs`](src/types/mod.rs) stores one Boolean expression for each
kind. Operations apply field by field; top in the product field means every
pair, not every value. A variable or definition reference appears in all four
fields because it can describe values of any kind.

Those expressions are stored as binary decision diagrams (BDDs): shared graphs
that test whether a value belongs to an atom, such as a basic type or pair
type. The graph handles the Boolean combinations, while semantic algorithms
interpret relationships between atoms. For example, two distinct basic atoms
may overlap, and a pair with an empty component describes no values.

[`BddContext`](src/bdd/mod.rs) uses an additional *lazy union* branch. A node
`(atom, high, lazy, low)` means:

```text
(atom & high) | lazy | (~atom & low)
```

The lazy branch retains an alternative without distributing it into both
outcomes of the atom test. Identical stored nodes share storage
(*hash-consing*), and atoms are ordered by first use. Neither this sharing nor
`Dnfs` handle equality establishes semantic equality.

Semantic checks read conjunctions (requirements that must all hold together)
directly from graph paths. The union of these conjunctions is a *disjunctive
normal form* (DNF), but the implementation does not build the complete list.
This avoids allocating every path before a check can begin. A compact graph
can still have exponentially many paths.

### Differences from the BDD references

The starting point is [the covariance primer](#covariance-primer), Section
4.3. The implementation adds explicit operation caches and a direct complement
operation, rather than defining complement through difference alone.

Two formulas from the [Elixir article](#lazier-bdds) preserve more lazy unions:

- Intersection of equal-root nodes keeps the intersection of their lazy
  branches in the result's lazy branch.
- Difference with an earlier left root, by atom order, subtracts the right
  expression from each of the left node's three branches independently.

These are selective changes, not a claim that every operation stays lazy.
Complement and the other root-order cases of difference still materialize
lazy branches locally. Atom ordering also affects graph size and redundant
path enumeration.

`BddContext::normalize` explicitly produces an ordinary reduced ordered BDD,
useful for Boolean comparison within one context. Subtyping and constraint
solving do not call it. Boolean normalization treats atoms as independent
propositions; it is not semantic type simplification.

Unlike the primer's specialized representations for individual base kinds,
this crate uses a generic BDD for all consumer-defined basic types.
`TypeBasic::conjunction_is_empty` supplies their semantics, including arbitrary
overlaps and complements. The crate does not prescribe a language's numeric
hierarchy, string types, or tags.

Record constructors use sorted, privately interned `TypeConfig::Label`
identities. Labels name fields, not value types; consumer labels need equality
but no hashing or ordering. Each field stores a full `value_type` and a separate
`allows_absence` flag: required `Int` is `(Int, false)`, optional `Int` is
`(Int, true)`, and absence is `(bottom, true)`. Required bottom makes a record
empty, whereas optional bottom forbids only that field's presence. Unlisted
fields default to absence in closed constructors and optional top in open ones,
including labels not registered in the context. This follows [Implementing
Set-Theoretic Types](#implementing-set-theoretic-types), Section 6.1, without
encoding records as stored products.

## Subtyping and recursive search

The [subtyping module](src/subtype/mod.rs) follows the [foundation paper](#parametric-subtyping):
`S <= T` holds exactly when the difference `S & ~T` is empty. At a high level,
the check:

1. Streams conjunctions separately for each value kind. A union is empty only
   when every conjunction is empty.
2. Eliminates top-level variables while preserving their shared meaning inside
   constructor components.
3. Checks basic conjunctions through the consumer's predicate, or decomposes
   pair, function, and record conjunctions into emptiness questions about their
   components or field values.

Pair decomposition considers ways to exclude the negative pair types.
Function decomposition checks domain coverage and the corresponding result
requirements, using the primer's `Phi^0` search to avoid constructing every
subset explicitly. These searches can branch substantially; they are not
limited to comparing one constructor with another.

Record decomposition follows [Revisiting Row Polymorphism](#row-polymorphism),
Proposition 3.6. Each excluded constructor must fail at a mentioned label or an
additional field. Checking streams every assignment of exclusions to these
cases; an impossible default or empty required field discharges an assignment.
An additional-field violation is possible only when all included records are
open and the excluded record is closed. The `records` module supplies field algebra
and label alignment, not semantic decisions or partition enumeration.

For record emptiness, Section 3.2 permits erasing noncontradictory outer variable
literals while retaining nested occurrences. In the [tagged interpretation](#tagged-polymorphic-semantics),
a value's outer variable memberships can vary independently of its children.
This preserves emptiness, not equivalence: `A & { x: ~A, ... }` is not equivalent
to `{ x: ~A, ... }`. Pairs and functions use the foundation paper's elimination
rules. All three use the guarded recursive search below, not the record paper's
cache layout.

### Instance memoization

Recursive unfolding can revisit a question with different arguments or newly
introduced variables. Remembering earlier questions (*memoization*) must
therefore account for more than exact repetition.
Foundation Appendix A, Theorem A.9 describes three memo checks: exact
repetition, being a substitution instance of a memoized type, and becoming
such an instance after removing intersected atoms.

The implementation covers these cases through an exact-handle fast path and
a more general containment question. Before eliminating variables, it records
the current product, arrow, or record conjunction as a conditional emptiness
assumption: it assumes the conjunction is empty while checking its expansion.
A later conjunction can reuse an active same-kind ancestor when:

```text
current <= ancestor[fresh variables := suitable types]
```

Every ancestor variable is first renamed apart; every current variable is
protected from replacement. The independent constraint core checks whether
one shared substitution can make this containment hold. An exact instance
satisfies this relation, as does an instance with additional intersections.
The code does not reproduce the paper's memo layout or explicitly enumerate
sets of atoms to remove.

Reuse is guarded: the search must have descended through a pair component,
function component, or record field value since recording the ancestor.
Merely unfolding an alias or processing record labels/defaults does not
count. Assumptions last only for their active expansion; a completed descendant
may depend on an ancestor, so its result cannot be cached as an unconditional
emptiness proof.

Independent containment answers, in contrast, can be cached by the original
`(current, ancestor)` handles for the duration of a query. Matching factors the
ancestor into known conjuncts, trying its kind restriction and positive
constructors first. All requirements share one renaming and solver state, so
different conjuncts cannot use incompatible substitutions.

Variable elimination already constructs some useful substitutions: negative
variables become complements of fresh variables, and positive variables gain
fresh constructor alternatives. Each active ancestor retains its instance under
these branch-local substitutions. Before searching for an unknown substitution,
the independent constraint core checks containment in this known instance with
every variable protected. This avoids rediscovering a mapping already available
to the checker, including when unfolding gives Boolean-equivalent components
different stored handles. It is not Boolean normalization or semantic caching by
canonical type handles.

Known instances retain the original ancestor's scope and guard depth. They are
restored between variable-elimination branches and when a clause finishes, even
when the result is pending or refuted. Only a successful fixed containment check
can close the current guarded obligation. Its failure says nothing about other
possible instances and does not enter the general containment cache.

This matcher shares normalization and saturation with tallying. It neither
calls the public tally cursor nor constructs a witness substitution. The core
does not call back into public subtyping or use the outer emptiness assumptions;
otherwise matching could justify itself circularly.
The normalizer isolates variables before installing constructor-only assumptions;
it does not reuse the checker's signed clauses or proofs.

The checker also tries bounded emptiness proofs through this independent core
after unfolding references and before decomposing product clauses containing
exclusions. These checks protect every variable and use no outer assumptions.
Success discharges the obligation directly; failure or suspension leaves ordinary
decomposition and guarded ancestor matching available. Checking a complete product
clause keeps its exclusions available: testing only its positive components can
expand recursive arguments unnecessarily before an exclusion makes the clause
empty. The same expansion can make ancestor matching much harder than the original
query.

### Fair exploration

The foundation's nonempty recursive-type termination argument, Appendix A,
Corollary A.6, explicitly assumes breadth-first exploration. A depth-first
search can instead remain on a recursive branch and never reach a decisive
sibling.

The implementation uses *iterative deepening*: repeated depth-bounded passes
with increasing allowances, rather than retaining an eager breadth-first
frontier. Each obligation is proven, refuted, or pending. Reaching an allowance
does not mean nonempty; pending AND/OR branches still inspect siblings that
could decide the result. Independent ancestor matching is also bounded within
each pass, so a difficult match cannot monopolize exploration. Unfinished
matches are retried, not cached as failures.

This trades recomputation of shallow work for smaller retained search state.
It does not remove the caller's regularity, contractivity, and finite solver
component-graph requirements, or bound individual Boolean operations and
consumer callbacks.

## Constraint solving and tallying

[`constraints/`](src/constraints/mod.rs) implements the shared solver from
[Polymorphic Functions, Part 2](#constraint-solving). Each input is an
inequality `S <= T`; all inputs must hold under the same substitution.
Protected variables remain unchanged. The stages are:

| Stage | Responsibility | Code |
| --- | --- | --- |
| Normalize | Decompose inequalities into alternative conjunctions of variable bounds. | [`normalize`](src/constraints/normalize/mod.rs) |
| Merge | Combine a variable's lower bounds by union and upper bounds by intersection, forming an interval `L <= alpha <= U`. | [`merge`](src/constraints/merge/mod.rs) |
| Saturate | Require `L <= U` for each interval and propagate the consequences until the selected alternative is consistent. | [`saturate`](src/constraints/saturate/mod.rs) |
| Build equations | Express each interval as `alpha = (L \| beta) & U`, with a fresh parameter `beta` describing its permitted choices. | [`equations`](src/constraints/equations/mod.rs) |
| Solve equations | Resolve dependencies into a simultaneous substitution, creating recursive definitions where needed. | [`solve`](src/constraints/solve/mod.rs) |

Normalization and saturation are interleaved. Before exploring another choice,
normalization can report the bounds already selected on one branch. Saturation
checks those bounds first, rejecting conflicts before combining more alternatives.
The branch retains a continuation with every unfinished obligation and constructor
assumption; consistent prefix bounds cannot yield a solution until that work
finishes. Sibling alternatives keep their own bounds and continuations.

Normalization alone does not establish consistency. Ancestor matching stops
after finding a saturated alternative; public [`tally`](src/tally/mod.rs) connects
all five stages to return solution families.

The main implementation choices beyond the paper are:

- **On-demand alternatives.** Normalization and saturation are pull cursors,
  not eagerly constructed collections. Public tallying solves one ready branch
  at a time. Polling preserves unfinished work; its allowance counts solver
  continuations, not elapsed time or every underlying operation.
- **Query-local variable order.** Variables that may be replaced precede
  protected ones, with stable encounter order within each group. This supplies
  the paper's ordering without requiring consumer identities to implement
  hashing or ordering. Protection is independent of `TypeVar::is_free`.
  Input inequalities whose subtype has no substitutable variables run first,
  exposing facts about known types early. This scheduling uses the registry
  built from the original input order; it never changes IDs or protection.
- **Conjunctive targets.** Normalization ignores target kinds absent from the
  source. If the remaining target is a single pair, function, or record
  conjunction, normalization splits its requirements before forming differences,
  even when every conjunct is a variable literal. For example, an arrow-only
  source exposes the function requirements in `A & ~(A -> B)`, even though `A`
  can also contain other kinds. Constructor requirements run before variable literals,
  avoiding large self-dependent bounds when an outer variable also occurs in
  components. Splitting variable-only targets such as `A & P` also keeps a
  protected conjunct separate from bounds on a substitutable variable, avoiding
  repeated saturation proofs. Every requirement retains the relevant kind
  restriction and uses the original shared registry and substitution. Recognition
  inspects at most two BDD paths; it does not expand a union into all its
  alternatives.
- **Named recursive groups.** Instead of the paper's nested recursive binders
  in `Unify`, equation solving finds mutually dependent groups in a dependency
  graph. Acyclic bindings substitute already solved dependencies; cyclic groups
  become named definitions with explicit outside parameters. Definition IDs are
  reserved before constructing the group's bodies, permitting mutual references.

Each returned substitution describes a family through its fresh parameters,
not just one choice of interval endpoints. Families may overlap or repeat;
the implementation does not automatically minimize or deduplicate them.

Record normalization uses the row-free rules of [Revisiting Row
Polymorphism](#row-polymorphism), Section 3.3.1, with the same field decomposition
as checking but independent scheduling and assumptions. Variable isolation comes
first: emptiness of `A & R` gives `A <= ~R`, whereas emptiness of `~A & R` gives
`R <= A`. Upper bounds complement the full-type embedding, leaving other kinds
available. The linked paper's displayed negative-variable lower bound appears
to add an extra complement; this is not an author-confirmed erratum. The
implementation follows Boolean equivalence. Merging, saturation, and equation
solving operate on full types independently of constructor kind.

When an open positive record conjunction excludes a closed record, a fresh extra
field can violate that exclusion without narrowing any named fields. Normalization
checks only this assignment: proving it empty also proves every narrower
named-field assignment empty. Several closed exclusions can share the extra
field. Skipping the redundant assignments preserves the solutions while avoiding
repeated combinations of stronger variable bounds.
The same pruning applies when a named-field violation leaves its accumulator
unchanged, for example when a required field is forbidden by the excluded record.
This uses exact field-algebra results, not semantic subtyping queries.

## Substitution, generics, and optional cleanup

The [`poly` module](src/poly/mod.rs) applies substitutions simultaneously throughout
constructor components and reference arguments. For example, bindings
`A := B` and `B := A` swap variables rather than following replacements again.
Composition represents sequential application. Definitions do not capture
outside variables: bodies use declared parameters, and substitution changes
reference arguments rather than shared bodies. Reached references unfold when
needed by semantic checks. Rank-1 generalization and instantiation are provided
separately from recursive definition parameters.

The [`simplify` module](src/simplify/mod.rs) optionally reduces types in the existing BDD
representation. It simplifies components and accepts cheaper, semantically
equivalent candidates from a fixed local set. It does not find a globally
smallest representation, canonicalize semantic equality, or inline definitions.
Keeping it explicit avoids adding semantic checks to every construction or
solver step.

Local constructor reductions include empty pairs, universal function types with
empty domains, and record fields matching their open/closed defaults. These
preserve exact variable membership and exclusions; operational upper bounds
cannot substitute for equivalence. Rendering is separate and read-only: it
shows stored formulas or trees, limits nested components and arguments by
depth, and never unfolds definition bodies.

Tally solutions similarly offer explicit `simplify_replacements` and
`cleanup_parameters` operations. Cleanup uses [meaningful
variables](#meaningful-variables): a parameter matters when replacing it with
bottom changes a replacement's meaning. Semantically irrelevant parameters
are removed without changing the family; shared definition bodies remain
unchanged. Combining relevant parameters or removing subsumed families is
separate planned work, not part of this cleanup.

## Record operations

The [`record_ops` module](src/record_ops/mod.rs) implements known-label projection, immutable
update/deletion, and right-biased concatenation using [Typing Records, Maps,
and Structs](#records-maps-and-structs), Sections 4.1--4.2. These operations need
temporary positive forms rather than signed constructor clauses: each form has
explicit field constraints, openness, and a flag requiring an additional field
to exist. Remark 4.3 reduces the paper's `S` set to this flag for open/closed
defaults. A cursor streams forms, adding operated-on labels before decomposition
and rejecting impossible forms before overwriting fields.

Projection unions possible field values and absence permissions (equation 14).
Transformations follow equations 15--16, discarding only the forms' outer
additional-field existence requirements. Concatenation streams pairs of forms
to retain correlations across union branches; optional right fields fall back
to the left. Results are ordinary BDD-backed types. Negative constraints are
decomposed first, and untouched nested constraints remain intact.

Operations also forget outer variable membership while retaining variables in
fields. These are sound upper bounds, not row-polymorphic preservation rules.
Even projection can be wider with variables: projecting `x` from
`{ x: Int, y: A }` yields `Int`, although `A = bottom` leaves no source record.
For variable-free types projection is exact. Exact checking, normalization, and
simplification never use this operational widening. For example,
`open{} & ~closed{}` must still exclude the empty record when simplified.

## Testing boundary

Inline unit tests can inspect implementation invariants. The separate
`tests/public_api.rs` integration target instead compiles against the public
library, enforcing the same access restrictions as a consumer. Its owned syntax
and configurations do not reuse production test helpers or expose private
storage. Independent membership models determine expected containment for
explicit ground fragments. The data model partitions values by query-visible
membership rather than treating shallow samples as exhaustive; the separate
arrow model has a narrower first-order scope. Other behavioral laws and public
workflow checks can share implementation bugs. The [test guide](tests/README.md)
states each model and exhaustive domain, including the public comparison step
needed to observe opaque solver replacements. Constructor lowering alone is not
a semantic oracle.

Recursive input recipes preserve fixed arity and guarded cycles while restricting
recursive arguments to a finite set of permutations. Their structural and
shrinking checks do not use successful semantic queries as proof of validity.
Stateful definition tests complete each cursor before replacing reached bodies;
they do not require redefinition during an active search to be supported.

Fuzz targets compile the same consumer-owned harness as a separate library.
Total byte decoders construct valid bounded inputs and feed the existing
independent models or recursive laws; minimization does not rely on rejecting
invalid graphs. Mutation campaigns run only the public integration target in
temporary source copies, keeping consumer assertion gaps separate from internal
test coverage. Neither technique establishes unrestricted completeness.

## References

These links identify the public sources, not optional local research copies.
Section numbers refer to the linked versions. No paper is required reading
to use the public API.

### Covariance primer

Giuseppe Castagna, *Covariance and Contravariance: A Fresh Look at an Old
Issue (A Primer in Advanced Type Systems for Learning Functional
Programmers)*. LMCS 16(1), 2020; use the corrected and enhanced version of
February 1, 2023. [Author's PDF](https://www.irif.fr/~gc/papers/covcon-again.pdf),
[DOI](https://doi.org/10.23638/LMCS-16(1:15)2020).

An example-driven introduction to advanced typing and implementation
techniques. Section 4.3 supplies the lazy-union BDD representation and Boolean
operations in `bdd`, and the split by value kind in `types`. Section 4.2
explains constructor decomposition and the `Phi^0` function search in
`subtype`. Its wider discussion is background, not a specification of a
language implemented by this crate.

### Parametric subtyping

Giuseppe Castagna and Zhiwu Xu, *Set-theoretic Foundation of Parametric
Polymorphism and Subtyping*. ICFP 2011.
[Extended version](https://www.irif.fr/~gc/papers/parametricsub-extended.pdf),
[DOI](https://doi.org/10.1145/2034773.2034788).

The semantic foundation for Boolean types with variables, products, functions,
and recursion. Section 2.6 outlines the six-step subtyping algorithm;
Section 3 supplies the variable-elimination and constructor-decomposition
results implemented in `subtype` (notably Lemmas 3.10--3.16). Appendix A
supplies the recursive termination and memoization argument. The scoped
containment matcher and iterative-deepening scheduler above are implementation
choices, not literal transcriptions of that appendix.

### Constraint solving

Giuseppe Castagna, Kim Nguyễn, Zhiwu Xu, and Pietro Abate, *Polymorphic
Functions with Set-Theoretic Types, Part 2: Local Type Inference and Type
Reconstruction*. POPL 2015.
[Extended version](https://www.irif.fr/~gc/papers/polydeuces-part2.pdf),
[DOI](https://doi.org/10.1145/2676726.2676991).

Develops local inference and reconstruction using subtype constraints.
Section 3.2.1 introduces tallying; Appendix C.1 gives the algorithm used by
`constraints/`: C.1.1 for normalization, C.1.2 for merging and saturation, and
C.1.3 for equation construction and solving. `tally` exposes those stages
as lazy solution enumeration. The paper's expression-typing and reconstruction
rules are not implemented here.

### Meaningful variables

Giuseppe Castagna, Tommaso Petrucciani, and Kim Nguyễn, *Set-Theoretic Types
for Polymorphic Variants*. ICFP 2016.
[Extended version, arXiv v2](https://arxiv.org/abs/1606.01106v2),
[DOI](https://doi.org/10.1145/2951913.2951928).

Presents a set-theoretic treatment of polymorphic variants and type inference.
Definition A.25 defines meaningful variables by comparing a type with the
result of replacing a variable by bottom. This is the basis of
`is_meaningful` and `meaningful_vars` in `subtype`, and parameter cleanup
in `tally`. The crate does not implement the paper's variant language or
its complete inference system.

### Lazier BDDs

José Valim and Guillaume Duboc, *Lazier Binary Decision Diagrams (BDDs) for
set-theoretic types*. December 2, 2025.
[Elixir article](https://elixir-lang.org/blog/2025/12/02/lazier-bdds-for-set-theoretic-types/).

Explains practical expansion problems and revised intersection and difference
formulas. `bdd` adopts the equal-root intersection and earlier-left-root
difference rules from the sections "Lazier BDDs (for intersections)" and
"Lazier BDDs (for differences)". Use the formulas after the March 18, 2026
correction, which removed earlier equal-root difference special cases. The
remaining local materialization cases are described above.

### Records, maps, and structs

Giuseppe Castagna, *Typing Records, Maps, and Structs*. PACMPL 7, ICFP, 2023.
[Author's PDF](https://www.irif.fr/~gc/papers/icfp23.pdf),
[DOI](https://doi.org/10.1145/3607838).

Section 3 and the open/closed specialization of Sections 4.1--4.3 describe
record semantics and decomposition. `record_ops` uses Section 4.1's positive
forms and Section 4.2's known-label projection and conservative merge formulas.
General maps and computed keys are not implemented.

### Implementing set-theoretic types

Mickaël Laurent and Kim Nguyễn, *Implementing Set-Theoretic Types*.
PACMPL 10, OOPSLA2, 2026. [Author's extended PDF](https://mlaurent.ovh/publications/stt_implem.pdf),
[DOI](https://doi.org/10.1145/3839466).

Section 6.1 describes open/closed records with optional fields, ordinary
polymorphism, and tuple-like subtyping/tallying decomposition, without row
polymorphism. Section 5.1 and Appendix A explain the tagged-variable account.
These guide record representation and decomposition, without
replacing the crate's BDD layout or recursive-search implementation.

### Row polymorphism

Mickaël Laurent, Pierre Donat-Bouillud, Filip Křikava, and Jan Vitek,
*Revisiting Row Polymorphism for Set-Theoretic Types*. PACMPL 10, OOPSLA2,
2026. [Author's extended PDF](https://mlaurent.ovh/publications/row_poly.pdf),
[DOI](https://doi.org/10.1145/3839505).

Section 3.2, Propositions 3.3 and 3.6, and Section 3.3.1 supply the row-free
subtyping and normalization rules in `subtype`, `records`, and
`constraints::normalize`. Recursion uses guarded search rather than the
paper's cache layout. Row variables are not implemented; the later sections'
row-tallying completeness result does not establish the row-free input contracts.

### Tagged polymorphic semantics

Nils Gesbert, Pierre Genevès, and Nabil Layaïda, *A Logical Approach to
Deciding Semantic Subtyping*. TOPLAS 38(1), 2015.
[Author's PDF](https://tyrex.inria.fr/people/nils.gesbert/publis/2015-TOPLAS.pdf),
[DOI](https://doi.org/10.1145/2812805).

Section 5 gives a tagged interpretation and relates it to the convex-model
subtyping of Castagna and Xu (2011). It supports the semantic correspondence
used above; the crate does not implement this paper's tree-logic decision
procedure.
