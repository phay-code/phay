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
disjoint value kinds. [`Dnfs`](src/types.rs) stores one Boolean expression for each
kind. Operations apply field by field; top in the product field means every
pair, not every value. A variable or definition reference appears in all four
fields because it can describe values of any kind.

Those expressions are stored as binary decision diagrams (BDDs): shared graphs
that test whether a value belongs to an atom, such as a basic type or pair
type. The graph handles the Boolean combinations, while semantic algorithms
interpret relationships between atoms. For example, two distinct basic atoms
may overlap, and a pair with an empty component describes no values.

[`BddContext`](src/bdd.rs) uses an additional *lazy union* branch. A node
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

## Subtyping and recursive search

[`subtype.rs`](src/subtype.rs) follows the [foundation paper](#parametric-subtyping):
`S <= T` holds exactly when the difference `S & ~T` is empty. At a high level,
the check:

1. Streams conjunctions separately for each value kind. A union is empty only
   when every conjunction is empty.
2. Eliminates top-level variables using the paper's rules for pairs/functions
   and the record-specific outer-literal rule below. Nested occurrences keep
   their dependencies on the same shared variables.
3. Checks basic conjunctions through the consumer's predicate, or decomposes
   pair, function, and record conjunctions into emptiness questions about their
   components or field values.

Pair decomposition considers ways to exclude the negative pair types.
Function decomposition checks domain coverage and the corresponding result
requirements, using the primer's `Phi^0` search to avoid constructing every
subset explicitly. These searches can branch substantially; they are not
limited to comparing one constructor with another.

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

This matcher shares normalization and saturation with tallying. It neither
calls the public tally cursor nor constructs a witness substitution. The core
does not call back into public subtyping or use the outer emptiness assumptions;
otherwise matching could justify itself circularly.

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
| Normalize | Decompose inequalities into alternative conjunctions of variable bounds. | [normalize.rs](src/constraints/normalize.rs) |
| Merge | Combine a variable's lower bounds by union and upper bounds by intersection, forming an interval `L <= alpha <= U`. | [merge.rs](src/constraints/merge.rs) |
| Saturate | Require `L <= U` for each interval and propagate the consequences until the selected alternative is consistent. | [saturate.rs](src/constraints/saturate.rs) |
| Build equations | Express each interval as `alpha = (L \| beta) & U`, with a fresh parameter `beta` describing its permitted choices. | [equations.rs](src/constraints/equations.rs) |
| Solve equations | Resolve dependencies into a simultaneous substitution, creating recursive definitions where needed. | [solve.rs](src/constraints/solve.rs) |

Normalization alone does not establish consistency. Ancestor matching stops
after finding a saturated alternative; public [`tally`](src/tally.rs) connects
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
- **Named recursive groups.** Instead of the paper's nested recursive binders
  in `Unify`, equation solving finds mutually dependent groups in a dependency
  graph. Acyclic bindings substitute already solved dependencies; cyclic groups
  become named definitions with explicit outside parameters. Definition IDs are
  reserved before constructing the group's bodies, permitting mutual references.

Each returned substitution describes a family through its fresh parameters,
not just one choice of interval endpoints. Families may overlap or repeat;
the implementation does not automatically minimize or deduplicate them.

## Substitution, generics, and optional cleanup

[`poly.rs`](src/poly.rs) applies substitutions simultaneously throughout
constructor components and reference arguments. For example, bindings
`A := B` and `B := A` swap variables rather than following replacements again.
Composition represents sequential application. Definitions do not capture
outside variables: bodies use declared parameters, and substitution changes
reference arguments rather than shared bodies. Reached references unfold when
needed by semantic checks. Rank-1 generalization and instantiation are provided
separately from recursive definition parameters.

[`simplify.rs`](src/simplify.rs) optionally reduces types in the existing BDD
representation. It simplifies components and accepts cheaper, semantically
equivalent candidates from a fixed local set. It does not find a globally
smallest representation, canonicalize semantic equality, or inline definitions.
Keeping it explicit avoids adding semantic checks to every construction or
solver step.

Tally solutions similarly offer explicit `simplify_replacements` and
`cleanup_parameters` operations. Cleanup uses [meaningful
variables](#meaningful-variables): a parameter matters when replacing it with
bottom changes a replacement's meaning. Semantically irrelevant parameters
are removed without changing the family; shared definition bodies remain
unchanged. Combining relevant parameters or removing subsumed families is
separate planned work, not part of this cleanup.

## Record extension

Records are a fourth value kind for immutable structural records, with
consumer-defined field labels, required/optional/absent fields, and open/closed
constructors. Construction, Boolean combinations, rendering, substitution,
variable collection, and reference unfolding support them. Exact
subtyping and independent constraint normalization handle Boolean combinations
of constructors and ordinary variables. Recursive checking and tallying use
the existing guarded search and generic equation solver. `record_ops.rs`
provides known-label projection, update, deletion, and right-biased concatenation.
Optional simplification reduces record field values and Boolean redundancy
without using the operations' conservative approximations.
The extension does not add computed keys, typed defaults, row variables, or
mutation.
Possible further extensions are tracked in the
[implementation notes](../../IMPLEMENTATION.md).

### Representation and field semantics

Record constructors, variables, and references live in a kind-local BDD
arena, like products and arrows. The tuple reduction in [Implementing
Set-Theoretic Types](#implementing-set-theoretic-types), Section 6.1, is an
algorithm for constructor decomposition, not a replacement for BDD storage or
a requirement to encode public record types as products.

`TypeConfig::Label` provides field identities. Labels are privately interned by
equality into stable integer IDs; constructor fields are sorted by these IDs.
This shares constructors independently of input order without requiring
consumer labels to support hashing or sorting. Diagnostic names do not define
identity. Duplicate labels are rejected before changing the label or BDD arenas.
The label registry is separate from basic types and from definition identities.

A field description is a pair `(value_type, may_be_absent)`. Required `Int`
is `(Int, false)`, optional `Int` is `(Int, true)`, and a forbidden field is
`(bottom, true)`. A required empty-valued field makes the record impossible;
an optional empty-valued field merely requires absence. Construction stores
these descriptions without deciding emptiness. The symbolic operations in
`records.rs` intersect value types while ANDing absence flags; field difference
subtracts value types and retains absence only when the excluded field does not
allow it. Thus optional `Int` minus required `Int` leaves absence, whereas
optional `Int` minus absence leaves required `Int`. Absence itself is not a
value or a consumer basic type.

An unlisted field defaults to absent in a closed constructor and optional
`top` in an open one. Openness includes labels not yet interned by the
context; the current label registry is not a finite universe of possible
fields. Labels are not drawn from value types and need no cardinality API.

### Mapping the row-free rules

[Revisiting Row Polymorphism](#row-polymorphism) explicitly gives record
normalization without row variables in Section 3.3.1. Restrict its field
syntax to value-plus-absence descriptions and its defaults to open/closed.
No field or row variables, row substitutions, or harmonization stage are
needed for this extension.

| Published rule | Integration |
| --- | --- |
| Section 3.2: remove noncontradictory outer variable literals for universal emptiness | `records_are_empty` in `subtype.rs` erases only outer literals, retaining nested occurrences and the record-kind restriction. |
| Proposition 3.3: optional-type subtyping | A field can be empty only when absence is forbidden and its full value type is empty. |
| Proposition 3.6: record containment | `record_partitions_are_empty` streams mentioned-label assignments and the additional-fields case. |
| Section 3.3.1: isolate substitutable variables | `Normalizer::isolate` embeds the full record clause before complementing an upper bound. |
| Section 3.3.1: normalize constructor-only clauses | `RecordPartition` tasks require every assignment; `RecordFields` tasks offer alternative value-emptiness constraints. Merging, saturation, and equation solving stay generic. |

`RecordComponents` in `records.rs` collects the labels mentioned by the positive
and negative record atoms of one clause. Each negative atom must be violated
at a named field or outside that set of labels. Proposition 3.6 quantifies
over every assignment of negative atoms to these cases. Emptiness requires
all assignments to succeed; within one assignment, an empty field or a
covering default is sufficient. Both schedulers stream these choices rather
than collecting them. Each keeps one partial assignment and defers its siblings,
instead of constructing every partition or BDD path up front.

In the open/closed fragment, a violation outside the mentioned labels is
possible only when every positive record is open and the assigned negative
record is closed. Several such negatives can use the same additional field.
If a positive is closed or the negative is open, this assignment is impossible
and needs no field-value checks. This is exact default coverage, not the
existence approximation used by field transformations. The default
intersection always allows absence, so it cannot itself be empty. Likewise,
a named field allowing absence cannot be empty; otherwise the schedulers
recurse on its full value type. An already empty accumulator discharges all
extensions of a partial partition.

Ordinary variables require different treatment in checking and solving.
For universal emptiness, the tagged model permits changing a value's outer
variable-membership tags without changing its structure or its children's
tags. Thus noncontradictory outer literals cannot remove the last witness
of a constructor clause. This is an emptiness result, not type equivalence:
`A & { x: ~A, ... }` is not equivalent to `{ x: ~A, ... }`, nor does the
rule replace nested `A` by `top`. The tagged account of the 2011 subtyping
relation is given by [Gesbert et al.](#tagged-polymorphic-semantics), Section 5.
Existing product/arrow paths retain their 2011-style elimination; the new
record path uses the published outer-literal rule without transplanting
the newer papers' descriptor layout or recursive cache.

For tallying, an outer variable that may be substituted must instead be
isolated. Writing the rest of the full-type clause as `R`, emptiness of
`A & R` gives `A <= ~R`, and emptiness of `~A & R` gives `R <= A`.
One shared substitution spans all kinds and all fields. Only after isolation
finds no substitutable outer variable may the protected literals be removed
and constructors decomposed. `TypeVar::is_free` remains unrelated to solver
protection. Reuse the existing query-local variable order.

These bound directions follow Boolean equivalence. Section 3.3.1's displayed
negative-variable lower bound in the linked author's PDF appears to add an
extra complement to `R`; this is not an author-confirmed erratum. The
implementation retains `R <= A`, not `~R <= A`. Upper bounds complement the
full-type embedding of a kind-local clause, leaving other value kinds available.

Reference unfolding keeps the existing context and definition contracts.
Field emptiness enters the checker's bounded search like other component
emptiness; field alternatives use pending-aware OR, while paths and partition
assignments use pending-aware AND. The independent normalizer instead retains
its frontier across bounded pulls. Neither scheduler normalizes BDDs or imports
the other scheduler's proofs.

Record recursion uses the same regularity, contractivity, and finite
instantiated-component-graph contracts as the other constructors. The checker
retains the original signed record clause before erasing its outer variables,
and matches only against active, guarded record ancestors. Its factored
requirements retain the record-kind restriction, both constructor polarities,
and both variable polarities under one independent substitution witness.

The normalizer instead scopes a constructor-only record assumption after
variable isolation and removal of protected outer literals. It stays active
across every partition and field alternative, then leaves scope before a sibling
path runs. Repeated clauses reuse the current branch's accumulated bounds;
neither assumptions nor chosen consequences leak between alternatives.
Field-value descent is a guard; alias unfolding, variable erasure, and
label/default processing are not. Bounded checker passes and suspended
normalizer pulls retain their existing scope and `Pending` invariants.

Record dependency collection, parameterized equations, and recursive group
construction use the generic tallying stages unchanged. Generated groups reserve
every definition ID before constructing bodies. Parameters expose all outside
variables, including protected variables and negative field occurrences, so
shared definitions capture no implicit environment. Finite oracle fixtures in
`testing::records` do not establish termination or completeness for recursion;
the guarded search and finite-component contracts remain essential.

### Transformation precision

Checking and solving keep exact Boolean record semantics. Only record
operations in `record_ops.rs` derive the temporary positive forms of the
[2023 record paper](#records-maps-and-structs), Section 4.1. In the open/closed fragment,
Remark 4.3 reduces its `S` set to a Boolean: some field outside the explicit
labels must exist. A streaming cursor adds the operated-on label to that
explicit set before decomposing the input. Each negative record contributes a
violation at one explicit field or an additional-field existence requirement.
Empty forms are rejected before any field is overwritten; otherwise updating
an impossible field could incorrectly turn an empty input into a nonempty result.

Known-label update/deletion and right-biased concatenation use the
conservative merge treatment in Section 4.2, equations (15)--(16), discarding
these outer existence requirements from positive operation forms. The
implementation does not erase constraints globally, beneath negation, or inside
untouched field-value types. Projection retains the existence flag until empty
forms have been removed, then unions the projected value types and absence flags
(equation 14). For variable-free inputs this is exact; the flag places no further
restriction on an explicit projected label.

Concatenation streams pairs of forms, resolving each explicit label against both
constructors' defaults. A required right field wins. An optional right field
unions its possible values with the left values, and permits absence only when
both sides permit it. Either open default makes the result open. This retains
correlations between union branches instead of merging every field independently
across the entire input. Operation results use ordinary BDD-backed record atoms;
temporary forms and their existence flags are not persistent type storage.

Operations also forget outer ordinary-variable literals, without substituting
inside fields. A transformed value cannot retain arbitrary membership constraints
on its original record. This is an operational upper bound, not the checker's
emptiness equivalence or a row-polymorphic preservation rule. Even projection
can be wider with variables: projecting `x` from `{ x: Int, y: A }` yields `Int`,
although choosing `A = bottom` leaves no possible source record. The nested `A`
is retained, not globally replaced with `top`. One shared assignment still
interprets every retained field variable and update value.

Possible non-record operands produce `RecordOperationError::NotRecord` rather
than being silently filtered. Bottom inputs are accepted and have no observations
or transformation results. Missing-label policy belongs to the consumer:
projection exposes present values and absence separately, without introducing a
nil basic type. Computed-key formulas, typed defaults, and mutation remain out of
scope.

### Simplification and presentation

Record simplification uses the same bottom-up BDD rewriting and exact subtype
checks as the other value kinds. Required empty fields make a constructor empty;
optional empty fields become absence. After simplifying value types, it omits
optional `top` fields in open constructors and absent fields in closed ones,
because they match the respective defaults. Required fields are never omitted
for matching a default's value type alone. An empty open constructor becomes
record-kind top, not the universe of all values.

Boolean reduction preserves both outer variable membership and additional-field
existence. For example, `open{} & ~closed{}` still excludes the empty record.
The simplifier never derives the temporary positive operation forms. Doing so
would lose precisely the constraints that distinguish semantic equivalence from
an operation's upper bound. Reference arguments are simplified; registered
definition bodies and formal parameters stay unchanged. Tally postprocessing
shares this rewriting across replacements without changing binding domains or
parameter metadata; parameter cleanup remains a separate explicit operation.

Formula and tree rendering use the stored representation without semantic
queries, simplification, or definition unfolding. Required fields use `x: T`,
optional fields use `x?: T`, absence uses `x?: ⊥`, and `...` marks an open
default. Simplifying deletion results can turn a closed `{ x?: ⊥ }` into
`{}`, but the corresponding open exclusion must remain explicit. Simplifying
an operation result preserves its existing upper bound, not a more precise
image that the operation discarded. Nested values and reference arguments are
depth-limited; recursive references show their names rather than their bodies.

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
operations in `bdd.rs`, and the split by value kind in `types.rs`. Section 4.2
explains constructor decomposition and the `Phi^0` function search in
`subtype.rs`. Its wider discussion is background, not a specification of a
language implemented by this crate.

### Parametric subtyping

Giuseppe Castagna and Zhiwu Xu, *Set-theoretic Foundation of Parametric
Polymorphism and Subtyping*. ICFP 2011.
[Extended version](https://www.irif.fr/~gc/papers/parametricsub-extended.pdf),
[DOI](https://doi.org/10.1145/2034773.2034788).

The semantic foundation for Boolean types with variables, products, functions,
and recursion. Section 2.6 outlines the six-step subtyping algorithm;
Section 3 supplies the variable-elimination and constructor-decomposition
results implemented in `subtype.rs` (notably Lemmas 3.10--3.16). Appendix A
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
C.1.3 for equation construction and solving. `tally.rs` exposes those stages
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
`is_meaningful` and `meaningful_vars` in `subtype.rs`, and parameter cleanup
in `tally.rs`. The crate does not implement the paper's variant language or
its complete inference system.

### Lazier BDDs

José Valim and Guillaume Duboc, *Lazier Binary Decision Diagrams (BDDs) for
set-theoretic types*. December 2, 2025.
[Elixir article](https://elixir-lang.org/blog/2025/12/02/lazier-bdds-for-set-theoretic-types/).

Explains practical expansion problems and revised intersection and difference
formulas. `bdd.rs` adopts the equal-root intersection and earlier-left-root
difference rules from the sections "Lazier BDDs (for intersections)" and
"Lazier BDDs (for differences)". Use the formulas after the March 18, 2026
correction, which removed earlier equal-root difference special cases. The
remaining local materialization cases are described above.

### Records, maps, and structs

Giuseppe Castagna, *Typing Records, Maps, and Structs*. PACMPL 7, ICFP, 2023.
[Author's PDF](https://www.irif.fr/~gc/papers/icfp23.pdf),
[DOI](https://doi.org/10.1145/3607838).

Develops semantic record and map types, decomposition rules, and operations
such as field selection, concatenation, and deletion. Section 3 and the
open/closed specialization of Sections 4.1--4.3 guide the record extension
above. General maps and computed keys are outside that scope. Record storage
and exact constructor decomposition are implemented; `record_ops.rs` uses
Section 4.1 and Section 4.2's known-label projection and conservative merge
formulas. The generalized map/computed-key formulas are not implemented.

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

Section 3.2, Propositions 3.3 and 3.6, and the row-free base algorithm in
Section 3.3.1 supply the record subtyping and normalization rules in
`subtype.rs`, `records.rs`, and `constraints/normalize.rs`. Recursion uses this
crate's existing guarded search rather than the paper's caching implementation.
The row-variable extensions in later sections are not selected for current
implementation. Their restricted row-tallying completeness result must not
be confused with the requirements for the row-free fragment.

### Tagged polymorphic semantics

Nils Gesbert, Pierre Genevès, and Nabil Layaïda, *A Logical Approach to
Deciding Semantic Subtyping*. TOPLAS 38(1), 2015.
[Author's PDF](https://tyrex.inria.fr/people/nils.gesbert/publis/2015-TOPLAS.pdf),
[DOI](https://doi.org/10.1145/2812805).

Section 5 gives a tagged interpretation and relates it to the convex-model
subtyping of Castagna and Xu (2011). It supports the semantic correspondence
used above; the crate does not implement this paper's tree-logic decision
procedure.
