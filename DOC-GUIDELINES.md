# Documentation Guidelines

These guidelines apply throughout phay: its libraries, language, tools, and
other components. Type-system examples below illustrate the guidance; they
do not limit its scope to `phay-typing`.

## Required writing style

All documentation must follow the technical-writing principles taught in
Google's two short courses:

- [Technical Writing One](https://developers.google.com/tech-writing/one)
- [Technical Writing Two](https://developers.google.com/tech-writing/two)

Apply their guidance on audience, terminology, clear sentences, organization,
editing, illustrations, and useful sample code. In particular:

- Lead with the information readers need most.
- Prefer direct language, active voice, and specific verbs.
- Keep each paragraph focused on one topic.
- Use consistent, standard terminology. Explain unfamiliar terms and acronyms.
- Use headings, lists, and tables when they make information easier to find.
- Remove repetition and unnecessary words, not necessary explanation.
- Review examples and diagrams as carefully as prose.

Concise does not mean compressed. A short explanation in familiar language is
better than a shorter sentence packed with unexplained domain terms. Do not
imitate academic prose or invent terminology to make a description shorter.
Prefer ASCII prose; use mathematical notation when it improves clarity.

## Assume familiarity with the problem, not the theory

For public documentation and learner-facing guides, write for experienced
software developers who recognize the problem the component solves but may
not know its formal foundations. A niche use case does not imply expertise
in the theory behind its solution. Internal documentation has a different
audience, described in [Public contracts and private implementation
documentation](#public-contracts-and-private-implementation-documentation).

Assume ordinary programming knowledge and relevant everyday concepts. For
example, a type-system library can assume familiarity with types and generics
in languages such as Rust, C#, or TypeScript. It should not assume familiarity
with quantifiers, formal subtyping rules, or the reference papers.

For other components, choose an equivalent baseline from the reader's task.
State additional prerequisites when they are necessary. Do not require a
reader to learn an implementation technique merely to understand whether an
API is useful.

Introduce specialized concepts through their meaning and purpose before
relying on their formal names. Keep the standard name available so readers
can connect the explanation to code and further reading.

For example, introduce a polytype as a generic type whose parameters can be
replaced with supplied types or fresh variables. Then explain the supported
restriction on where parameters can be quantified and name it rank-1
polymorphism. Do not make the formal term the reader's entrance requirement.

## Give each documentation layer a job

| Location | Main question to answer |
| --- | --- |
| Crate or component introduction | Is this useful for my problem? |
| Crate `DETAILS.md` | How does the architecture work, and how does it relate to its references? |
| Public module introduction | Which capabilities here address my task? |
| Public API item documentation | How do I use this correctly, and what should I expect? |
| Conceptual guide or tutorial | What concepts do I need, and how do I accomplish a task? |
| Internal module introduction | What role does this module play, and where are its boundaries? |
| Private item documentation | What is this item's responsibility, and what must remain true when I change it? |
| Inline implementation comments | Why is this non-obvious step or special case necessary? |
| Implementation notes | What limitations, investigations, and unfinished work need attention? |
| `AGENTS.md` | Which rules and boundaries matter when changing this code? |

Public API documentation includes the crate and module introductions as well
as documentation for public types, traits, functions, methods, and other
items shown in generated Rustdoc. Keep it use-case focused, not a description
of the source code's control flow.

Crate introductions should identify the problems solved, supported inputs
and operations, important boundaries, and what callers must supply. They do
not need to teach the entire domain or list every item.

Public module introductions should describe the module's purpose and main
capabilities. Lead with its central concept, not supporting machinery.

Public item documentation should explain behavior, inputs, results, and
requirements. Include relevant limitations, errors, panics, and safety
requirements. Link to conceptual explanations rather than repeating a
tutorial on every item.

Conceptual guides can develop ideas gradually through concrete examples and
diagrams before introducing formal notation.

For `phay-typing`, the crate's `README.md` introduces capabilities,
configuration, a small example, and further reading. `DETAILS.md` explains the
architecture and major algorithm choices, maps reference sections to code,
and records significant differences from those references. Keep both
approachable and concise; link to papers and Rustdoc rather than reproducing
proofs, derivations, or exhaustive implementation walkthroughs. Unfinished work,
limitations, and useful ongoing investigations belong in
`IMPLEMENTATION.md`, not completed-work logs or test inventories.
Crate-level `AGENTS.md` files should provide navigation and actionable
maintenance guidance, not duplicate architecture explanations or the roadmap.

## Document the current state proportionally

Write documentation as if the current design had always been present, not as
a record of the changes that introduced it. Integrate features into the
relevant descriptions instead of appending support summaries or change-focused
sections. Development history belongs in source control, not capability docs.

Give analogous features comparable space and detail. For example, records
should not dominate an introduction that also covers pairs and functions merely
because records were added most recently. More coverage is justified by greater
importance to the component's purpose or genuinely greater complexity, not
recency. Do not pad other features' documentation to manufacture balance.
Keep specialized contracts and invariants at the appropriate documentation layer.

Review the resulting document as a whole, not just the added lines: would its
organization and emphasis make sense to someone who knows none of the change
history?

## Cite public sources

Cite papers and articles through authoritative public URLs or DOIs. Identify
the title, relevant section or definition, and version when it affects the
implementation. Annotated references should say what the source covers, which
parts the code uses, and where the implementation differs. Distinguish
background reading from implemented capabilities.

Local research copies are optional inputs, not repository dependencies or
documentation link targets. This applies to both human and AI-authored
documentation: do not cite workstation paths or assume a local reference
directory exists. Link to a shared bibliography when useful, but keep its
source links public. Before adding copies of third-party material to the
repository, establish permission to redistribute them.

## Public contracts and private implementation documentation

Both kinds of documentation must meet the same writing standards. Their
audience and purpose differ, not the requirements for clarity and correctness.

**Public documentation helps callers choose and use an API.** Explain
capabilities, inputs, results, requirements, and limitations. Include
implementation details only when callers need them to use the API correctly.

**Private documentation helps maintainers understand and safely change the
implementation.** Assume familiarity with the relevant domain, but not prior
knowledge of this code's representations, invariants, or design decisions.

Classify documentation by its audience, not just its Rust visibility spelling
or comment syntax. Publicly re-exported items need public-facing documentation,
even if defined in a private module. Private items and `pub(crate)` helpers
need maintenance-facing documentation.

For private items, explain what the code does, then document the details
needed to maintain it correctly:

- **Types and fields:** their responsibilities, what stored values mean, and
  relationships that must remain true.
- **Functions:** required inputs and state, results and state changes, and
  invariants they preserve.
- **Internal modules:** their role, boundaries, and relationships with other
  components.
- **Inline comments:** why a non-obvious step or special case is necessary,
  especially when an apparently simpler alternative would be incorrect.

Describe algorithms, formulas, and representation details when they aid
maintenance. Explain their significance rather than merely restating the
implementation. Avoid comments that narrate obvious statements.

Keep local contracts and correctness arguments beside the relevant code. Put
broader design rationale, comparisons with reference algorithms, and
explanations spanning several components in the component's design document
(`DETAILS.md` for `phay-typing`). Reserve implementation notes for limitations,
investigations, and unfinished work. Link rather than duplicate explanations.
A reference paper should support an explanation, not replace it.

For example, BDD atom-ordering requirements generally do not belong in the
public description of union, but they matter in private constructor and
operation documentation. This distinction applies to all components, not
just the type-system library.

Do not require a long docblock or example for every helper. A precise sentence
may be sufficient. Add a small example or counterexample when it makes an
invariant or failure mode easier to understand.

## Explain distinctions that affect usage

Use this test to decide whether public documentation needs more explanation:

> Would misunderstanding this change which API someone chooses, how they call
> it, or how they interpret the result?

If yes, explain the distinction where the reader needs it. If not, consider
moving it to a conceptual guide or implementation note, or omitting it.

For example, users of `phay-typing` need to distinguish:

- Checking a relationship under every assignment of type variables from
  finding substitutions that satisfy a relationship.
- Simultaneous substitution from repeatedly following replacements.
- Creating a generic type from supplying its type arguments.
- Stored-handle equality from equality of the represented sets of values.

These distinctions affect API choices and results. Binary decision diagram
(BDD) traversal order, memoization tables, and the stages of the underlying
algorithm usually do not belong in a public introduction.

Do not hide implementation consequences that callers must understand.
Termination conditions, context ownership, allocation, ordering guarantees,
and whether results are exhaustive can be part of the public contract.
Explain those consequences directly; an algorithm walkthrough is not a
substitute for stating the contract.

## Make examples demonstrate a task and its result

In public documentation, use the simplest example that still demonstrates a
representative capability. Avoid examples that succeed only through a trivial
special case when that hides the feature being explained.

- Show what the inputs represent and what result to expect.
- Use comments when the represented objects are not obvious from the code.
- Include contrasting outcomes when they clarify an important distinction.
- Keep setup minimal without hiding prerequisites. Public examples must use
  public APIs.
- Make Rustdoc examples compile. Execute their behavior when practical; a
  generic function that is only type-checked does not test its assertions.

For example, a subtype-checking example should identify the two type
expressions and whether the check returns `true` or `false`. The same rule
applies elsewhere: readers should see what problem the code solves, not just
which methods it calls.

Private examples can illustrate internal representations, invariants, or edge
cases rather than caller tasks. They may refer to private items. Keep runnable
Rust examples distinct from explanatory pseudocode and diagrams.

## Review for usefulness and correctness

Before completing documentation, check:

1. Does it answer the main question for its documentation layer?
2. Does public documentation explain a capability or caller-visible behavior
   rather than internal mechanics?
3. Do private docs explain details whose omission or misunderstanding could
   cause a future change to break correctness, performance, or an internal
   contract?
4. Are unfamiliar terms explained before they become necessary for the intended
   audience?
5. Are prerequisites, guarantees, and limitations accurate and explicit?
6. Do examples show the inputs' meaning and the expected result?
7. Could implementation details move out of public docs without making usage
   less clear? Do private docs keep local contracts beside the relevant code?
8. Are related documentation and code still consistent?
9. Does the complete document describe the current state with space and detail
   proportional to each feature's importance and complexity, rather than recency?

Documentation correctness is part of every change. Describe current behavior
and clearly identified planned work, not obsolete names or designs. Update
affected introductions, item documentation, guides, and implementation notes
together when their descriptions change.
