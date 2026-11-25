# phay

phay is a functional language with a set-theoretic structural type system.
General-purpose rewrite rules are also under consideration. Automatic
differentiation is the main intended use of those rules. It supports the
long-term goal of geometric operations on arbitrary 2D and 3D curves and
surfaces, leading to a BREP (boundary representation) kernel.

Geometry and CAD motivate the project, but do not define the language.
Language features must remain useful outside mathematics, geometry, and CAD.

## Workspace layout

- `crates/phay-compiler`: the compiler library interface, with revisioned
  in-memory sources, syntax trees and diagnostics, and package version information.
- `crates/phay-lsp`: a stdio language server that exposes compiler library
  information to editor clients.
- `crates/phay-syntax`: lossless tokenization, delimiter grouping with error
  recovery, type parsing (references, unions, intersections, definitions, tuples,
  records, function types, and singleton types for strings and numbers),
  standalone type annotations with optional identifier-only parameters, `def`/`let`
  declarations with expression initializers, primary expression parsing (literals,
  names with optional qualification and type arguments, grouping, tuples,
  records, blocks, and functions) with projection/call chains, unary negation,
  binary operators, binding patterns (names, wildcards, grouping, tuples, and records)
  in declarations and function parameters, source-location storage, and syntax
  diagnostics. Source files, expression blocks, module bodies, and ruleset
  bodies share statement lists. Axioms are keyword-only items.
- `crates/phay-typing`: generic representations and algorithms for
  set-theoretic types. It does not define phay's language-level types.
- `crates/phay-typing/DETAILS.md`: architecture, design rationale, and
  differences from the reference papers.
- `editors/vscode`: TypeScript extension that launches `phay-lsp` over stdio.
- `IMPLEMENTATION.md`: unfinished work, limitations, and investigations.
- Each crate has an `AGENTS.md` describing its contents and maintenance
  boundaries.

## Guidelines

- Follow [DOC-GUIDELINES.md](DOC-GUIDELINES.md) for documentation audience,
  scope, writing style, and review requirements.
- Put Rust unit tests and their support in colocated `tests.rs` child modules
  gated with `#[cfg(test)] mod tests;`. See the crate's test layout for
  [syntax](crates/phay-syntax/AGENTS.md#test-layout) or
  [typing](crates/phay-typing/AGENTS.md#test-layout).
- Use `mod.rs` for Rust module directories (for example,
  `constraints/mod.rs`), not a module-named file beside a directory of the
  same name. Leaf modules remain in module-named `.rs` files.
- Documentation correctness is part of every changeset. Before completing a
  change, re-read every affected conceptual guide, module rustdoc, item
  rustdoc, `AGENTS.md`, and implementation note; evaluate each description
  against the current code and update it in the same changeset when needed.
  Documentation drift is a defect, and a changeset is incomplete while any
  affected documentation is stale.
- Record design rationale and differences from the reference papers in
  the relevant crate's `DETAILS.md`; keep local invariants in Rustdoc and
  unfinished work in `IMPLEMENTATION.md`. Consult them before making
  design decisions.
- Describe only the current design and explicit planned work. Remove obsolete
  behavior, names, and alternatives when the design changes.
- `crates/phay-typing/README.md` and `DETAILS.md` introduce the crate and its
  design. Write them for an experienced software developer who has used type
  systems in languages such as Rust, C#, or TypeScript but may know no formal
  type theory or Boolean logic beyond ordinary program conditions. Introduce
  specialized concepts before using them, explain why they matter, and prefer
  concrete examples and direct prose over academic presentation.
- Write internal developer documentation concisely for readers familiar with
  the relevant domain. Do not imitate academic prose.
- Use standard terminology. Do not coin project-specific terms unless they
  name code objects.
- Prefer ASCII prose. Mathematical notation may use non-ASCII symbols when
  they improve clarity.
- Do not commit, rebase, amend, split, bookmark, push, or otherwise change
  source-control state without explicit user direction.
- From the workspace root, `cargo test`, `cargo fmt --check`, and
  `cargo clippy --all-targets` must pass.
