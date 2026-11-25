# phay-syntax

The phay language's tokenizer, delimiter grouper, and parsers for source files,
types, annotations, declarations, expressions, and binding patterns. Grouping
and parsing build lossless concrete syntax trees (CSTs), including malformed
input. Source files, expression blocks, module bodies, and ruleset bodies share
statement lists.

## Module map

The token, source, diagnostic, and CST modules are public. `Cst` and `group` are
re-exported at the crate root, alongside `lex`, `Lexed`, `parse_source_file`, `parse_type`,
`parse_type_definition`, `parse_type_annotation`, `parse_definition`,
`parse_let_binding`, `parse_expression`, `parse_pattern`, `MAX_TYPE_NESTING`, and
`MAX_EXPRESSION_NESTING` from the private lexer and parser modules.

Keep `lexer` and `parser` private and preserve the crate-root entry points.
Do not expose implementation modules to create documentation namespaces.

| Module | Responsibility |
| --- | --- |
| `src/token/mod.rs` | Token and delimiter definitions; static vocabulary and delimiter-pair tables. |
| `src/source/mod.rs` | Immutable source text, UTF-8 byte spans, and append-only CST ID allocation. |
| `src/cst/mod.rs` | Arena-backed node storage, grammar-node allocation, and read-only access. |
| `src/cst/group/mod.rs` | Iterative, bottom-up grouping and delimiter recovery. |
| `src/cst/leaves/mod.rs` | Lazy, source-ordered token-ID traversal for whole trees, subtrees, or single tokens. |
| `src/cst/tree/mod.rs` | Borrowed, streaming tree rendering with escaped token text and missing-closer annotations. |
| `src/diagnostic/mod.rs` | Lexical/grouping/grammar diagnostic data, short messages, and stable merging. |
| `src/lexer/mod.rs` | Hand-written scanning, source-preserving token boundaries, and `Lexed` storage. |
| `src/parser/mod.rs` | Public parse entry points and private cursor/list helpers. |
| `src/parser/blocks/mod.rs` | Context-neutral brace blocks, including the empty forms `{}` and `{;}`. |
| `src/parser/modules/mod.rs` | `mod` and `ruleset` items with an identifier and explicit block body. |
| `src/parser/patterns/mod.rs` | Pattern dispatch, names, wildcards, grouping, and tuple patterns. |
| `src/parser/patterns/records/mod.rs` | Record patterns with identifier fields, recursive subpatterns, and `..` markers. |
| `src/parser/statements/mod.rs` | Shared file and block lists, item dispatch, and terminators. |
| `src/parser/types/mod.rs` | Union/intersection/reference/tuple/literal rules, permissive definition operands, and local recovery. |
| `src/parser/types/annotations/mod.rs` | Optional type parameter prefixes followed by full types, with annotation-local recovery. |
| `src/parser/types/definitions/mod.rs` | Type-definition headers, optional bodies, and local recovery. |
| `src/parser/types/functions/mod.rs` | Tuple and shorthand function parameters, full return types, and local recovery. |
| `src/parser/types/parameters/mod.rs` | Identifier-only type parameter lists shared by type definitions and annotations. |
| `src/parser/types/records/mod.rs` | Record types with identifier properties, full property types, and `..` markers. |
| `src/parser/values/mod.rs` | Internal entry points for expressions and value declarations. |
| `src/parser/values/declarations/mod.rs` | Shared `def`/`let` headers with binding patterns, optional type annotations, expression initializers, and local recovery. |
| `src/parser/values/expressions/mod.rs` | Value brace disambiguation, primary/postfix expressions, and iterative operator recognition under the expression nesting budget. |
| `src/parser/values/expressions/functions/mod.rs` | Function parameters and expression bodies. |
| `src/parser/values/records/mod.rs` | Record expressions with identifier fields, full expressions, and recovery within each brace group. |
| `src/parser/grammar.rs` | Shared grammar events, recovery state, and iterative synchronization helpers. |
| `src/parser/build.rs` | Iterative grammar-node construction from balanced boundaries and completed-operand wrap events. |

## Maintenance boundaries

- Keep this crate specific to phay syntax. Do not add name resolution, type
  checking, semantic validation, or a dependency on `phay-typing`.
- Keep vocabulary tables outside the scanning implementation.
- Represent numbers as `Token::NumericLiteral`, with `NumericLiteral` retaining
  unsigned integer/decimal classification and exact spelling. Keep `-` and `/`
  separate from numeric tokens; recognize comment openers before slash.
  Types combine `["-"] (Decimal | Integer ["/" Integer])` under one numeric
  singleton node; values use operator nodes. Do not convert numbers or validate
  rational denominators.
- Add fixed token variants and spelling entries in `src/token/mod.rs`. Keep
  operators longest-first and keywords alphabetical; preserve table invariant
  tests and update the exhaustive test category match for new variants.
- Preserve exact source text, including trivia and malformed input. Every scan
  must advance across complete characters and emit a nonempty token span.
- Recognize comments before `/`, retain line endings outside line comments and
  unterminated strings, and track block-comment nesting iteratively.
- Keep delimiter matching out of the lexer. Unmatched and mismatched delimiters
  remain tokens without lexical errors; delimiters inside strings/comments stay
  inside those tokens, including during lexical recovery.
- Keep fixed pairs in `DELIMITERS`, with one pair per delimiter kind and distinct
  endpoints registered in `OPERATORS`. Derive spellings from that vocabulary;
  leave `<` and `>` out of automatic grouping.
- Keep `Lexed` diagnostics lexical-only. Emit delimiter errors during grouping,
  not scanning.
- Keep parser cursors within one root or group interior; nested groups are single
  items, and their closers are not visible as tokens in the enclosing scope.
- Preserve raw consumed and remaining child ranges when skipping trivia for
  recognition. Cursor helpers must not mutate tokens, spans, or CST diagnostics.
- List-item callbacks must advance on success. Argument lists reject empty
  interiors; parameter lists allow them. Both allow one trailing comma after an item.
- Keep parse errors focused on one expected token, item, or end of input,
  highlighting a group opener or a zero-width boundary as appropriate. Grammar
  entry points own reporting; grammar rules recover within their own boundaries. Do not repeat an
  end-of-input error at a token already explained by a missing path segment.
- Keep type-reference segments and operands within unions/intersections flat, with
  separate parsers for grammar rules. Intersections bind tighter than unions.
  Generic arguments, tuple and record interiors, definition bodies, and
  function returns recurse back into type parsing; leave name resolution and
  generic arity checks to later compiler stages.
- Parse every recognized parenthesis type group as a tuple, including singletons.
  Keep one original group child under each `Tuple` node, with full type elements
  inside the group. Empty tuples and trailing commas after elements are valid. Do not normalize
  singleton tuples away in the lossless CST. The standalone type-definition entry
  accepts only singleton wrappers around one definition, not multi-element tuples.
- Keep one original bracket group under each `GenericArguments` or
  `TypeParameters` node. The group owns its delimiters and recovery boundary.
  A bracket group is not a type or value atom, or an index operation.
- Parse `(Tuple | TypePath) "->" Type` as a function type only in type-atom
  positions. Retain the parameter `Tuple` or unsuffixed `TypeRef` under
  `FunctionType`; reference and definition-header suffixes remain tuples, not
  functions. Complete return types make arrows
  right-associative and consume following unions/intersections. Emit a function
  wrapper only when its real arrow occurs; preserve incomplete functions after
  recovery without synthesizing return types.
- Parse brace type groups as records. Keep one original brace group under each
  `Record` node, with `RecordProperty` nodes and real `..` tokens in source order.
  Property names are identifiers and values are full types. Preserve every marker
  and duplicate property; defer placement, multiplicity, and uniqueness checks.
- Accept string and numeric literal tokens in every type position under
  `StringLiteralType` and `NumericLiteralType` nodes. Preserve original token
  variants, spelling, and lexical diagnostics without decoding escapes, converting
  numbers, or interpreting singleton types. Literals have no suffix or recursive
  nesting cost. Numeric singleton nodes also retain separate minus/slash tokens
  and inter-token trivia; missing numbers retain committed signs/slashes.
  Record property names remain identifiers, not strings or numbers.
- Keep parameter declarations distinct from type arguments. Parameters accept
  single identifiers only, with an optional empty list and a trailing comma after
  a name. Do not resolve parameter references or reject duplicates in syntax.
- Keep annotation prefixes outside the type-atom grammar. `TypeAnnotation` wraps
  optional `TypeParameters` and one full `Type`, excluding any declaration colon.
  Share parameter recognition with definitions. Prefixes add no recursive
  depth; a missing `]` remains a grouping diagnostic.
- Parse string and numeric value literals under `Expression` and a distinct
  `StringLiteralExpression` or `NumericLiteralExpression` child. Keep singleton
  type nodes separate. Preserve original tokens, leading trivia, and lexical
  diagnostics without decoding or evaluation. Bare identifiers use
  `IdentifierExpression` without name resolution. Leave trailing trivia and
  enclosing punctuation unconsumed.
  Unsupported expression forms must produce diagnostics, not opaque expressions.
- Use `NamePathExpression` for names with `::` or explicit type arguments.
  Keep `NameSegment` children flat and reuse type-reference segment recognition
  and the type budget for bracketed arguments. Recover missing segments without
  consuming later suffixes, operators, or enclosing boundaries. Only names
  can use `::`; it is not a postfix operation.
- Preserve original groups under `ParenthesizedExpression` and `TupleExpression`.
  For primary parentheses, empty significant interiors
  or real direct commas indicate tuples; other interiors indicate grouping, even
  during recovery. `(x)` and `(x,)` must remain distinct value forms.
  Elements are full expressions and share group-local list recovery with types.
- In patterns, distinguish the identifier `_` as a wildcard without changing
  tokenization. Use the same parenthesis classification as value expressions:
  `(p)` groups, `(p,)` is a singleton tuple, and `()` is an empty tuple. Keep one
  original group under each pattern wrapper and recover only in its interior.
- In pattern position, parse braces as `RecordPattern` without applying the
  expression brace rules. Keep `RecordPatternField` nodes in the original
  brace group. Field names are identifiers and field values are full patterns.
  Keep each real `..` token directly under the original group as a list item,
  following record-type marker syntax without checking placement or multiplicity.
  Preserve direct commas, markers, and field starts (`name:` or a bare colon)
  during recovery even when skipping malformed angle text. Recovered fields
  must contain a real name or colon.
- In primary position, a bare identifier or parenthesis group followed by
  `->` starts a `FunctionExpression` before grouping or tuple classification.
  Keep the real arrow, a bare `FunctionParameter` or the original group under
  `FunctionParameters`, and a full body expression. Bare parameters are names
  or wildcards. Each parameter in the list accepts a pattern and an optional
  `TypeAnnotation` on the whole parameter. The body inherits the enclosing
  expression's boundaries for parsing and recovery.
  A missing body adds no node; skip over-depth bodies without entering groups.
- Keep record values distinct from record types: `RecordExpression` wraps its
  original brace group, containing `RecordField` nodes with identifier name
  tokens, real colons, and full expression values. A recovered field must retain
  a real name or colon; list commas stay in the brace group. Preserve duplicate
  fields without semantic checks. Empty records and one trailing comma are valid;
  shorthand, quoted/computed names, and `..` value markers are not supported.
  Recover at visible `name:` starts and bare colons without allowing a missing
  value or projection name to consume a later field. Keep these boundaries local
  to the current brace scope; nested groups use their own rules.
- For value braces, choose a record only for an empty significant interior or
  an opening `name:`. Decide without entering nested groups or backtracking
  after recovery. Module and ruleset bodies bypass this
  decision. The shared block parser accepts `{}` and `{;}` as empty blocks;
  both have no `StatementList`, and the marker belongs to the brace group.
- Share statement recognition between the file root and block interiors. Lists
  own their `type`, `def`, `let`, `mod`, `ruleset`, `axiom`, and expression
  items and optional semicolons. The `Axiom` node contains only the keyword and
  its leading trivia.
  Do not insert empty list or statement nodes. Standalone value terminators
  still belong to the root.
- Leave direct `;`, `axiom`, `def`, `let`, `mod`, and `ruleset` to the statement
  loop, even in malformed angle text. Bound declarations at these markers
  without rescanning the same suffix or treating nested groups as outer
  boundaries. Preserve a following `type` where it cannot continue the current
  item, but never cut off a type body, operand, or annotation that can consume it.
- Let a real `mod` or `ruleset` commit an item. Retain its body if its name is missing;
  leave visible later items to the containing list if the body is missing.
  Do not add these items to expression syntax or validate item placement.
- Keep postfix chains flat under `PostfixExpression`, with one primary followed
  by `ProjectionSuffix` and `CallSuffix` nodes in source order.
  Suffixes apply to the accumulated prefix, not a direct receiver child. Reserve
  one provisional chain event before the primary; activate it only for a suffix.
  Never shift prior events or recurse once per successive suffix.
- Keep unary/binary recognition iterative. Postfix binds above `^`, then unary
  `-`, `* / %`, `+ -`, comparisons, equality, `&&`, and `||`. Power associates
  right; other binary forms nest left, including comparison/equality chains.
  Wrap completed operand suffixes without shifting events, copying descendants,
  or adding synthetic operators/operands. Leave chain validity to later stages.
  Recover after a committed operator at the next operand start, treating angle
  tokens as comparison punctuation. Leave commas, closers, and later fields
  to their enclosing rules; retain skipped source under `Error`.
- Projection names are identifier tokens after a real dot. Optional type
  arguments belong directly to the projection suffix even without a call,
  and reuse the type argument rule and budget. Missing names retain an
  incomplete suffix and recover locally, preserving binary operators, later
  suffixes, and commas.
  Call suffixes retain their original group and full expression arguments,
  including empty lists and one trailing comma. Do not validate receiver
  support or call arity, or conflate multiple arguments with one tuple argument.
- Check `MAX_EXPRESSION_NESTING` before entering grouping, tuple, record,
  block (including module and ruleset bodies), call-argument, or
  function-parameter interiors, before entering pattern groups, and before
  parsing a function body.
  Restore its budget for following items, elements, and
  suffixes; flat chains themselves consume no
  depth, nor do operator chains. Keep the type budget separate; retain rejected
  groups atomically under `Error` without interior lookahead.
- Share `def` and `let` header syntax, but emit distinct `Definition` and
  `LetBinding` nodes. Both headers use binding patterns. Keep the colon outside
  `TypeAnnotation` and use the same expression rule as the standalone entry.
  Missing `=` may retain a supported
  initializer with a diagnostic; initializer recovery resumes at expression starts.
  Do not add these declarations to type atoms or enforce binding/recursion rules.
  Preserve ordinary greedy type-definition bodies in annotations; grouping the
  definition itself must leave a later `=` for the initializer.
- Allow one trailing comma in every list, including singleton wrappers in the
  standalone type-definition entry. Do not allow comma-only empty lists, repeated
  commas, or missing operands. A comma before a closer adds no element node.
- Allow one optional tuple after an entire reference path and one after a
  definition's optional parameters, before its optional `=` body. Retain the tuple
  as a direct child of `TypeRef` or `TypeDefinition`, not a path segment or body.
  Trivia does not prevent suffix attachment. Do not infer suffix semantics or arity.
- Preserve a visible parameter group, tuple suffix, `=`, `type`, `|`, or `&`
  while recovering a missing type-definition name. Parameter recovery only
  runs inside the bracket group and cannot consume those outer items.
- Accept definitions in every type position, with optional bodies everywhere.
  Explicit bodies consume a full following union; only an enclosing boundary
  ends them. Leave enum scoping and contextual declaration restrictions to later
  stages. Parameter declarations remain identifier-only, not type expressions.
- Grammar events use raw cursor positions, not source IDs or token indices.
  Start/finish output must be balanced, with consumed positions ordered within
  each scope.
  Operator Wrap events refer to an earlier raw start and the current consumed end,
  both in the active scope. Require a nonempty suffix aligned with completed
  direct children; never split an existing node.
  Group-entry/exit events explicitly switch scopes; unused provisional markers
  allocate no nodes. Emit union/intersection nodes only when their operator occurs.
  Preserve punctuation and trivia through original child ranges. Emit only
  nonempty nodes, and leave trivia before `[` outside argument/parameter-list nodes.
- Keep recovery synchronization local to path/list/infix punctuation and type
  starts. Enter parenthesis groups for tuples, bracket groups for generic
  lists, and brace groups for records. Keep skipped ranges as error nodes.
  Intersection recovery must leave union pipes to the enclosing union parser.
- Check `MAX_TYPE_NESTING` before entering an argument list,
  tuple or record interior, definition body, or function return type.
  All share one budget; restore it for following elements.
  Skip rejected lists/bodies iteratively and rejected groups atomically.
- Materialize events only after immutable cursors drop. Retain the existing root
  ID/span, replace its edges, and keep every old and new arena entry reachable
  exactly once. Group scopes replace only interior edges, preserving real
  delimiters, group IDs, spans, and completion metadata. Grammar nodes may be
  allocated after their enclosing group or root.
- Keep source text and allocated spans immutable. IDs are source-local indices,
  not stable identities across reparses; foreign IDs are not detected.
- Keep the first span-table entries aligned with the token vector. Node
  allocations append after token spans; do not reorder tokens while IDs are used.
- Keep CST fields private. Node arena index `i` must correspond to span-table ID
  `tokens.len() + i`. Preserve one root and an acyclic tree without shared children.
- Store child IDs, not recursively owned nodes. Group completion metadata must
  reference the last real closing-token child, not add another source occurrence.
- Keep tree debug output compact and node debug output shallow and ID-based.
- Keep expanded tree rendering in `Cst::tree`'s `Display` view, not ordinary
  `Debug`. Stream output iteratively with borrowed child iterators; auxiliary
  memory must follow depth, not sibling count. Escape source text, include all
  trivia and invalid input, and annotate missing closers without synthetic leaves.
- Keep leaf traversal iterative and lazy, using borrowed child iterators so
  auxiliary storage follows nesting depth rather than sibling count. Yield only
  real token IDs; reject out-of-range starting IDs and stay exhausted after `None`.
- Dropping a partially consumed leaf iterator must not traverse remaining nodes.
  Keep its debug output compact and independent of source text and tree expansion.
- Always return a CST from grouping, preserving lexical tokens, IDs, and errors.
  Finish intervening groups as incomplete when a closer matches an ancestor;
  keep stray closers as leaves and finish remaining groups at EOF. Do not infer
  intent from indentation or synthesize source tokens.
- Use explicit stacks and keep per-kind opener indices aligned with open frames.
  Avoid full-stack searches for each closer, including stray closers.
- Keep incomplete group spans ending at recovery or EOF and missing-closer
  diagnostics zero-width there, with related opener spans. Child spans must
  cover each node contiguously, including internal trivia; roots cover the
  complete source, and only empty roots have zero-width spans.
- Merge diagnostics by primary span start byte. Preserve each stream's order and
  prefer lexical, then grouping, then grammar errors on ties. Keep each stream
  nondecreasing so both merges stay linear; missing closers retain recovery order.
- Keep diagnostic byte ranges outside the syntax span table so errors do not
  consume token IDs. Preserve diagnostics when consuming `Lexed` into parts.
- Report a dangling string escape only as an unterminated string, and report an
  unterminated nested block comment once with its outermost opening delimiter.
- Keep structured error data and short messages separate from terminal/editor
  rendering. Escape control characters when displaying malformed input.
- Keep losslessness checks separate from token-classification assertions. Build
  generated expected streams from spelling recipes, not scanner output; bound
  input lengths and nesting, and retain truncation and deep-comment fixtures.
- Keep the bounded recursive grouping reference independent of the production
  frame stack and opener indices. Check generated balanced groups against source
  recipes, not groups inferred by the implementation being tested.
- Add longest-match lexer regressions when introducing overlapping operator
  spellings. Prefer `::` to `:`, keep `..` atomic before `.`, and preserve decimal
  points inside numeric tokens.
- Update the renderer's exhaustive token-label match when changing vocabulary;
  take spellings from source slices, not a second spelling table.
- Keep implemented capabilities distinct from planned work in documentation.

## Test layout

Put unit tests, including macro-generated tests, and their helpers, fixtures,
and generators in the `tests.rs` child module beside the implementation's
`mod.rs`. Gate the child with `#[cfg(test)] mod tests;` in `mod.rs`. Tests can
access private items through `super`; do not widen visibility for testing.
Shared parser test helpers live in `src/parser/tests.rs`. Reserve the crate's
top-level `tests/` directory for public-API integration tests and their support.
Keep runnable Rustdoc examples beside the APIs they document.

Proptest stores and replays regression seeds in `proptest-regressions/`,
mirroring test source paths below `src/` with a `.txt` extension. For example,
`src/parser/values/expressions/tests.rs` uses
`proptest-regressions/parser/values/expressions/tests.txt`. Move the corresponding
seed file when moving a property test module so replay continues to find it.

## Documentation ownership

Keep the README and crate introduction in `src/lib.rs` introductory: purpose,
capabilities, a small example, important limits, and links to detailed Rustdoc.
Put supported syntax and caller-visible behavior on the public entry points,
even when their definitions live in private modules. Rustdoc exposes those
items through their public re-exports; callers need not know the defining module.

Use these authoritative homes when consolidating or extending documentation:

| Topic | Public Rustdoc owner |
| --- | --- |
| Lexical rules, literal spellings, trivia, and lexical recovery | `lex` in `src/lexer/mod.rs`. |
| Tokenization-result ownership, access, and transfer | `Lexed` and its methods in `src/lexer/mod.rs`. |
| Token representations and fixed vocabulary | `Token`, `NumericLiteral`, `Delimiter`, and vocabulary constants in `src/token/mod.rs`. |
| Delimiter grouping and its recovery | `group` in `src/cst/group/mod.rs`. |
| Source files, modules, rulesets, axiom items, and shared statement lists | `parse_source_file` in `src/parser/mod.rs`. |
| Supported type forms, precedence, and grouping | `parse_type` in `src/parser/mod.rs`. |
| Type-definition syntax, shared identifier-only parameter lists, body association, and singleton wrappers | `parse_type_definition` in `src/parser/mod.rs`. |
| Optional parameter prefixes and annotation boundaries | `parse_type_annotation` in `src/parser/mod.rs`; link to shared type and parameter-list rules. |
| Supported expression syntax, recovery, and validation limits | `parse_expression` in `src/parser/mod.rs`. |
| Standalone pattern syntax and recovery | `parse_pattern` in `src/parser/mod.rs`. |
| `let` syntax and shared value-declaration header/recovery rules | `parse_let_binding` in `src/parser/mod.rs`. |
| `def` syntax and its distinct result kind | `parse_definition` in `src/parser/mod.rs`; link to shared declaration rules. |
| Shared recursive type-nesting limit | `MAX_TYPE_NESTING` in `src/parser/mod.rs`. |
| Shared expression, pattern, and block-body nesting limit | `MAX_EXPRESSION_NESTING` in `src/parser/mod.rs`. |
| Losslessness, tree structure, child shapes, and delimiter access | `Cst`, `CstNode`, `CstKind`, and their items in `src/cst/mod.rs`. |
| Leaf traversal and source reconstruction | `Cst::leaves` in `src/cst/mod.rs`; `Leaves` documents iterator-specific guarantees. |
| Tree inspection and output layout | `Cst::tree` in `src/cst/mod.rs`; `RenderedTree` links to it. |
| Source-local identities, UTF-8 spans, and source access | `Source`, `CstId`, `Span`, and their methods in `src/source/mod.rs`. |
| Error categories, locations, and message/presentation boundaries | `Diagnostic`, `DiagnosticKind`, and `ExpectedSyntax` in `src/diagnostic/mod.rs`. |
| Diagnostic availability and ordering in results | `Lexed::diagnostics` and `Cst::diagnostics` for their respective stages. |

Link to shared explanations rather than repeating complete rules or examples.
Keep the brief context needed to use each API correctly, including interactions
such as a type-definition annotation consuming an initializer's `=`.
Public module introductions should orient callers to capabilities and relevant
items, not duplicate the item-level reference. Private module comments and
private item Rustdoc remain maintenance-facing; keep implementation invariants
beside the code and cross-module architecture/design rationale in `DETAILS.md`.
Keep unfinished work and investigations in `IMPLEMENTATION.md`, not API guides.

## Documentation and verification

- [README.md](README.md): introductory scope, capabilities, example, and limits.
- [DETAILS.md](DETAILS.md): design rationale and component boundaries.
- [Implementation notes](../../IMPLEMENTATION.md): unfinished work.
- [Documentation guidelines](../../DOC-GUIDELINES.md): audience and style.

From the workspace root, run `cargo test`, `cargo fmt --check`, and
`cargo clippy --all-targets`. For documentation changes, also run
`RUSTDOCFLAGS='-D warnings' cargo doc --no-deps --document-private-items`.
