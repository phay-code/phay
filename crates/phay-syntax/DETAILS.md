# Syntax front-end design

`phay-syntax` separates token recognition, delimiter grouping, and grammar parsing
while preserving the original source. This guide explains the representations
and algorithm choices. Start with the [README](README.md) for a usage overview;
public entry-point Rustdoc describes supported syntax and API contracts. The
[implementation notes](../../IMPLEMENTATION.md) describe unfinished work.

## Stages and boundaries

`lex` turns UTF-8 source into a flat sequence of tokens and lexical errors.
`group` consumes that result and organizes parentheses, brackets, and braces into
a hierarchy. Tokens are its leaves; a group contains its delimiters and any
nested groups. The root contains the whole source. This is a concrete syntax
tree (CST): it retains source details rather than discarding them to represent
only a program's meaning.

For `(a [b])`, the root contains a parenthesis group, which contains the `a`
token, a space, and a bracket group, along with its own delimiter tokens. That
space is retained as *trivia*, the token category for whitespace and comments.
A lossless representation must retain trivia and malformed input too, so walking
the leaves can reconstruct the source exactly.

Locations use *spans*, UTF-8 byte ranges, and IDs for looking up those ranges.
Spans are stored separately from tokens and tree nodes.

No stage resolves names, checks types, or performs semantic validation.
The crate is independent of `phay-typing`; a later compiler crate will consume
both libraries. `parse_type`, `parse_type_definition`, and `parse_type_annotation`
group lexical output and recognize one type, type definition, or type annotation.
Supported forms include unions, intersections, tuple types,
record types, function types, and string and numeric singleton types.
`parse_expression` recognizes literals, names, grouping, tuples, records,
blocks, function expressions, postfix chains, unary negation, and binary
operators. `parse_definition` and `parse_let_binding` recognize `def` and `let`
value declarations with binding patterns, optional type annotations, and
expression initializers. `parse_pattern` recognizes one pattern in isolation.
`parse_source_file` recognizes lists of type definitions, value declarations,
in-source modules, rulesets, keyword-only axioms, and expressions. These
parsers add grammar nodes and recover locally.

Square bracket groups enclose type arguments in type names, value names, and
projections, or type parameter declarations in definitions and annotations.
Brackets do not form standalone types or values, or index into values.

Tokenization, grouping, and grammar parsing are hand-written and specific to
phay, rather than provided by a configurable parsing library.

## Token vocabulary

`token::Token` represents a token without its source location. Fixed symbols
and keywords have dedicated variants. Identifiers, literals, trivia, and invalid
input carry their original spelling as strings. Construction does not validate
spelling: a recognizable malformed literal or comment keeps its category.
Diagnostics report errors separately without discarding that text.

Numeric tokens use `Token::NumericLiteral(NumericLiteral)`. The inner enum
distinguishes unsigned `Integer(String)` and `Decimal(String)` spellings while
retaining their exact spelling. This groups numeric tokens without losing their
lexical classification or selecting machine numeric types. Tree rendering uses
the inner variant's name as the numeric token label.

`token::OPERATORS` and `token::KEYWORDS` hold spelling-to-token entries outside
the scanning implementation. Adding a fixed token requires an enum variant and
a table entry, not a change to scanning control flow. The operator table is
longest-first so the scanner takes the first match without sorting at runtime.
Keyword lookup follows scanning of a complete identifier and is case-sensitive.
The keywords are `axiom`, `def`, `let`, `mod`, `ruleset`, and `type`. Longer
names such as `axiomatic` and `ruleset_name` remain identifiers.

`->` is one `Arrow` token, not a minus followed by `>`. Two-character boolean,
equality, and comparison operators likewise take priority over their prefixes.

Path qualification uses a single `::` token, so whitespace or comments cannot
split the separator into a path operator. The operator table prefers `::` to the
single `:` token used in record properties. `..` is one token for record openness,
preferred over the single `.` used in projections. Numeric scanning retains a
decimal point inside its literal token. These tokens do not themselves parse
paths, projections, or records, or change automatic delimiter grouping.

## Scanning

The scanner advances through an immutable UTF-8 buffer one token at a time.
Each emitted token gets its own source span and ID. All movement respects
character boundaries, including when an unrecognized Unicode scalar (one Rust
`char`) becomes an invalid token. Tokens retain spellings, not decoded strings
or converted numeric values.

Comment openers take priority over `/`. Line comments exclude the terminating
CR or LF, leaving line endings to whitespace scanning. Block comments track
nesting with a depth counter, so nested comments do not consume call-stack space.
Whitespace runs and individual comments remain separate trivia tokens.

Numeric scanning starts at an ASCII digit and optionally consumes a dot followed
by another digit run. Minus signs and slashes are separate operator tokens,
regardless of surrounding trivia. Thus `1-2` is integer, minus, integer, and
`1/2.3` is integer, slash, decimal. Comment openers remain intact: `1//2` starts
a line comment after integer `1`, and `1/*2*/` retains a block comment.

This context-independent vocabulary lets type parsing combine tokens into signed
and rational singleton types while value parsing assigns subtraction, negation,
and division structure. It avoids making whitespace select a different numeric
construct. Neither scanning nor parsing converts values or checks denominators.

Token recognition is not validation of a larger construct. For example, `12e3`
becomes an integer and an identifier rather than an invalid number. Grammar
parsing must decide whether that sequence is meaningful in its context.

An escape consumes the following character as string content, preventing an
escaped quote from ending the token. Physical CR/LF line endings are the
exception: even after a backslash, they stop a broken string without being
consumed. This lets scanning resume on the next line. An unterminated block
comment instead retains all remaining text through the end of the source (EOF).

The scanner does not match delimiter tokens. Delimiter text inside strings and
comments stays in those tokens, including during lexical recovery. A broken
string can expose delimiters on the following line; an unterminated block
comment hides all remaining delimiter text from grouping.

## Diagnostics and recovery

`diagnostic::Diagnostic` stores a structured kind and a primary span, the main
source range to highlight. Unrecognized-character spans cover one complete
scalar, and unsupported-escape spans cover the backslash and following scalar
inside the string token. An unterminated string or comment uses an empty primary
span at a line ending or EOF, with its opening-delimiter span for a related
label. A nested block comment reports only once, referring to its outermost opener.

The scanner records errors in scan order and always retains malformed source.
Unsupported escapes do not end the string. A dangling backslash at a line ending
or EOF reports only the missing closing quote, avoiding a duplicate escape error
for the same omission. Earlier unsupported escapes remain separate errors.

Diagnostic spans are stored directly in the separate diagnostic vector, not
allocated in the syntax span table: they describe positions and subranges, not
syntax identities. Reporting errors therefore cannot disturb token or node IDs.

`Display` supplies a short message and escapes control characters. It does not
render source snippets, line/column positions, or terminal/editor annotations.
Those presentation concerns are separate from scanning and recovery.

The grouper emits unexpected-closing and missing-closing delimiter errors. Both
carry the delimiter kind; a missing closer also records its opening-token span.
The primary span covers a stray closer or marks a zero-width insertion point for
a missing closer. Diagnostics are ordered by primary span start byte, not the
related opener. At a shared position, lexical errors come first, and grouping
errors retain recovery order, innermost first when groups finish together.
Lexical error data and relative order are preserved; no errors are deduplicated.
Type parsing merges a third stream after grouping, with grammar errors following
both earlier stages on ties. Grammar errors retain their emission order too.

Scanning, grouping, and type parsing emit errors at nondecreasing primary positions.
`merge_diagnostics` combines these streams with a stable linear merge rather
than sorting the result. Consuming both vectors keeps diagnostic data intact
without allocating syntax IDs. When either stream is empty, the other vector
is reused.

## Source preservation

`source::Source` owns immutable source text and an append-only span table.
`Span` describes a UTF-8 byte range with its start included and its end excluded.
Allocation rejects reversed or out-of-bounds ranges and endpoints inside a
character. Empty spans are valid at character boundaries, including EOF.

Each allocation wraps the next table index in a `CstId`. Repeated or overlapping
spans get distinct IDs, allowing separate syntax nodes to cover the same text.
An ID contains no source identifier: a valid index from another source cannot
be detected. Repeated parsing does not preserve identity. Keeping spans outside
tokens and nodes also keeps them out of shallow tree debug output.

`Lexed` owns that source, a token vector, and lexical diagnostics. Tokens and
their spans cover the source without gaps. EOF is a position, not a synthetic
token, so empty input needs no token. Grouping moves these values into `Cst`
and appends node spans without changing original token IDs. Read-only access
prevents callers from invalidating those IDs by reordering tokens.

## CST storage

`cst::Cst` owns source, tokens, diagnostics, and a vector of nodes. This vector
is an arena: nodes refer to children by `CstId` instead of owning nested nodes.
Dropping a tree therefore does not recurse through its nesting. Tree debug output
shows the root ID and counts; node debug output shows kind and child IDs without
expanding descendants or spans.

`CstKind` distinguishes the root, delimiter groups, type and value declaration
grammar nodes, error regions, and expression and literal-value nodes.
The root covers all source text, including trivia and empty input. A group's
opening delimiter is its first child. A present closing delimiter is its last
child and is also referenced by completion metadata, not duplicated as a second
leaf. An absent closer is represented by `None` and contributes no synthetic
token or text.
Generic argument and type parameter nodes each wrap their original bracket
group. The group owns the delimiter accessors; preceding trivia stays with
the segment or enclosing definition or annotation.
Other grammar nodes expose their structure through source-ordered children.

Token IDs precede node IDs, so lookups can distinguish them by index range.
Private node fields and arena writes preserve one tree without shared children
or cycles. The precise index and span invariants are documented beside the
storage fields in `cst/mod.rs`.

## Group construction

`cst/group/mod.rs` makes one iterative pass with a stack of open groups. Each stack
entry, or frame, accumulates child IDs until its closer arrives. Completing a
group allocates its node and attaches the new ID to its parent. Children are
therefore allocated before parents, with the root last, even for empty input.

A closer matching an ancestor first finishes intervening frames without closing
tokens. These incomplete groups end at the closer's start, leaving the closer
only in the matching group's children. A closer matching no open group remains
a leaf in the current frame or root. EOF finishes all remaining frames as
incomplete, retaining trailing trivia. Each incomplete frame reports one missing
closer; each stray closer reports one unexpected closer. No synthetic leaf is
needed, so every real token remains reachable exactly once.

For `([)]`, the `)` completes the parenthesis group after finishing `[` as
incomplete. The final `]` has no open bracket group and stays a root leaf. Group
spans end after their real closer or at their recovery boundary; the root spans
the complete source. No source text is added to account for a missing closer.

`token::Delimiter` classifies the fixed pairs in `token::DELIMITERS`. Delimiter
spellings come from the operator vocabulary, not a second string table. `<` and
`>` are excluded because their role depends on grammar context.

`OpenGroups` tracks a separate stack of frame indices for each delimiter kind,
derived from `DELIMITERS`. Its last index identifies the nearest matching opener.
Without this index, repeated stray closers inside a deeply nested group could
repeatedly scan the entire open stack, causing quadratic work. The fixed number
of delimiter kinds makes index lookup bounded; each frame is pushed and popped
once, giving linear work and storage in the number of tokens and groups.

Recovery follows delimiter nesting only. It does not use indentation or infer
which opener the author intended to close. This keeps recovery deterministic
without depending on grammar or formatting conventions.

## Leaf traversal

`Cst::leaves(id)` creates a lazy, source-ordered iterator, `Leaves`, implemented
in `cst/leaves/mod.rs`. It borrows the tree and keeps one iterator over child IDs
per active nesting level. These iterators remember where to resume after a
nested group instead of copying all unvisited sibling IDs onto a stack.

A complete walk takes linear work in the visited nodes and tokens, with
auxiliary memory proportional to nesting depth. A token starting ID uses a
single pending leaf instead. Starting-ID checks happen before traversal;
descendant references rely on the private tree invariants.

Traversal neither clones tokens nor allocates source spans. Dropping a partially
consumed iterator drops only its stack, without walking the remaining tree or
recursively dropping nodes.

## Tree inspection

`Cst::tree(id)` returns a borrowed `RenderedTree` for formatting a whole tree,
subtree, or single token. It separates expanded inspection output from the compact
`Debug` implementations: callers explicitly choose when to expose source text.
Node kinds and token labels show structure, while quoted source slices preserve
spellings and escape control characters. Incomplete groups carry a missing-closer
annotation, not a synthetic token. This also applies to incomplete generic
argument and type parameter lists in a grammar-parsed CST.

The renderer in `cst/tree/mod.rs` streams directly to the formatter with a stack of
borrowed child iterators. It neither clones tokens nor allocates syntax IDs or an
intermediate output string. Traversal state follows nesting depth; formatting
work follows output size, including indentation. Deeply nested input can therefore
produce much more output than its source length despite bounded traversal state.

## Parser helpers

The private parser separates type syntax into `parser/types/`, value syntax into
`parser/values/`, and pattern syntax into `parser/patterns/`.
`parser/statements/` combines type and value rules for source files and blocks.
All use the same cursors, grammar events, and CST construction.
Value declarations and function parameters use the pattern and type-annotation
parsers. Value declarations use the expression parser for initializers.

Recognition in the private `parser` module reads a delimiter tree without
changing it. Its cursor stays within a root or group interior and treats nested
groups as single items. For example, the comma in `(A, B)` cannot accidentally become a
separator in an enclosing bracketed argument list. A complete group's closing token
is outside its cursor; an incomplete group ends at the recovery boundary.

Lookahead ignores trivia without moving the cursor. Consumption advances over
preceding trivia and one significant child, while raw consumed and remaining
child ranges retain every ID. This separates recognition from decisions about
where grammar nodes should attach whitespace and comments.

The group-list helper parses comma-separated items in a group's own cursor
and accepts one trailing comma. Argument lists require at least one type;
parameter lists may be empty. Successful item callbacks must advance.

Failures carry one expected token or item category and a source span. A group
error highlights its opener; a scope boundary uses an empty insertion span.
The helpers return errors without rollback, recovery, or changes to the CST's
lexical/grouping diagnostics. The grammar rules supply reporting and recovery
policies around these strict helpers.

## Expressions

`parse_expression(lexed)` uses the same grouping and event-construction pipeline
as type parsing. Its rule in `parser/values/expressions/mod.rs` combines
primary/postfix operands with unary negation and binary operators. The public
[`parse_expression` Rustdoc](src/parser/mod.rs) documents the supported grammar,
caller-visible tree shapes, and recovery behavior.

An `Expression` wraps one recognized form and any attached trivia. Literal and
bare identifier nodes keep one original token and consumed leading trivia.
Value nodes remain distinct from type nodes using the same tokens.
Numeric tokens already distinguish unsigned integers and decimals, so
expression nodes do not duplicate that classification. Recognition does not
decode strings, convert numbers, reduce rationals, or validate values.
Malformed string tokens keep their expression shape and lexical diagnostics.

Names with `::` or explicit type arguments use one `NamePathExpression` with
flat `NameSegment` children. Type references and value paths share segment and
argument recognition, while keeping distinct CST kinds. Argument lists enter
their original bracket group under the type nesting budget; the flat path
itself adds no depth. After `::`, recovery can resume at a later segment or
leave an operator, postfix suffix, or caller boundary untouched. Name
resolution and generic arity checks are outside parsing.

The expression parser keeps pending operators on a stack instead of recursing
through every prefix or right-hand operand. In an operand slot, a prefix minus
is pushed without reducing an earlier operator. After a postfix operand, an
incoming binary operator reduces pending operators that bind more tightly.
Equal precedence also triggers reduction unless the incoming operator is `^`.
This lets `-2^2` wrap the power and `2^-3` keep negation on the exponent.
Comparison and equality chains nest left without deciding their validity;
explicit grouping lets later stages distinguish `(a < b) < c` from `a < b < c`.

A reduction emits a `Wrap` event after the events for its operands. The start
and consumed end identify a suffix of source children in the same cursor scope.
The sink moves the completed direct children at that suffix into the operator
node; it does not shift prior events or visit operand descendants. Each operator
is pushed and popped once, and construction visits each moved child only at its
new parent. Long operator chains therefore take linear work even when their
CSTs are deep. They do not consume the expression group budget.

### Brace expressions

The expression parser chooses the grammar before entering a value brace group.
An empty interior or an opening `name:` selects a record; other interiors
select a block. The parser ignores trivia and examines only direct children,
so it neither enters nested groups to classify the outer braces nor
backtracks after an error. The lone `;` in `{;}` marks an empty block without
changing the meaning of `{}`.

Record expressions use `parser/values/records/mod.rs`, separately from record
types in `parser/types/records/mod.rs`. A `RecordExpression` retains its original
brace group, containing source-ordered `RecordField` nodes, punctuation,
trivia, and any errors.
Complete fields retain an identifier name token, a real colon, and a full
`Expression` value; commas belong to the brace group. Keeping names as tokens
distinguishes field labels from evaluated identifier expressions. Duplicate names
remain in source order without assigning them meaning. Types and values share
group/list infrastructure, but their field grammars and nesting budgets stay
separate. Record-type openness markers do not construct or spread record values.

Field recognition commits on a real name or colon, so recovery can retain
incomplete and nameless fields without synthetic tokens. Two significant direct
children, an identifier and `:`, identify a later field rather than a missing
value. Record values pass that boundary to expression recognition, including
operand and name recovery. An incomplete `f::`, `f.`, or `f +` cannot consume
the next field's label. The boundary applies only within the current brace scope;
nested groups use their own rules.

The context-neutral block parser in `parser/blocks/` accepts either an empty
interior or the lone `;` marker, and otherwise delegates to the shared statement
list parser. Module and ruleset items require an explicit block and skip record
disambiguation. Block delimiters stay in the original
group; only entering the group counts against the shared nesting budget.

### Statement lists

Files and blocks share an iterative loop that parses `type`, `def`, `let`, `mod`,
`ruleset`, `axiom`, and expression items, each with at most one optional
semicolon. Items, terminators, and recovery errors belong to one flat
`StatementList`; the root still owns
the terminator for a standalone value construct. Empty and trivia-only files
have no list. The `;` in `{;}` belongs directly to the brace group.

A temporary cursor end at the next direct `;`, `axiom`, `def`, `let`, `mod`, or
`ruleset` keeps declaration recovery from consuming that marker, even within
unbalanced angle text.
The list scans forward once for these boundaries and leaves fixed groups atomic.
`type` is not a hard declaration boundary: a type body, operand, or annotation
may consume it. Expression recovery at statement scope can leave `type` for
the next item. A malformed annotation can still consume its own initializer's
`=` before a statement boundary.

`mod` and `ruleset` share the named block parser. Missing names or bodies
produce focused expectations, and a visible body can survive a missing name.
Both bodies reuse the statement list without checking item placement.
The `Axiom` node retains only the keyword and leading trivia.

### Postfix operations and group representation

Postfix recognition loops after one primary, including a complete static name
path. A `::` cannot qualify the result of a postfix operation. The first suffix
activates a provisional `PostfixExpression` event reserved before that primary;
otherwise no chain node is allocated. Its children are the primary and `ProjectionSuffix`
and `CallSuffix` nodes in source order, with intervening trivia.
Each suffix operates on the accumulated prefix to its left, without storing that
receiver again under the suffix. This flat representation preserves operation
order without shifting events, duplicating source occurrences, or adding recursive
descent and CST depth per successive operation.
Call arguments recurse into the full expression rule, but the
operation's receiver is already represented by the accumulated prefix.

Projection suffixes retain a real dot, an identifier token, and optional type
arguments. `.field[T]` owns its `GenericArguments` child regardless of
whether a call follows. Projection arguments use the same bracket-group
rule and type budget as path arguments. Missing names recover at another
identifier, a later suffix, a binary operator, or list punctuation; the dot still
commits an incomplete suffix. Calls retain their original parenthesis group,
containing full expressions and local list recovery. A call may have no
arguments or one trailing comma after its last argument. Multiple arguments
remain distinct from one tuple argument. Receiver support and call arity are
semantic questions, not syntax restrictions.

Grouping, tuples, records, and blocks retain their original fixed group as the
sole child of `ParenthesizedExpression`, `TupleExpression`, `RecordExpression`,
or `Block`.
The wrapper and group have matching spans, with preceding trivia outside them.
Expressions, record fields, statement lists, punctuation, trivia, and recovery
errors stay inside the group. Call wrappers follow the same convention.
Unconsumed trailing trivia stays with the enclosing scope; recovery through EOF
can instead include it in an `Error` node.

Primary parentheses with an empty significant interior or a real direct comma
are tuples unless followed by `->`; other primary parentheses without an
arrow are grouping. Call parentheses are never
classified as either primary form. Unlike singleton tuple types, singleton tuple
values require a comma, so `(x)` and `(x,)` must stay distinct. The lossless CST
never normalizes either form away. Classification scans only direct original
children, so nested commas cannot change the outer kind, and recovery cannot
invent a tuple by retaining extra elements without a comma.

### Function expressions

At the start of a primary, a bare identifier or parenthesis group followed
by `->` commits to a function expression. Lookahead checks only the next
significant child in the current scope. This selects the parameter grammar
without scanning the group or retrying a failed grouping or tuple parse.
Parentheses in a call suffix still contain arguments, not parameters.

Inside `FunctionExpression`, the bare `FunctionParameter` or parenthesized
`FunctionParameters` precedes the real arrow and the body `Expression`.
Each parameter contains a pattern. A bare parameter has a name or wildcard
pattern; each parameter inside the list can have a full type annotation on the
whole pattern. `((x, y),) -> x` uses a tuple pattern for one parameter; the
outer parentheses delimit the parameter list and the inner parentheses
delimit the pattern. The list shares comma-list recovery and keeps its
original group. The body reuses the enclosing expression boundary. An incomplete
body leaves separators and later fields or statements for the caller. With a
real arrow already consumed, recovery can resume at the next expression
start, treating angles as operators. When the depth budget is exhausted,
the parser skips the body up to the same boundary without descending into
fixed groups. Parameter annotations use the separate type budget.

### Expression boundaries and recovery

The rule consumes a prefix, leaving punctuation and later input to its caller.
It fails without consumption or events unless a primary or unary minus starts at
the cursor. Empty or trivia-only input therefore produces no placeholder
node. Shared scope recovery reports `expected expression`, retains skipped text
under `Error`, and can resume at a later expression start. Additional significant
input after that expression produces an end-of-input error, not another expression
or declaration. Use the source-file entry point to parse successive items
without a surrounding block. Standalone value entry points allow one final
semicolon. Newlines remain trivia.
Recovery before an expression starts tracks angle nesting, so expression starts
inside skipped angle text cannot become resumption points. Once a real operator
commits, recovery instead treats angles as comparison punctuation. Thus `a < < b`
retains the second `<` under `Error` and resumes at `b`. A comma, closing
delimiter, or caller-supplied boundary stops operand recovery before the boundary.
The parser retains the operator token even if no operand can be recovered.

Grouping uses single-expression scope recovery; tuples, records, and calls
share the group-local comma-list recovery used by type groups.
Blocks use the shared statement list rather than the comma-list helper.
Expression and pattern groups, blocks, and function bodies share
`MAX_EXPRESSION_NESTING`, independently of the type budget. At 64 active levels,
the group helper retains the next group intact under `Error`, highlighting its
opener without entering or classifying its interior. Returning from an interior
restores its budget for following elements and suffixes. Postfix and operator
chains consume none. Groups skipped during recovery likewise remain intact.
This preserves group IDs, spans, delimiters, and completion metadata; parsed
groups replace only interior edges.
The same expression rule supplies value initializers. There is no fallback
accepting arbitrary input as an expression.

## Patterns

Declarations, function parameter lists, and `parse_pattern` use the same
pattern grammar. `_` is a `WildcardPattern`; every other identifier is a
`NamePattern`. This distinction applies only in pattern syntax, so the lexer
still emits an identifier for `_`.

Patterns share parenthesis classification with value expressions. An empty
significant interior or a direct comma selects `TuplePattern`; otherwise the
parser uses `ParenthesizedPattern`. Thus `(p,)` matches the shape of a
singleton tuple, while `(p)` groups one pattern. Commas inside nested groups
do not affect the outer classification.

Both wrappers keep the original parenthesis group as their sole child. A brace
group in pattern position is a `RecordPattern`, regardless of its contents.
The wrapper keeps the original group with `RecordPatternField` nodes for
`name: pattern` entries. Each field accepts a full pattern, so tuples can
contain records and vice versa. Empty records and one trailing comma are valid.

As in record types, `..` is a comma-separated item, not a field modifier or
list terminator. It allows unlisted fields without binding them. The group
retains each marker token directly, in source order with the fields. Semantic
analysis handles marker placement, multiplicity, and field uniqueness.

Grouping uses single-construct recovery; tuples and records use group-local
comma-list recovery. A missing tuple element adds no node. A record field
can remain incomplete if it has a real name or colon. Direct commas, `..`,
and field starts (`name:` or a bare colon) stay available during recovery,
even inside malformed angle text. Lookahead does not enter nested groups.
The parser does not resolve or validate bindings.

## Value declaration headers

`parse_definition` recognizes `def` declarations, while `parse_let_binding`
recognizes `let` bindings:

```text
Definition = "def" Pattern [ ":" TypeAnnotation ] "=" Expression
LetBinding = "let" Pattern [ ":" TypeAnnotation ] "=" Expression
```

Both use `parser/values/declarations/mod.rs`; only the leading keyword and
resulting CST kind differ. A declaration retains its keyword, pattern, optional
`TypeAnnotation`, real colon and equals tokens, and an `Expression`, with trivia
in source order. The annotation excludes the colon. The initializer includes
consumed leading trivia but ends with its recognized expression. For valid input,
trailing trivia stays outside the declaration; recovery can include it in skipped
source. The containing statement list or standalone entry point consumes the
optional terminator outside the declaration node. The standalone entry points
reject any additional significant input.

The header adds no recursive type depth. Its annotation delegates to the
existing full-type rule, including type definitions with greedy bodies.
Thus `def x: type Alias = value` consumes `= value` as the annotation definition's
body and leaves no initializer. Group the definition itself:
`def x: (type Alias) = 42` or `def x: (type Alias = A) = 42`.
An ungrouped body also works when a separate initializer marker follows:
`def x: type Alias = A = 42`. These rules apply to `let` as well.

A leading keyword commits recognition, even with no remaining header. Pattern
recovery synchronizes at a pattern start, `:`, or `=`, preserving the two markers
even inside skipped unbalanced angle text. A missing annotation resumes at an
annotation start or `=`. Once an annotation starts, its existing type recovery
rules apply. Missing `=` is diagnosed without discarding a possible expression.
Initializer recovery retains skipped input under `Error` and resumes at an
expression start. Repeated expectations at one boundary are suppressed; missing
fields create no empty nodes.

Keeping these headers syntactically identical separates recognition from binding
policy. Static resolution, lexical visibility, recursion, and polymorphism
restrictions belong to later compiler stages. In particular, parsing accepts
type parameters on `let` annotations without implementing let-polymorphism.

## Types, type definitions, and type annotations

`parse_type(lexed)` groups input and recognizes these rules:

```text
Type             = Union
Union            = Intersection { "|" Intersection }
Intersection     = TypeAtom { "&" TypeAtom }
TypeAtom         = TypeRef | TypeDefinition | Tuple | FunctionType | Record
                 | StringLiteral | NumericSingleton
NumericSingleton = [ "-" ] ( Decimal | Integer [ "/" Integer ] )
Tuple            = "(" [ Type { "," Type } [ "," ] ] ")"
FunctionType     = ( Tuple | TypePath ) "->" Type
Record           = "{" [ RecordItem { "," RecordItem } [ "," ] ] "}"
RecordItem       = Property | ".."
Property         = Identifier ":" Type
TypeRef          = TypePath [ Tuple ]
TypePath         = TypeSegment { "::" TypeSegment }
TypeSegment      = Identifier [ GenericArguments ]
GenericArguments = "[" Type { "," Type } [ "," ] "]"
```

For example, `module::Outer[A, B[C]]::Inner[D]` has three path segments, and each
segment can supply its own generic arguments. Argument lists must be nonempty
and may end with one trailing comma. This grammar recognizes spelling and structure only;
it does not resolve names or decide how many arguments a named type accepts.

Tuples contain full types: `(Foo, type Bar[A], Baz | Qux)` has three elements.
They may be empty (`()`) or end with one trailing comma. Singletons `(Foo)` and
`(Foo,)` denote the same type as `Foo`, so singleton tuples also express grouping. The syntax
parser retains all tuple nodes, including singletons; semantic normalization
belongs to later stages.

Function types use a tuple as their parameter list: `() -> R`, `(A) -> B`, or
`(A, B,) -> C`. A single parameter may omit parentheses if it is an unsuffixed
type path, as in `A -> B` or `Core::Box[T] -> T`. A return is a complete `Type`,
so `A -> B | C & D` includes the
union and intersection in its return. This also makes arrows right-associative:
`(A) -> (B) -> C` means `(A) -> ((B) -> C)`. To combine the whole function type
with another operand, group it: `((A) -> B) | C`. In `X | (A) -> B | C`, the
outer union contains `X` and a function type whose return is `B | C`.
An arrow belongs to the atom that precedes it, so `A | B -> C` is the union of
`A` and `B -> C`. Write `(A | B) -> C` to take a union parameter. A reference's
tuple suffix and a definition's header tuple remain distinct from function
parameters, so `Foo(A) -> B` and `type Foo(A) -> B` are invalid. Wrap a
suffixed reference to use it as a parameter: `(Foo(A)) -> B`. Tuple elements
and returns use the full type grammar, including nested function types and
type definitions.

Record properties use the full type grammar: `{ foo: A | B, bar: type C }`.
They may be empty or contain `..` markers, with optional trailing commas.
`{}` is closed and `{ .. }` requests openness, but the syntax parser imposes no
placement or multiplicity restriction on markers. It accepts
`{ foo: A, .., bar: B, .., }` and retains duplicate property names for later
semantic checks. Property names must be identifiers, not strings or expressions.

String and numeric literals denote singleton types, each containing exactly one
value. For example, `"open" | "closed"` and `42 | -1.5 | -1/2` are unions of
singleton types. Literals use the same atom precedence and type positions as
references, so `Box["tag", 42]` and `{ kind: "circle", scale: -1/2 }` need no
context-specific rules. Literals have no path, generic-argument, or tuple suffix.

A reference may end in one tuple after its entire path, as in `Corge(Quxx, Foo)`
or `module::Outer[A]::Inner[B](C, type D)`. The tuple is not part of a path
segment, so no further `::` or generic arguments follow it. Trivia before a
suffix does not stop attachment: `Foo (Bar)` is one reference with a tuple, not
two tuple elements with a missing comma. These are syntax rules only; the parser
does not assign meaning or check arity for the suffix.

`parse_type_definition(lexed)` recognizes one `DefinitionInput`, using the same
`Type` rule for an explicit body:

```text
TypeDefinition = "type" Identifier [ TypeParameters ] [ Tuple ] [ "=" Type ]
TypeParameters = "[" [ Identifier { "," Identifier } [ "," ] ] "]"
DefinitionInput = TypeDefinition | "(" DefinitionInput [ "," ] ")"
```

For example, `type Pair[A, B] = Tuple[A, B]` declares two parameter names;
`type Unit[] = Core::Unit` declares none. An absent list and an explicitly empty
list are both valid and remain distinct in the CST. Parameters contain single
identifiers, not qualified names or nested types; a trailing comma is allowed
after a name.
Parameter declarations have their own `TypeParameters` node kind, distinct from
the body's `GenericArguments`. Their binding and semantic "forall" interpretation,
duplicate-name checks, and resolution of body references belong to later compiler
stages. Syntax parsing preserves declarations without performing those checks.

An optional tuple follows the parameters, before any `=` body. It uses the same
tuple rule as standalone and reference-suffix tuples, so its elements are full
types, including nested definitions: `type Foo[A, B](Bar, type Baz)`. It can be
empty and is independent of the optional body, as in `type Baz(Qux) = Corge`.
Bodies are optional in all positions, including the standalone definition entry
point, which accepts `DefinitionInput`. The type parser accepts definitions as
operands everywhere, including generic arguments. Thus `type boolean = type true
| type false` is parsed without adding syntax restrictions for enum variants or
declarations in inappropriate contexts; those checks and scoping are deferred.

Every comma-separated list allows one trailing comma after an element. A closer
after that comma ends the list, so this adds no ambiguity or empty element:
`Foo[A,]` and `(A,)` each contain one item, while `Foo[,]` and `(,)` are errors.
Repeated commas and missing infix operands remain errors. Standalone definition
wrappers follow the same singleton rule, accepting `(type Foo,)` but not a tuple
of multiple definitions. Commas and any following trivia remain in the CST.

Unions and intersections keep operands as siblings, not binary operator trees.
Their `Union` and `Intersection` CST kinds are emitted only when the corresponding
operator occurs. Intersections bind more tightly than unions: `A | B & C` means
`A | (B & C)`. This matches TypeScript's `parseUnionTypeOrHigher`, which calls
`parseIntersectionTypeOrHigher` for each operand (see the
[TypeScript 5.9.3 compiler](https://unpkg.com/typescript@5.9.3/lib/typescript.js)).
Singleton tuples can override that precedence: `(A | B) & C`.

A definition's explicit body is a complete `Type`, so `A | type B = C | D` has
two outer operands: `A` and a
definition whose body is `C | D`. Parentheses change the association:
`A | (type B = C) | D` has three outer operands. Fixed-group interiors get their
own cursors, so commas, pipes, or definitions inside them cannot leak into an
enclosing list or union. The standalone definition entry point permits wrappers
around one definition, not a union or intersection of definitions.
Those wrappers are singleton tuples, with the same `Tuple` CST kind used by the
type parser. Multi-element tuples require the type entry point. A comma ends a
definition body within a tuple: `(type A = B | C, D)` has two elements, with
`B | C` as the first element's body.
An explicit body also remains greedy inside an intersection: `A & type B = C | D`
means `A & (type B = (C | D))`.

`parse_type_annotation(lexed)` recognizes a separate rule:

```text
TypeAnnotation = [ TypeParameters ] Type
```

An annotation excludes the declaration's preceding `:` and wraps a full type,
not just a reference. `[T] (T) -> T`, `[] A | B`, and an unprefixed `Int` are
valid. `TypeAnnotation` retains optional `TypeParameters` and a `Type` child,
with original trivia and any recovery errors. Its prefix is not a type atom:
`parse_type` does not accept `[T] (T) -> T`. This separates annotation parameter
declarations from ordinary nested types without imposing semantic restrictions
on polymorphism. Parameter constraints are not supported; duplicate-name checks
and parameter binding belong to later stages.

The core type rules live in `parser/types/mod.rs`. Record and function types
have separate parsers in `parser/types/records/` and `parser/types/functions/`.
Type definitions and type annotations share the identifier-only type parameter
parser in `parser/types/parameters/`. The type-reference, union, and
intersection parsers loop over siblings rather than building binary trees.
Type arguments, tuple element types, record property types,
type-definition bodies, and function return types call back into the type
parser. Generic lists, tuples, and records use separate cursor scopes.
Type rules consume one prefix within a cursor's scope. Standalone entry points
diagnose extra significant input after their construct and retain it in an
error node. Seeing `::` or an argument bracket group commits to completing that
construct, rather than accepting the prefix before it when the remaining
construct is malformed.

String rules wrap one original token in `StringLiteralType`; numeric singleton
rules retain an optional minus, an unsigned number, and an optional slash/integer
denominator under `NumericLiteralType`. Leading and inter-token trivia stay
inside the node. Explicit grammar nodes distinguish type use without changing
token identities or storing decoded values. Numeric tokens retain their `Integer`
or `Decimal` variant and original zeros; `1`, `01`, `1.0`, and `1/1` remain distinct
syntax. Trivia may separate every singleton component. A real minus or slash
commits the singleton even when its required number is missing. Even `1/0` is
accepted without a denominator check. Lexically malformed strings retain their
literal-type shape and existing diagnostics; recognition does not validate spelling
again.
Literal decoding, numeric conversion, and singleton-type interpretation belong
to later stages.

Shared support in `parser/grammar.rs` records start and finish events at raw
cursor positions, plus explicit group-entry and group-exit events. Positions are
ordered within each scope, not across different group interiors. These events
describe grammar ranges without allocating source IDs or changing the delimiter
tree. Ranges refer to original children, so punctuation and trivia
remain available for CST construction. A flat event vector also avoids recursive
ownership of parser output. After the cursor drops, `parser/build.rs` consumes
the events with an explicit stack. Each gap between boundaries supplies raw
children to exactly one node; completed grammar children attach by ID. Group
events push a scope with its own raw children and grammar frames. On exit, its
original opener, parsed interior, remaining trivia, and real closer replace the
original group's child edges without changing its identity, span, or completion
metadata. The sink appends grammar nodes and spans together and replaces the
original root's child edges.

Each recognized tuple or record adds a `Tuple` or `Record` wrapper whose sole
child is the original fixed group. Its span matches
the group's span, leaving preceding trivia outside the wrapper. Elements live
inside that group alongside commas and trivia.
Keeping the group under a wrapper preserves its identity and structural kind
instead of reclassifying or duplicating it; all group sizes therefore follow one
representation and parsing path.
Record interiors contain `RecordProperty` nodes and real `..` tokens in source
order, not a map or an open/closed flag. This preserves duplicate names and every
marker occurrence without performing semantic validation. Tuple and
record lists share the group-local comma-list recovery helper; their individual
grammar rules still recognize their own items.
Empty tuple and record interiors create no element nodes; their real
delimiter tokens keep the wrapper and group nonempty as CST nodes. A suffix is
a direct `Tuple` child of its `TypeRef` or `TypeDefinition`, separate from reference segments, parameter
declarations, and the definition's optional body. Keeping an explicit empty
suffix distinct from an absent one leaves interpretation to later stages.

For a tuple or reference atom, recognition reserves a placeholder event before
parsing it. A following `->` turns it into a `FunctionType` start event unless
the reference has a tuple suffix. Otherwise it allocates no node. This avoids
backtracking or moving events. A `FunctionType` retains the parameter `Tuple`
or `TypeRef`, the real arrow, and the return `Type` as children, with trivia.
Tuple parameters keep their original group, span, and delimiters; shorthand
parameters are references, not synthesized tuples.

The root ID and all previously allocated spans stay valid, with no detached arena
nodes or duplicated token occurrences. Grammar nodes can be allocated after the
root or enclosing group, unlike grouping's child-before-parent allocation order.
Union and intersection rules share an infix-chain helper. Each reserves a
provisional event before its first operand and activates it only if its operator
follows. Otherwise the sink ignores the marker.
This avoids moving previously emitted events or allocating redundant singleton
union or intersection nodes.

Start/finish events and scope switches remain balanced during recovery; operator
wrap events consume completed suffixes within the same scope. Leading trivia
enters the range of the construct that consumes it, and trailing trivia stays
with the cursor unless subsequent punctuation or recovery consumes it. Argument-
and parameter-list events begin at the bracket group, leaving preceding trivia
outside the list.
Empty placeholder nodes are never emitted; a missing segment, argument, or closer
is represented by a diagnostic, not synthesized syntax.

### Recovery and depth limits

Rules report one expected token or item category at a time. Path recovery resumes
at an identifier or `::`, leaving a following `type` item or enclosing `|`, `&`,
or comma for its caller.
Intersection recovery leaves union pipes for the union rule. Both infix rules
leave list punctuation and group boundaries for their owners. Tuple
recovery resumes at a type start or comma, with each group's closer outside its
cursor. Argument recovery resumes at a type start or comma inside the bracket
group. A missing comma can therefore retain the next argument. Skipped fixed
groups stay atomic, so their commas cannot become outer synchronization
points. Skipped ranges become `Error`
nodes. Initial recognition errors change no events, while committed constructs
complete their events after local recovery. The root suppresses an extra
end-of-input error at a token already explained by a missing path segment.

An arrow commits a tuple or unsuffixed reference atom to a function type even
when its return type is missing. Path recovery leaves a visible arrow for the
function type parser.
Return recovery resumes at a type start or comma without consuming an
enclosing list separator or closer. Over-depth returns are retained iteratively,
including their infix operators, rather than recursively recognized. If the
parameter tuple already exceeded the depth limit, its return is skipped without
a second diagnostic for that rejected function type.

Record-property recovery preserves commas, markers, and a visible next
`name :` property when a type is missing. This two-item lookahead stays inside
the current brace scope. A bare colon can resume a property with a missing name,
retaining its value; it still produces a syntax diagnostic.

When recovering a missing definition name, leave a bracket group, tuple
suffix, `=`, `type`, `|`, or `&` in the current scope for its owner. Parameter
recognition loops over identifiers and never invokes the type parser, so it
does not consume the recursive type budget. If `]` is missing, grouping
reports it and determines where the incomplete list ends; the parser does not
move syntax back out of that group.

A leading bracket group commits to an annotation. Missing types produce
diagnostics, not empty nodes. Recovery before the annotation's type starts
leaves `=` and commas for enclosing syntax. Once a type starts, ordinary type-local
recovery applies. Type-definition parsing still consumes a visible `=`
as its body marker; grouping the definition itself, as in `[T] (type Alias)`,
leaves a subsequent `=` outside the annotation.

Recursive recognition is bounded by `MAX_TYPE_NESTING` (64 active constructs).
Argument lists, tuple and record interiors, definition bodies, and function
returns share this budget;
flat unions and intersections, paths, literal types, parameter declarations, and
annotation wrappers do not consume it. Rejected lists and bodies are skipped
iteratively, while rejected fixed groups stay atomic under an error node. The
budget is restored for following operands and arguments. CST construction, leaf traversal,
rendering, and destruction remain iterative regardless of rejected input depth.

Focused grammar errors use the next token's span, only a fixed group's opener,
or a zero-width scope boundary. Nesting-limit errors highlight the rejected `[`,
tuple or record opener, or first body/return item.
Monotone consumption keeps grammar diagnostics ordered, allowing a stable linear
merge with existing lexical/grouping errors without sorting or deduplication.
