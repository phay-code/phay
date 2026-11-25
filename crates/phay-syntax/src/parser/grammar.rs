//! Flat grammar events and recovery support shared by individual grammar rules.
//!
//! Recognition only borrows the grouped CST. Events identify raw child ranges;
//! the sink allocates nodes later, after every cursor has dropped.

use super::{Cursor, Expected, MAX_EXPRESSION_NESTING, MAX_TYPE_NESTING, ParseError, parse_scope};
use crate::cst::CstKind;
use crate::diagnostic::{Diagnostic, DiagnosticKind};
use crate::token::{Delimiter, Token};

/// Recognized grammar categories mapped to CST kinds by the sink. References
/// keep their segments as siblings, not a binary path tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum GrammarKind {
    /// One `def` declaration, possibly incomplete after recovery.
    Definition,
    /// One `let` binding, possibly incomplete after recovery.
    LetBinding,
    /// One expression wrapping its recognized form.
    Expression,
    /// A real minus and its operand, possibly incomplete.
    UnaryExpression,
    /// Two operands and a real infix operator, possibly incomplete.
    BinaryExpression,
    /// One original string token used as a value expression, with leading trivia.
    StringLiteralExpression,
    /// One original numeric token used as a value expression, with leading trivia.
    NumericLiteralExpression,
    /// One identifier token used as a value, without resolving its name.
    IdentifierExpression,
    /// A value name with a `::` separator or explicit type arguments.
    NamePathExpression,
    /// An identifier in a value name path, with optional type arguments.
    NameSegment,
    /// Grouping around one expression, retaining its original parenthesis group.
    ParenthesizedExpression,
    /// A tuple value around its original parenthesis group, including empty tuples.
    TupleExpression,
    /// Function parameters, a real arrow, and an expression body.
    FunctionExpression,
    /// A parenthesized list of function parameters.
    FunctionParameters,
    /// A pattern with an optional type annotation.
    FunctionParameter,
    /// An identifier other than `_` in pattern position.
    NamePattern,
    /// The identifier `_` in pattern position.
    WildcardPattern,
    /// One pattern inside its original parenthesis group.
    ParenthesizedPattern,
    /// Tuple patterns inside their original parenthesis group.
    TuplePattern,
    /// A record pattern around its original brace group, with fields and `..` items.
    RecordPattern,
    /// An identifier field name, colon, and pattern, possibly incomplete.
    RecordPatternField,
    /// A record value around its original brace group.
    RecordExpression,
    /// A block around its original brace group.
    Block,
    /// A nonempty range of statements, terminators, and recovery errors.
    StatementList,
    /// One `mod` declaration, possibly incomplete after recovery.
    Module,
    /// One named `ruleset` with a block, possibly incomplete after recovery.
    Ruleset,
    /// The keyword-only `axiom` stub.
    Axiom,
    /// An identifier field name, colon, and full expression value, possibly
    /// incomplete after recovery.
    RecordField,
    /// A flat primary followed by source-ordered postfix operations.
    PostfixExpression,
    /// A real dot, identifier field name, and optional type arguments.
    ProjectionSuffix,
    /// Call arguments inside one original parenthesis group, possibly empty.
    CallSuffix,
    /// One `type` declaration, possibly incomplete after recovery.
    TypeDefinition,
    /// An optional parameter prefix followed by a full type, possibly incomplete.
    TypeAnnotation,
    /// Identifier-only parameter declarations; an empty list is valid.
    TypeParameters,
    /// A type expression containing an atom or infix form.
    Type,
    /// One original string literal token used as a singleton type, with leading trivia.
    StringLiteralType,
    /// A signed integer/decimal or rational singleton, retaining original tokens.
    NumericLiteralType,
    /// A tuple around one original parenthesis group, including empty/singleton tuples.
    Tuple,
    /// A parameter tuple or name path, real arrow, and full return type.
    FunctionType,
    /// A record around its original brace group.
    Record,
    /// A property name, colon, and full type, possibly incomplete after recovery.
    RecordProperty,
    /// Two or more union operands, retained as a flat sequence with real pipes.
    Union,
    /// Two or more intersection operands, retained as flat siblings with real `&`.
    Intersection,
    /// A nonempty flat sequence of qualified segments.
    TypeRef,
    /// An identifier with optional generic arguments.
    TypeSegment,
    /// A square-bracketed type list, possibly incomplete after recovery.
    GenericArguments,
    /// A nonempty skipped source range, including intact fixed groups.
    Error,
}

/// Per-parse diagnostics and active nesting. Types have their own budget;
/// expression and pattern groups, blocks, and function bodies share another.
/// Monotone cursor movement keeps primary error positions nondecreasing,
/// including on recovery.
#[derive(Default)]
pub(super) struct Recovery {
    /// Emission-ordered errors, with innermost-first missing closers at shared EOF.
    pub(super) diagnostics: Vec<Diagnostic>,
    /// Active generic argument lists, type tuple and record interiors,
    /// definition bodies, and function returns.
    pub(super) depth: usize,
    /// Active expression and pattern group interiors, explicit blocks, and function bodies.
    pub(super) expression_depth: usize,
}

impl Recovery {
    /// Records a focused expectation at the current monotonically advancing cursor.
    pub(super) fn report(&mut self, error: ParseError) {
        self.diagnostics.push(error.into());
    }

    /// Avoids explaining one boundary repeatedly while recovering a declaration
    /// header or annotation, or finishing an entry point. Nested missing closers
    /// use `report` instead: they represent distinct omissions even at the same position.
    pub(super) fn report_once(&mut self, error: ParseError) {
        if self
            .diagnostics
            .last()
            .is_none_or(|diagnostic| diagnostic.span != error.span)
        {
            self.report(error);
        }
    }
}

/// A grammar boundary at a raw cursor position, never a token index or source ID.
/// Balanced start/finish boundaries and completed-operand wraps cover half-open
/// ranges of original children, retaining punctuation and trivia.
/// Consumed positions are ordered within each scope; wrap starts refer backward.
/// `GroupStart` and `GroupEnd` switch scopes; positions always refer to the
/// original children of the current scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Event {
    /// An unused provisional node marker. It allocates no syntax identity.
    Placeholder,
    /// Begins a node before any of its children are consumed.
    Start { kind: GrammarKind, position: usize },
    /// Ends the most recently started node after its last consumed child.
    Finish { position: usize },
    /// Wraps `[start, position)` in the active frame after its child events.
    /// The range includes raw gaps and must be a nonempty suffix starting on a
    /// direct child boundary. Neither endpoint crosses a group scope.
    Wrap {
        kind: GrammarKind,
        start: usize,
        position: usize,
    },
    /// Enters a real fixed group's interior at this outer raw position.
    GroupStart { position: usize },
    /// Finishes the current group scope, retaining its remaining trivia and closer.
    GroupEnd,
}

/// Whether the current significant child is a parenthesis group, not just a token.
pub(super) fn at_parentheses(cursor: &Cursor<'_>) -> bool {
    at_group(cursor, Delimiter::Parenthesis)
}

/// Classifies parentheses as a tuple if the significant interior is empty or
/// a direct child is a comma. Call only when the nesting budget permits entry.
pub(super) fn parentheses_are_tuple(cursor: &Cursor<'_>) -> bool {
    debug_assert!(at_parentheses(cursor));
    let inner = Cursor::new(cursor.cst, cursor.peek().unwrap()).unwrap();
    inner.peek().is_none()
        || inner
            .children
            .iter()
            .any(|id| cursor.cst.token(*id) == Some(&Token::Comma))
}

/// Tests one existing fixed group without entering it or interpreting its opener
/// as a token in this scope.
pub(super) fn at_group(cursor: &Cursor<'_>, delimiter: Delimiter) -> bool {
    cursor.peek().is_some_and(|id| {
        cursor
            .cst
            .node(id)
            .is_some_and(|node| node.kind() == CstKind::Group(delimiter))
    })
}

/// Tests for an identifier followed by a colon in the current scope. Nested
/// groups count as single items and cannot supply either token.
pub(super) fn at_named_field(cursor: &Cursor<'_>) -> bool {
    let mut significant = cursor
        .remaining()
        .iter()
        .copied()
        .filter(|id| !matches!(cursor.cst.token(*id), Some(Token::Trivia(_))));
    matches!(
        significant.next().and_then(|id| cursor.cst.token(id)),
        Some(Token::Identifier(_))
    ) && significant.next().and_then(|id| cursor.cst.token(id)) == Some(&Token::Colon)
}

/// Checks the type recursion budget before entering a list, tuple or record
/// interior, definition body, or function return. The caller owns increment/
/// decrement and the iterative skip policy when this returns false.
pub(super) fn can_descend(cursor: &Cursor<'_>, recovery: &mut Recovery) -> bool {
    if recovery.depth < MAX_TYPE_NESTING {
        return true;
    }
    recovery.diagnostics.push(Diagnostic {
        kind: DiagnosticKind::TypeNestingLimitExceeded {
            limit: MAX_TYPE_NESTING,
        },
        span: cursor.error(Expected::Item("type")).span,
    });
    false
}

/// Checks the shared expression and pattern budget at a group opener or a function body.
pub(super) fn can_descend_expression(cursor: &Cursor<'_>, recovery: &mut Recovery) -> bool {
    if recovery.expression_depth < MAX_EXPRESSION_NESTING {
        return true;
    }
    recovery.diagnostics.push(Diagnostic {
        kind: DiagnosticKind::ExpressionNestingLimitExceeded {
            limit: MAX_EXPRESSION_NESTING,
        },
        span: cursor.error(Expected::Item("expression")).span,
    });
    false
}

/// The nesting budget charged for entering a fixed group.
#[derive(Clone, Copy)]
pub(super) enum GroupBudget {
    Type,
    /// Shared by expression and pattern groups, brace blocks, and function bodies.
    Expression,
    /// Type parameter lists contain only identifiers and do not recurse.
    Unmetered,
}

/// Wraps a real group in a grammar node and parses its interior. `kind` determines
/// the delimiter; the caller selects the nesting budget independently.
/// Grouping, tuples, calls, and function parameter lists require parentheses;
/// records and blocks require braces; type argument and parameter lists require
/// square brackets.
/// The wrapper starts at the opener, leaving preceding trivia with its parent.
/// The callback recognizes a list, a grouped expression or pattern, a sequence
/// of block statements, or one standalone definition with its optional comma.
/// Scope events retain group identity and delimiters. Beyond the recursion limit
/// the whole group stays under Error, with no wrapper or recursive descent.
pub(super) fn parse_group(
    kind: GrammarKind,
    budget: GroupBudget,
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    parse: impl Fn(&mut Cursor<'_>, &mut Vec<Event>, &mut Recovery) -> Result<(), ParseError>,
    starts: impl Fn(&Cursor<'_>) -> bool,
) -> Result<(), ParseError> {
    let delimiter = match kind {
        GrammarKind::Tuple
        | GrammarKind::TupleExpression
        | GrammarKind::ParenthesizedExpression
        | GrammarKind::ParenthesizedPattern
        | GrammarKind::TuplePattern
        | GrammarKind::FunctionParameters
        | GrammarKind::CallSuffix => Delimiter::Parenthesis,
        GrammarKind::GenericArguments | GrammarKind::TypeParameters => Delimiter::Bracket,
        GrammarKind::Record
        | GrammarKind::RecordExpression
        | GrammarKind::RecordPattern
        | GrammarKind::Block => Delimiter::Brace,
        _ => unreachable!("only fixed-group grammar forms have parsed interiors"),
    };
    debug_assert!(at_group(cursor, delimiter));
    let position = cursor.significant_index().unwrap();
    let start = cursor.position();
    let id = cursor.peek().unwrap();
    let can_enter = match budget {
        GroupBudget::Type => can_descend(cursor, recovery),
        GroupBudget::Expression => can_descend_expression(cursor, recovery),
        GroupBudget::Unmetered => true,
    };
    if !can_enter {
        cursor.bump();
        record_error(cursor, events, start);
        return Ok(());
    }
    events.push(Event::Start { kind, position });
    cursor.bump();
    events.push(Event::GroupStart { position });
    let mut inner = Cursor::new(cursor.cst, id).unwrap();
    match budget {
        GroupBudget::Type => recovery.depth += 1,
        GroupBudget::Expression => recovery.expression_depth += 1,
        GroupBudget::Unmetered => {}
    }
    parse_scope(&mut inner, events, recovery, parse, starts);
    match budget {
        GroupBudget::Type => recovery.depth -= 1,
        GroupBudget::Expression => recovery.expression_depth -= 1,
        GroupBudget::Unmetered => {}
    }
    events.push(Event::GroupEnd);
    events.push(Event::Finish {
        position: cursor.position(),
    });
    Ok(())
}

/// Parses a possibly empty comma-separated list within a fixed group scope.
/// Item callbacks must advance on success and recover committed errors. Missing
/// items and separators recover at the next item start or comma; nested angle
/// text is skipped iteratively. Trailing commas add no element. The real closer
/// is outside this cursor, so recovery cannot consume an enclosing delimiter.
pub(super) fn parse_group_items(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    label: &'static str,
    parse: impl Fn(&mut Cursor<'_>, &mut Vec<Event>, &mut Recovery) -> Result<(), ParseError>,
    starts: impl Fn(&Cursor<'_>) -> bool,
) -> Result<(), ParseError> {
    parse_group_items_with_boundary(cursor, events, recovery, label, parse, starts, |_| false)
}

/// Like `parse_group_items`, with list boundaries that also stop recovery in
/// skipped angle text. A boundary must be a comma or an item start so the list
/// can make progress after stopping.
pub(super) fn parse_group_items_with_boundary(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
    label: &'static str,
    parse: impl Fn(&mut Cursor<'_>, &mut Vec<Event>, &mut Recovery) -> Result<(), ParseError>,
    starts: impl Fn(&Cursor<'_>) -> bool,
    boundary: impl Fn(&Cursor<'_>) -> bool,
) -> Result<(), ParseError> {
    if cursor.peek().is_none() {
        return Ok(());
    }
    let mut need_item = true;
    let mut reported = false;
    loop {
        if cursor.peek().is_none() {
            if need_item && !reported {
                recovery.report(cursor.error(Expected::Item(label)));
            }
            return Ok(());
        }
        if need_item {
            if starts(cursor) {
                let before = cursor.position();
                parse(cursor, events, recovery)?;
                assert!(
                    cursor.position() > before,
                    "group item parser must consume input on success"
                );
                need_item = false;
                reported = false;
            } else {
                if !reported {
                    recovery.report(cursor.error(Expected::Item(label)));
                }
                if cursor.at(&Token::Comma) {
                    let start = cursor.position();
                    cursor.bump();
                    record_error(cursor, events, start);
                } else {
                    skip_to(
                        cursor,
                        events,
                        |cursor| starts(cursor) || cursor.at(&Token::Comma),
                        &boundary,
                    );
                }
                reported = true;
            }
        } else if cursor.eat(&Token::Comma).is_some() {
            if cursor.peek().is_none() {
                return Ok(());
            }
            need_item = true;
            reported = false;
        } else {
            recovery.report_once(cursor.error(Expected::Token(&Token::Comma)));
            skip_to(
                cursor,
                events,
                |cursor| starts(cursor) || cursor.at(&Token::Comma),
                &boundary,
            );
            need_item = starts(cursor);
            reported = true;
        }
    }
}

/// Records a rule around its nested calls. Callers check recognition before
/// starting and recover committed errors internally, leaving no partial events.
/// Ranges include any leading trivia consumed by their first child.
pub(super) fn parse_node(
    kind: GrammarKind,
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    parse: impl FnOnce(&mut Cursor<'_>, &mut Vec<Event>) -> Result<(), ParseError>,
) -> Result<(), ParseError> {
    let position = cursor.position();
    events.push(Event::Start { kind, position });
    parse(cursor, events)?;
    events.push(Event::Finish {
        position: cursor.position(),
    });
    Ok(())
}

/// Skips a nonempty malformed range to a caller-selected significant token.
/// Skipped angle text is treated as a unit for recovery; fixed groups are atomic
/// CST children. Stopping at the current item emits no empty node. EOF absorbs
/// trailing trivia only when unexpected significant input has been consumed.
pub(super) fn skip_unexpected(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    mut stop: impl FnMut(Option<&Token>) -> bool,
) {
    skip_to(
        cursor,
        events,
        |cursor| stop(cursor.peek_token()),
        |_| false,
    );
}

/// Cursor-aware synchronization for grammars that can resume at fixed
/// groups as well as tokens. Raw child positions remain local to this scope.
/// `boundary` stops even inside unbalanced angle text, preserving caller-owned
/// syntax in the current scope.
pub(super) fn skip_to(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    mut stop: impl FnMut(&Cursor<'_>) -> bool,
    boundary: impl Fn(&Cursor<'_>) -> bool,
) {
    let start = cursor.position();
    let mut depth = 0usize;
    let mut consumed = false;
    while cursor.peek().is_some() {
        let token = cursor.peek_token();
        if boundary(cursor) || (depth == 0 && stop(cursor)) {
            break;
        }
        match token {
            Some(Token::LessThan) => depth += 1,
            Some(Token::GreaterThan) if depth > 0 => depth -= 1,
            _ => {}
        }
        cursor.bump();
        consumed = true;
    }
    if consumed {
        if cursor.peek().is_none() {
            cursor.position += cursor.remaining().len();
        }
        record_error(cursor, events, start);
    }
}

/// Records real consumed children only; missing syntax never gets an identity.
pub(super) fn record_error(cursor: &Cursor<'_>, events: &mut Vec<Event>, start: usize) {
    assert!(!cursor.consumed_from(start).is_empty());
    events.push(Event::Start {
        kind: GrammarKind::Error,
        position: start,
    });
    events.push(Event::Finish {
        position: cursor.position(),
    });
}
