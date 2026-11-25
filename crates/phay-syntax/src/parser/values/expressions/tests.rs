use super::*;
use crate::cst::{Cst, CstKind};
use crate::diagnostic::DiagnosticKind;
use crate::parser::tests::{assert_parse_with, bracket_group};
use crate::source::{CstId, Span};
use crate::token::{Delimiter, NumericLiteral, Token};
use crate::{group, lex};
use proptest::prelude::*;

/// A compact structural view for baseline precedence tests, not evaluation.
fn operator_shape(cst: &Cst, id: CstId) -> String {
    let node = cst.node(id).unwrap();
    let forms: Vec<_> = node
        .children()
        .iter()
        .copied()
        .filter(|id| cst.node(*id).is_some())
        .collect();
    match node.kind() {
        CstKind::Expression => operator_shape(cst, forms[0]),
        CstKind::UnaryExpression => format!("(-{})", operator_shape(cst, forms[0])),
        CstKind::BinaryExpression => {
            let operator = node
                .children()
                .iter()
                .find(|id| {
                    cst.token(**id)
                        .is_some_and(|token| !matches!(token, Token::Trivia(_)))
                })
                .unwrap();
            format!(
                "({}{}{})",
                operator_shape(cst, forms[0]),
                cst.source().slice(*operator).unwrap(),
                operator_shape(cst, forms[1])
            )
        }
        CstKind::ParenthesizedExpression => {
            let expression = child(cst, forms[0], CstKind::Expression).unwrap();
            format!("group({})", operator_shape(cst, expression))
        }
        CstKind::NumericLiteralExpression | CstKind::IdentifierExpression => {
            let token = node
                .children()
                .iter()
                .find(|id| !matches!(cst.token(**id), Some(Token::Trivia(_))))
                .unwrap();
            cst.source().slice(*token).unwrap().into()
        }
        _ => cst.source().slice(id).unwrap().trim().into(),
    }
}

#[test]
fn operators_follow_precedence_associativity_and_negation_binding() {
    for (source, expected) in [
        ("a+b*c", "(a+(b*c))"),
        (" a /*é*/ + /*🦀*/ b * c //tail\n", "(a+(b*c))"),
        ("a*b+c", "((a*b)+c)"),
        ("a-b-c", "((a-b)-c)"),
        ("a/b%c*d", "(((a/b)%c)*d)"),
        ("a^b^c", "(a^(b^c))"),
        ("-2^2", "(-(2^2))"),
        ("(-2)^2", "(group((-2))^2)"),
        ("2^-3", "(2^(-3))"),
        ("2^-3^4", "(2^(-(3^4)))"),
        ("--x^y*z", "((-(-(x^y)))*z)"),
        ("a+-b", "(a+(-b))"),
        ("a--b", "(a-(-b))"),
        ("a+b<c*d==e!=f&&g||h", "((((((a+b)<(c*d))==e)!=f)&&g)||h)"),
        ("a<b<=c>d>=e", "((((a<b)<=c)>d)>=e)"),
        ("a==b!=c", "((a==b)!=c)"),
        ("a||b||c", "((a||b)||c)"),
        ("a&&b&&c", "((a&&b)&&c)"),
        ("a||b&&c", "(a||(b&&c))"),
        ("-f(x)(i).value^g().x", "(-(f(x)(i).value^g().x))"),
        ("(-f)(x)+(a,b)(i)", "((-f)(x)+(a,b)(i))"),
    ] {
        let cst = checked(source);
        assert!(cst.diagnostics().is_empty(), "{source:?}");
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        assert_eq!(operator_shape(&cst, expression), expected, "{source:?}");
    }
}

#[test]
fn malformed_operands_keep_skipped_tokens_and_resume_at_real_operands() {
    for (source, focus, kind, skipped, operand) in [
        (
            "a + * b(i).value",
            "*",
            CstKind::BinaryExpression,
            " *",
            " b(i).value",
        ),
        ("a < < b", "<", CstKind::BinaryExpression, " <", " b"),
        ("- ! (a,)", "!", CstKind::UnaryExpression, " !", "(a,)"),
        ("a ^ / -b", "/", CstKind::BinaryExpression, " /", " -b"),
        ("a ^ /", "/", CstKind::BinaryExpression, " /", ""),
    ] {
        let cst = checked(source);
        let errors = grammar_errors(&cst);
        assert_eq!(errors.len(), 1, "{source:?}");
        assert_eq!(errors[0].0, Expected::Item("expression"), "{source:?}");
        assert_eq!(&source[errors[0].1.range()], focus, "{source:?}");
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let form = child(&cst, expression, kind).unwrap();
        let error = child(&cst, form, CstKind::Error).unwrap();
        assert_eq!(cst.source().slice(error), Some(skipped), "{source:?}");
        let children = node_children(&cst, form);
        let after_error = children.iter().position(|id| *id == error).unwrap() + 1;
        assert_eq!(
            children
                .get(after_error)
                .and_then(|id| cst.source().slice(*id)),
            (!operand.is_empty()).then_some(operand),
            "{source:?}",
        );
    }
}

#[test]
fn missing_operands_leave_list_separators_and_closers_to_their_groups() {
    for (prefix, closer, kind) in [
        ("(", ')', CstKind::TupleExpression),
        ("f(", ')', CstKind::CallSuffix),
    ] {
        let source = format!("{prefix}a + * /*gap*/, b, -{closer}");
        let cst = checked(&source);
        let errors = grammar_errors(&cst);
        assert_eq!(errors.len(), 2, "{source:?}");
        assert_eq!(errors[0].0, Expected::Item("expression"));
        assert_eq!(&source[errors[0].1.range()], "*");
        assert_eq!(errors[1].0, Expected::Item("expression"));
        assert_eq!(errors[1].1.range(), source.len() - 1..source.len() - 1);
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let parent = child(&cst, expression, CstKind::PostfixExpression).unwrap_or(expression);
        let form = child(&cst, parent, kind).unwrap();
        let group = cst.node(form).unwrap().children()[0];
        let items = node_children(&cst, group);
        assert_eq!(
            items
                .iter()
                .map(|id| cst.source().slice(*id).unwrap())
                .collect::<Vec<_>>(),
            ["a + *", " b", " -"],
            "{source:?}",
        );
        assert_eq!(
            cst.node(group)
                .unwrap()
                .children()
                .iter()
                .filter(|id| cst.token(**id) == Some(&Token::Comma))
                .count(),
            2,
        );
        let closer_id = cst.node(group).unwrap().closing_delimiter().unwrap();
        assert_eq!(
            cst.source().span(closer_id).unwrap().range(),
            source.len() - 1..source.len(),
        );
    }
    let cst = checked("(a +).tail");
    assert_eq!(grammar_errors(&cst).len(), 1);
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
    let projection = child(&cst, chain, CstKind::ProjectionSuffix).unwrap();
    assert_eq!(cst.source().slice(projection), Some(".tail"));
}

#[test]
fn incomplete_projection_leaves_binary_operators_and_their_operands() {
    for (operator, right) in [("+", "b"), ("<", "b"), (">=", "b"), ("^", "-b"), ("/", "b")] {
        let source = format!("a. {operator} {right}");
        let cst = checked(&source);
        let errors = grammar_errors(&cst);
        assert_eq!(errors.len(), 1, "{source:?}");
        assert_eq!(errors[0].0, Expected::Item("identifier"));
        assert_eq!(&source[errors[0].1.range()], operator);
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let binary = child(&cst, expression, CstKind::BinaryExpression).unwrap();
        let lhs = child(&cst, binary, CstKind::PostfixExpression).unwrap();
        let projection = child(&cst, lhs, CstKind::ProjectionSuffix).unwrap();
        assert_eq!(cst.source().slice(projection), Some("."));
        assert_eq!(
            cst.source()
                .slice(*node_children(&cst, binary).last().unwrap()),
            Some(format!(" {right}").as_str()),
        );
    }
}

#[test]
fn numeric_types_and_values_share_tokens_but_not_operator_structure() {
    for source in [
        "-2",
        "- 2",
        "-/*é*/001.0200",
        "1/2",
        "1 / 2",
        "-1/0",
        "- /*é*/ 001 / /*🦀*/ 000",
    ] {
        let lexed = lex(source);
        let tokens = lexed.tokens().to_vec();
        let ty = assert_parse_with(source, crate::parse_type);
        let value = checked(source);
        assert!(ty.diagnostics().is_empty(), "{source:?}");
        assert!(value.diagnostics().is_empty(), "{source:?}");
        let type_wrapper = child(&ty, ty.root(), CstKind::Type).unwrap();
        child(&ty, type_wrapper, CstKind::NumericLiteralType).unwrap();
        let expression = child(&value, value.root(), CstKind::Expression).unwrap();
        let kind = if tokens.contains(&Token::Slash) {
            CstKind::BinaryExpression
        } else {
            CstKind::UnaryExpression
        };
        child(&value, expression, kind).unwrap();
        for cst in [&ty, &value] {
            assert_eq!(cst.tokens(), tokens);
            for index in 0..tokens.len() {
                let id = cst.token_id(index).unwrap();
                assert_eq!(id, lexed.token_id(index).unwrap());
                assert_eq!(cst.source().span(id), lexed.source().span(id));
            }
        }
    }
    for source in ["1 / 2.0", "1/-2", "--2"] {
        assert!(checked(source).diagnostics().is_empty());
        assert!(
            !assert_parse_with(source, crate::parse_type)
                .diagnostics()
                .is_empty()
        );
    }
    for source in ["+1", "!x", "a&b", "a|b"] {
        assert!(!checked(source).diagnostics().is_empty());
    }
}

/// Checks losslessness, independent expression recognition, and group metadata.
fn checked(source: &str) -> Cst {
    let cst = assert_parse_with(source, crate::parse_expression);
    let grouped = group(lex(source));
    assert_eq!(cst.root(), grouped.root());
    let significant: Vec<_> = grouped
        .tokens()
        .iter()
        .filter(|token| !matches!(token, Token::Trivia(_)))
        .collect();
    let mut position = 0;
    // The flat reference checks value syntax, not types in annotations or
    // explicit type arguments. Typed fixtures assert their results separately.
    let has_annotation = significant.iter().enumerate().any(|(index, token)| {
        let mut after_pattern = index + 1;
        matches!(token, Token::Def | Token::Let)
            && reference_pattern(&significant, &mut after_pattern, 0)
            && significant.get(after_pattern) == Some(&&Token::Colon)
    });
    let has_type_arguments = significant
        .windows(2)
        .any(|tokens| matches!(tokens, [Token::Identifier(_), Token::OpenBracket]));
    if !has_annotation && !has_type_arguments {
        let accepted = reference_expression(&significant, &mut position, 0)
            && matches!(&significant[position..], [] | [Token::Semicolon])
            && grouped.diagnostics().is_empty();
        assert_eq!(cst.diagnostics().is_empty(), accepted, "{source:?}");
    }
    for index in grouped.tokens().len()..grouped.source().span_count() {
        let id = grouped.source().id(index).unwrap();
        let original = grouped.node(id).unwrap();
        if matches!(original.kind(), CstKind::Group(_)) {
            let retained = cst.node(id).unwrap();
            assert_eq!(retained.opening_delimiter(), original.opening_delimiter());
            assert_eq!(retained.closing_delimiter(), original.closing_delimiter());
        }
    }
    cst
}

/// Test grammar's binary levels, from weakest to strongest.
const BINARY_LEVELS: &[&[(&str, Token)]] = &[
    &[("||", Token::PipePipe)],
    &[("&&", Token::AmpersandAmpersand)],
    &[("==", Token::EqualsEquals), ("!=", Token::BangEquals)],
    &[
        ("<", Token::LessThan),
        ("<=", Token::LessThanEquals),
        (">", Token::GreaterThan),
        (">=", Token::GreaterThanEquals),
    ],
    &[("+", Token::Plus), ("-", Token::Minus)],
    &[
        ("*", Token::Star),
        ("/", Token::Slash),
        ("%", Token::Percent),
    ],
    &[("^", Token::Caret)],
];

fn reference_operator(token: &Token) -> Option<(usize, &'static str)> {
    BINARY_LEVELS
        .iter()
        .enumerate()
        .find_map(|(level, operators)| {
            operators
                .iter()
                .find_map(|(text, op)| (op == token).then_some((level, *text)))
        })
}

/// Independent recognizer over flat tokens, without CST or recovery.
/// Precedence affects shape, not acceptance of complete operand sequences.
/// Braces select a record or statement sequence. CST-shape tests separately
/// distinguish grouping and tuples.
fn reference_expression(tokens: &[&Token], position: &mut usize, depth: usize) -> bool {
    loop {
        while matches!(tokens.get(*position), Some(Token::Minus)) {
            *position += 1;
        }
        if !reference_postfix(tokens, position, depth) {
            return false;
        }
        if tokens
            .get(*position)
            .and_then(|op| reference_operator(op))
            .is_none()
        {
            return true;
        }
        *position += 1;
    }
}

fn reference_postfix(tokens: &[&Token], position: &mut usize, depth: usize) -> bool {
    match tokens.get(*position) {
        Some(Token::StringLiteral(_) | Token::NumericLiteral(_)) => {
            *position += 1;
        }
        Some(Token::Identifier(_)) => {
            *position += 1;
            while tokens.get(*position) == Some(&&Token::ColonColon) {
                *position += 1;
                if !matches!(tokens.get(*position), Some(Token::Identifier(_))) {
                    return false;
                }
                *position += 1;
            }
        }
        Some(Token::OpenParen | Token::OpenBrace) => {
            if !reference_list(tokens, position, depth) {
                return false;
            }
        }
        _ => return false,
    }
    loop {
        match tokens.get(*position) {
            Some(Token::Dot) => {
                *position += 1;
                if !matches!(tokens.get(*position), Some(Token::Identifier(_))) {
                    return false;
                }
                *position += 1;
            }
            Some(Token::OpenParen) => {
                if !reference_list(tokens, position, depth) {
                    return false;
                }
            }
            _ => return true,
        }
    }
}

fn reference_list(tokens: &[&Token], position: &mut usize, depth: usize) -> bool {
    let record = matches!(tokens.get(*position), Some(Token::OpenBrace));
    let close = match tokens.get(*position) {
        Some(Token::OpenParen) => &Token::CloseParen,
        Some(Token::OpenBrace) => &Token::CloseBrace,
        _ => return false,
    };
    if depth == crate::MAX_EXPRESSION_NESTING {
        return false;
    }
    *position += 1;
    if record
        && tokens.get(*position) != Some(&close)
        && !matches!(
            tokens.get(*position..*position + 2),
            Some([Token::Identifier(_), Token::Colon])
        )
    {
        return reference_block(tokens, position, depth + 1);
    }
    if tokens.get(*position) != Some(&close) {
        loop {
            if record {
                if !matches!(tokens.get(*position), Some(Token::Identifier(_))) {
                    return false;
                }
                *position += 1;
                if tokens.get(*position) != Some(&&Token::Colon) {
                    return false;
                }
                *position += 1;
            }
            if !reference_expression(tokens, position, depth + 1) {
                return false;
            }
            if tokens.get(*position) != Some(&&Token::Comma) {
                break;
            }
            *position += 1;
            if tokens.get(*position) == Some(&close) {
                break;
            }
        }
    }
    if tokens.get(*position) != Some(&close) {
        return false;
    }
    *position += 1;
    true
}

/// Checks the brace contents after the opener, with unannotated declarations.
fn reference_block(tokens: &[&Token], position: &mut usize, depth: usize) -> bool {
    if tokens.get(*position) == Some(&&Token::Semicolon) {
        *position += 1;
    } else {
        loop {
            if matches!(tokens.get(*position), Some(Token::Def | Token::Let)) {
                *position += 1;
                if !reference_pattern(tokens, position, depth)
                    || tokens.get(*position) != Some(&&Token::Equals)
                {
                    return false;
                }
                *position += 1;
            }
            if !reference_expression(tokens, position, depth) {
                return false;
            }
            if tokens.get(*position) == Some(&&Token::Semicolon) {
                *position += 1;
            }
            if tokens.get(*position) == Some(&&Token::CloseBrace) {
                break;
            }
        }
    }
    if tokens.get(*position) != Some(&&Token::CloseBrace) {
        return false;
    }
    *position += 1;
    true
}

/// Recognizes pattern syntax over flat tokens. Grouping and tuples share the
/// same acceptance rule here; the CST distinguishes them.
fn reference_pattern(tokens: &[&Token], position: &mut usize, depth: usize) -> bool {
    let close = match tokens.get(*position) {
        Some(Token::Identifier(_)) => {
            *position += 1;
            return true;
        }
        Some(Token::OpenParen) => &Token::CloseParen,
        Some(Token::OpenBrace) => &Token::CloseBrace,
        _ => return false,
    };
    if depth == crate::MAX_EXPRESSION_NESTING {
        return false;
    }
    *position += 1;
    while tokens.get(*position) != Some(&close) {
        if close == &Token::CloseBrace && tokens.get(*position) == Some(&&Token::DotDot) {
            *position += 1;
        } else {
            if close == &Token::CloseBrace {
                if !matches!(
                    tokens.get(*position..*position + 2),
                    Some([Token::Identifier(_), Token::Colon])
                ) {
                    return false;
                }
                *position += 2;
            }
            if !reference_pattern(tokens, position, depth + 1) {
                return false;
            }
        }
        if tokens.get(*position) != Some(&&Token::Comma) {
            break;
        }
        *position += 1;
    }
    if tokens.get(*position) != Some(&close) {
        return false;
    }
    *position += 1;
    true
}

fn child(cst: &Cst, parent: CstId, kind: CstKind) -> Option<CstId> {
    cst.node(parent)?
        .children()
        .iter()
        .copied()
        .find(|id| cst.node(*id).is_some_and(|node| node.kind() == kind))
}

/// Returns the expression, literal node, and original literal token.
fn literal_ids(cst: &Cst) -> (CstId, CstId, CstId) {
    let expression = child(cst, cst.root(), CstKind::Expression).unwrap();
    let form = cst.node(expression).unwrap().children()[0];
    let mut literal = form;
    while !matches!(
        cst.node(literal).unwrap().kind(),
        CstKind::StringLiteralExpression | CstKind::NumericLiteralExpression
    ) {
        literal = *cst
            .node(literal)
            .unwrap()
            .children()
            .iter()
            .find(|id| cst.node(**id).is_some())
            .unwrap();
    }
    let token = *cst.node(literal).unwrap().children().last().unwrap();
    (expression, literal, token)
}

/// Spelling supplied by test recipes, not recovered from lexer output.
fn spelling(token: &Token) -> &str {
    match token {
        Token::StringLiteral(text)
        | Token::NumericLiteral(NumericLiteral::Integer(text) | NumericLiteral::Decimal(text)) => {
            text
        }
        _ => unreachable!("literal recipes only"),
    }
}

fn grammar_errors(cst: &Cst) -> Vec<(Expected, Span)> {
    cst.diagnostics()
        .iter()
        .filter_map(|error| match error.kind {
            DiagnosticKind::ExpectedSyntax { expected } => Some((expected, error.span)),
            _ => None,
        })
        .collect()
}

/// A bounded source recipe and expected expression shape, independent of events.
#[derive(Clone, Debug, PartialEq, Eq)]
enum ExpressionRecipe {
    Postfix(PrimaryRecipe, Vec<SuffixRecipe>),
    Negation(Box<Self>),
    Binary(Box<Self>, Token, Box<Self>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum PrimaryRecipe {
    Atom(Token),
    Grouping(Box<ExpressionRecipe>),
    Tuple(Vec<ExpressionRecipe>),
    Record(Vec<(String, ExpressionRecipe)>),
    Block(Vec<BlockStatementRecipe>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct BlockStatementRecipe {
    declaration: Option<(Token, String)>,
    value: ExpressionRecipe,
    terminated: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SuffixRecipe {
    Projection(String),
    Call(Vec<ExpressionRecipe>),
}

impl ExpressionRecipe {
    fn primary(primary: PrimaryRecipe) -> Self {
        Self::Postfix(primary, Vec::new())
    }

    fn name(name: &str) -> Self {
        Self::primary(PrimaryRecipe::Atom(Token::Identifier(name.into())))
    }

    /// Inserts only the explicit groups needed to render the requested tree.
    fn binary(left: Self, op: Token, right: Self) -> Self {
        let level = reference_operator(&op).unwrap().0;
        let power = op == Token::Caret;
        let left = left.group_if(|item| match item {
            Self::Binary(_, child, _) => {
                let child = reference_operator(child).unwrap().0;
                child < level || power && child == level
            }
            Self::Negation(_) => power,
            Self::Postfix(..) => false,
        });
        let right = right.group_if(|item| match item {
            Self::Binary(_, child, _) => {
                let child = reference_operator(child).unwrap().0;
                child < level || !power && child == level
            }
            _ => false,
        });
        Self::Binary(Box::new(left), op, Box::new(right))
    }

    fn negate(item: Self) -> Self {
        Self::Negation(Box::new(item.group_if(
            |item| matches!(item, Self::Binary(_, op, _) if *op != Token::Caret),
        )))
    }

    fn group_if(self, needs_group: impl FnOnce(&Self) -> bool) -> Self {
        if needs_group(&self) {
            Self::primary(PrimaryRecipe::Grouping(Box::new(self)))
        } else {
            self
        }
    }

    /// Renders optional trivia and list commas without consulting the lexer.
    fn render(&self, trivia: &str, trailing: bool) -> String {
        let (primary, suffixes) = match self {
            Self::Postfix(primary, suffixes) => (primary, suffixes),
            Self::Negation(item) => {
                return format!("-{trivia}{}", item.render(trivia, trailing));
            }
            Self::Binary(left, op, right) => {
                let (_, symbol) = reference_operator(op).unwrap();
                // A slash directly before a comment would start another token.
                let gap = if symbol == "/" && trivia.starts_with('/') {
                    " "
                } else {
                    ""
                };
                return format!(
                    "{}{trivia}{symbol}{gap}{trivia}{}",
                    left.render(trivia, trailing),
                    right.render(trivia, trailing)
                );
            }
        };
        let list = |items: &[Self], open, close, tuple| {
            let separator = format!(",{trivia}");
            let mut body = items
                .iter()
                .map(|item| item.render(trivia, trailing))
                .collect::<Vec<_>>()
                .join(&separator);
            if !items.is_empty() && (trailing || tuple && items.len() == 1) {
                body.push(',');
            }
            format!("{open}{trivia}{body}{trivia}{close}")
        };
        let mut source = match primary {
            PrimaryRecipe::Atom(Token::Identifier(name)) => name.clone(),
            PrimaryRecipe::Atom(token) => spelling(token).into(),
            PrimaryRecipe::Grouping(item) => {
                format!("({trivia}{}{trivia})", item.render(trivia, trailing))
            }
            PrimaryRecipe::Tuple(items) => list(items, '(', ')', true),
            PrimaryRecipe::Record(fields) => {
                let separator = format!(",{trivia}");
                let mut body = fields
                    .iter()
                    .map(|(name, value)| {
                        format!("{name}{trivia}:{trivia}{}", value.render(trivia, trailing))
                    })
                    .collect::<Vec<_>>()
                    .join(&separator);
                if trailing && !fields.is_empty() {
                    body.push(',');
                }
                format!("{{{trivia}{body}{trivia}}}")
            }
            PrimaryRecipe::Block(statements) => {
                let mut body = format!("{{{trivia}");
                if statements.is_empty() {
                    body.push(';');
                    body.push_str(trivia);
                }
                for statement in statements {
                    if let Some((keyword, name)) = &statement.declaration {
                        let keyword = match keyword {
                            Token::Def => "def",
                            Token::Let => "let",
                            _ => unreachable!("block recipes use value declarations"),
                        };
                        body.push_str(&format!("{keyword} {name}{trivia}={trivia}"));
                    }
                    body.push_str(&statement.value.render(trivia, trailing));
                    if statement.terminated {
                        body.push(';');
                    } else if trivia.is_empty() {
                        // Keep a following declaration keyword from merging
                        // with the last identifier or number.
                        body.push(' ');
                    }
                    body.push_str(trivia);
                }
                body.push('}');
                body
            }
        };
        for suffix in suffixes {
            source.push_str(trivia);
            source.push_str(&match suffix {
                SuffixRecipe::Projection(name) => format!(".{trivia}{name}"),
                SuffixRecipe::Call(items) => list(items, '(', ')', false),
            });
        }
        source
    }
}

fn node_children(cst: &Cst, parent: CstId) -> Vec<CstId> {
    cst.node(parent)
        .unwrap()
        .children()
        .iter()
        .copied()
        .filter(|id| cst.node(*id).is_some())
        .collect()
}

/// Lowers valid CSTs by node kinds and token payloads, not by reparsing source.
fn expression_shape(cst: &Cst, expression: CstId) -> ExpressionRecipe {
    assert_eq!(cst.node(expression).unwrap().kind(), CstKind::Expression);
    let forms = node_children(cst, expression);
    assert_eq!(forms.len(), 1);
    form_shape(cst, forms[0])
}

fn form_shape(cst: &Cst, id: CstId) -> ExpressionRecipe {
    let node = cst.node(id).unwrap();
    let forms = match node.kind() {
        CstKind::UnaryExpression | CstKind::BinaryExpression => {
            let parts: Vec<_> = node
                .children()
                .iter()
                .copied()
                .filter(|id| !matches!(cst.token(*id), Some(Token::Trivia(_))))
                .collect();
            match parts.as_slice() {
                [op, operand] if node.kind() == CstKind::UnaryExpression => {
                    assert_eq!(cst.token(*op), Some(&Token::Minus));
                    return ExpressionRecipe::Negation(Box::new(form_shape(cst, *operand)));
                }
                [left, op, right] if node.kind() == CstKind::BinaryExpression => {
                    let op = cst.token(*op).unwrap();
                    assert!(reference_operator(op).is_some());
                    return ExpressionRecipe::Binary(
                        Box::new(form_shape(cst, *left)),
                        op.clone(),
                        Box::new(form_shape(cst, *right)),
                    );
                }
                _ => panic!("unexpected operator children: {parts:?}"),
            }
        }
        CstKind::PostfixExpression => {
            let chain = node_children(cst, id);
            assert!(chain.len() >= 2);
            chain
        }
        _ => vec![id],
    };
    let primary = match cst.node(forms[0]).unwrap().kind() {
        CstKind::IdentifierExpression
        | CstKind::StringLiteralExpression
        | CstKind::NumericLiteralExpression => {
            let tokens: Vec<_> = cst
                .node(forms[0])
                .unwrap()
                .children()
                .iter()
                .filter_map(|id| cst.token(*id))
                .filter(|token| !matches!(token, Token::Trivia(_)))
                .cloned()
                .collect();
            assert_eq!(tokens.len(), 1);
            PrimaryRecipe::Atom(tokens[0].clone())
        }
        CstKind::ParenthesizedExpression => {
            let mut items = group_shapes(cst, forms[0]);
            assert_eq!(items.len(), 1);
            PrimaryRecipe::Grouping(Box::new(items.pop().unwrap()))
        }
        CstKind::TupleExpression => PrimaryRecipe::Tuple(group_shapes(cst, forms[0])),
        CstKind::RecordExpression => {
            let group = cst.node(forms[0]).unwrap().children()[0];
            PrimaryRecipe::Record(
                node_children(cst, group)
                    .into_iter()
                    .map(|id| field_shape(cst, id))
                    .collect(),
            )
        }
        CstKind::Block => PrimaryRecipe::Block(block_shape(cst, forms[0])),
        kind => panic!("unexpected primary {kind:?}"),
    };
    let suffixes = forms[1..]
        .iter()
        .map(|id| match cst.node(*id).unwrap().kind() {
            CstKind::ProjectionSuffix => {
                let tokens: Vec<_> = cst
                    .node(*id)
                    .unwrap()
                    .children()
                    .iter()
                    .filter_map(|id| cst.token(*id))
                    .filter(|token| !matches!(token, Token::Trivia(_)))
                    .collect();
                assert!(matches!(
                    tokens.as_slice(),
                    [Token::Dot, Token::Identifier(_)]
                ));
                let Token::Identifier(name) = tokens[1] else {
                    unreachable!()
                };
                SuffixRecipe::Projection(name.clone())
            }
            CstKind::CallSuffix => SuffixRecipe::Call(group_shapes(cst, *id)),
            kind => panic!("unexpected suffix {kind:?}"),
        })
        .collect();
    ExpressionRecipe::Postfix(primary, suffixes)
}

fn group_shapes(cst: &Cst, wrapper: CstId) -> Vec<ExpressionRecipe> {
    let group = cst.node(wrapper).unwrap().children()[0];
    node_children(cst, group)
        .into_iter()
        .map(|id| expression_shape(cst, id))
        .collect()
}

/// Reads statement nodes and their following terminators in direct-child order.
fn block_shape(cst: &Cst, wrapper: CstId) -> Vec<BlockStatementRecipe> {
    let group = cst.node(cst.node(wrapper).unwrap().children()[0]).unwrap();
    assert_eq!(group.kind(), CstKind::Group(Delimiter::Brace));
    let contents = &group.children()[1..group.children().len() - 1];
    let mut significant = contents
        .iter()
        .copied()
        .filter(|id| !matches!(cst.token(*id), Some(Token::Trivia(_))));
    let list = significant.next().unwrap();
    assert!(
        significant.next().is_none(),
        "one list or empty-block marker"
    );
    if cst.token(list) == Some(&Token::Semicolon) {
        return Vec::new();
    }
    let list = cst.node(list).unwrap();
    assert_eq!(list.kind(), CstKind::StatementList);
    let mut items = list
        .children()
        .iter()
        .copied()
        .filter(|id| !matches!(cst.token(*id), Some(Token::Trivia(_))))
        .peekable();
    let mut statements = Vec::new();
    while let Some(id) = items.next() {
        let node = cst.node(id).expect("expected a block statement");
        let (declaration, value) = match node.kind() {
            CstKind::Expression => (None, id),
            CstKind::Definition | CstKind::LetBinding => {
                let parts: Vec<_> = node
                    .children()
                    .iter()
                    .copied()
                    .filter(|id| !matches!(cst.token(*id), Some(Token::Trivia(_))))
                    .collect();
                let [keyword, name, equals, value] = parts.as_slice() else {
                    panic!("expected an unannotated declaration");
                };
                let expected = if node.kind() == CstKind::Definition {
                    Token::Def
                } else {
                    Token::Let
                };
                assert_eq!(cst.token(*keyword), Some(&expected));
                let pattern = cst.node(*name).unwrap();
                assert_eq!(pattern.kind(), CstKind::NamePattern);
                let Some(Token::Identifier(name)) = cst.token(*pattern.children().last().unwrap())
                else {
                    panic!("expected a declaration name");
                };
                assert_eq!(cst.token(*equals), Some(&Token::Equals));
                (Some((expected, name.clone())), *value)
            }
            kind => panic!("unexpected block item {kind:?}"),
        };
        let terminated = items
            .next_if(|id| cst.token(*id) == Some(&Token::Semicolon))
            .is_some();
        statements.push(BlockStatementRecipe {
            declaration,
            value: expression_shape(cst, value),
            terminated,
        });
    }
    assert!(!statements.is_empty(), "empty block requires a marker");
    statements
}

/// Lowers a complete field without reconstructing its label or value from text.
fn field_shape(cst: &Cst, field: CstId) -> (String, ExpressionRecipe) {
    let node = cst.node(field).unwrap();
    assert_eq!(node.kind(), CstKind::RecordField);
    let significant: Vec<_> = node
        .children()
        .iter()
        .copied()
        .filter(|id| !matches!(cst.token(*id), Some(Token::Trivia(_))))
        .collect();
    assert_eq!(significant.len(), 3);
    let Some(Token::Identifier(name)) = cst.token(significant[0]) else {
        panic!("field label must be an original identifier token");
    };
    assert_eq!(cst.token(significant[1]), Some(&Token::Colon));
    (name.clone(), expression_shape(cst, significant[2]))
}

fn recipe_atoms() -> BoxedStrategy<PrimaryRecipe> {
    prop_oneof![
        scalar_literals(),
        prop::sample::select(vec!["x", "_item2", "forall", "field"])
            .prop_map(|name| Token::Identifier(name.into())),
    ]
    .prop_map(PrimaryRecipe::Atom)
    .boxed()
}

fn block_recipes(
    values: impl Strategy<Value = ExpressionRecipe>,
) -> impl Strategy<Value = PrimaryRecipe> {
    let declaration = prop::option::of((
        prop::sample::select(vec![Token::Def, Token::Let]),
        prop::sample::select(vec!["x", "_value", "f"]).prop_map(str::to_owned),
    ));
    prop::collection::vec((declaration, values, any::<bool>()), 0..4).prop_map(|items| {
        let mut statements = Vec::<BlockStatementRecipe>::new();
        for (declaration, value, terminated) in items {
            // Only adjacent expression starts can extend the previous
            // value. Encode that boundary explicitly in these recipes.
            if declaration.is_none()
                && let Some(previous) = statements.last_mut()
            {
                previous.terminated = true;
            }
            statements.push(BlockStatementRecipe {
                declaration,
                value,
                terminated,
            });
        }
        PrimaryRecipe::Block(statements)
    })
}

fn expression_recipes() -> BoxedStrategy<ExpressionRecipe> {
    let empty_suffix = prop_oneof![
        Just(SuffixRecipe::Projection("field".into())),
        Just(SuffixRecipe::Call(Vec::new())),
    ];
    let leaf = (recipe_atoms(), prop::collection::vec(empty_suffix, 0..4))
        .prop_map(|(primary, suffixes)| ExpressionRecipe::Postfix(primary, suffixes));
    leaf.prop_recursive(4, 96, 8, |inner| {
        let items = prop::collection::vec(inner.clone(), 0..4);
        let primary = prop_oneof![
            recipe_atoms(),
            inner
                .clone()
                .prop_map(|item| PrimaryRecipe::Grouping(Box::new(item))),
            items.clone().prop_map(PrimaryRecipe::Tuple),
            block_recipes(inner.clone()),
            prop::collection::vec(
                (
                    prop::sample::select(vec!["x", "_field2", "forall"]),
                    inner.clone()
                ),
                0..4,
            )
            .prop_map(|fields| PrimaryRecipe::Record(
                fields
                    .into_iter()
                    .map(|(name, value)| (name.into(), value))
                    .collect()
            )),
        ];
        let suffix = prop_oneof![
            prop::sample::select(vec!["field", "_next2", "forall"])
                .prop_map(|name| SuffixRecipe::Projection(name.into())),
            items.clone().prop_map(SuffixRecipe::Call),
        ];
        prop_oneof![
            (primary, prop::collection::vec(suffix, 0..4))
                .prop_map(|(primary, suffixes)| ExpressionRecipe::Postfix(primary, suffixes)),
            inner.clone().prop_map(ExpressionRecipe::negate),
            (inner.clone(), binary_operators(), inner)
                .prop_map(|(left, op, right)| ExpressionRecipe::binary(left, op, right)),
        ]
    })
    .boxed()
}

fn binary_operators() -> impl Strategy<Value = Token> {
    prop::sample::select(
        BINARY_LEVELS
            .iter()
            .flat_map(|operators| operators.iter().map(|(_, token)| token.clone()))
            .collect::<Vec<_>>(),
    )
}

/// A bounded, unparenthesized chain oracle. Split at the rightmost weakest
/// infix, except in a power-only segment, where leading minus wraps the
/// whole segment and the first power splits off its base.
fn flat_chain_shape(
    operands: &[(usize, ExpressionRecipe)],
    operators: &[Token],
) -> ExpressionRecipe {
    let split = operators
        .iter()
        .enumerate()
        .rev()
        .filter(|(_, op)| **op != Token::Caret)
        .min_by_key(|(_, op)| reference_operator(op).unwrap().0);
    if let Some((index, op)) = split {
        return ExpressionRecipe::Binary(
            Box::new(flat_chain_shape(&operands[..=index], &operators[..index])),
            op.clone(),
            Box::new(flat_chain_shape(
                &operands[index + 1..],
                &operators[index + 1..],
            )),
        );
    }
    let (minuses, base) = &operands[0];
    let form = if operators.is_empty() {
        base.clone()
    } else {
        ExpressionRecipe::Binary(
            Box::new(base.clone()),
            Token::Caret,
            Box::new(flat_chain_shape(&operands[1..], &operators[1..])),
        )
    };
    (0..*minuses).fold(form, |form, _| ExpressionRecipe::Negation(Box::new(form)))
}

#[test]
fn postfix_chains_keep_a_flat_primary_and_source_ordered_suffixes() {
    let source = " /*lead*/ (foo, bar)(0) /*call*/ (x).field(a, b,)() //tail\n";
    let cst = checked(source);
    assert!(cst.diagnostics().is_empty());
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
    assert_eq!(cst.source().span(chain), cst.source().span(expression));
    assert_eq!(cst.source().slice(chain), source.strip_suffix(" //tail\n"));
    let forms: Vec<_> = cst
        .node(chain)
        .unwrap()
        .children()
        .iter()
        .copied()
        .filter(|id| cst.node(*id).is_some())
        .collect();
    assert_eq!(
        forms
            .iter()
            .map(|id| cst.node(*id).unwrap().kind())
            .collect::<Vec<_>>(),
        [
            CstKind::TupleExpression,
            CstKind::CallSuffix,
            CstKind::CallSuffix,
            CstKind::ProjectionSuffix,
            CstKind::CallSuffix,
            CstKind::CallSuffix,
        ]
    );
    for (id, count, text) in [
        (forms[0], 2, "(foo, bar)"),
        (forms[1], 1, "(0)"),
        (forms[2], 1, "(x)"),
        (forms[4], 2, "(a, b,)"),
        (forms[5], 0, "()"),
    ] {
        assert_eq!(cst.source().slice(id), Some(text));
        let group = cst.node(id).unwrap().children()[0];
        assert_eq!(
            cst.node(group)
                .unwrap()
                .children()
                .iter()
                .filter(|id| cst
                    .node(**id)
                    .is_some_and(|node| node.kind() == CstKind::Expression))
                .count(),
            count
        );
    }
    let projection = cst.node(forms[3]).unwrap();
    assert_eq!(projection.children().len(), 2);
    assert_eq!(cst.token(projection.children()[0]), Some(&Token::Dot));
    assert_eq!(
        cst.token(projection.children()[1]),
        Some(&Token::Identifier("field".into()))
    );
}

#[test]
fn every_primary_can_receive_calls_and_identifier_projections() {
    for primary in [
        "name", "42", "\"text\"", "()", "(name)", "(name,)", "{}", "{x: 1}",
    ] {
        for suffix in [
            ".field",
            ".field[T]",
            "(x, y,)",
            "(x, (y,z), (a,b),)",
            "().next()(i)(a)((b,c))",
        ] {
            let source = format!("{primary}{suffix}");
            assert!(checked(&source).diagnostics().is_empty(), "{source:?}");
        }
    }
    for source in [
        "foo()",
        "foo(())",
        "foo((a,b))",
        "foo\n/*gap*/.bar\n(x)\n(y)",
    ] {
        assert!(checked(source).diagnostics().is_empty(), "{source:?}");
    }
    for source in ["foo.0", "foo.def", "foo[,]"] {
        assert!(!checked(source).diagnostics().is_empty(), "{source:?}");
    }
}

#[test]
fn postfix_recovery_keeps_later_suffixes_elements_and_enclosing_delimiters() {
    for (source, focus) in [
        ("foo.", ""),
        ("foo.[a](b).next", "["),
        ("foo.0.bar", "0"),
        ("foo.def.bar", "def"),
    ] {
        let cst = checked(source);
        let errors = grammar_errors(&cst);
        assert_eq!(errors.len(), 1, "{source:?}");
        assert_eq!(errors[0].0, Expected::Item("identifier"));
        assert_eq!(&source[errors[0].1.range()], focus);
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        child(&cst, expression, CstKind::PostfixExpression).unwrap();
    }
    let cst = checked("foo(, a,, b,)(, c,, d,).tail");
    assert_eq!(
        grammar_errors(&cst)
            .iter()
            .map(|(expected, _)| *expected)
            .collect::<Vec<_>>(),
        [Expected::Item("expression"); 4]
    );
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
    for suffix in node_children(&cst, chain).into_iter().skip(1).take(2) {
        assert_eq!(cst.node(suffix).unwrap().kind(), CstKind::CallSuffix);
        let group = cst.node(suffix).unwrap().children()[0];
        assert_eq!(
            cst.node(group)
                .unwrap()
                .children()
                .iter()
                .filter(|id| cst
                    .node(**id)
                    .is_some_and(|node| node.kind() == CstKind::Expression))
                .count(),
            2
        );
        assert!(cst.node(group).unwrap().closing_delimiter().is_some());
    }
    child(&cst, chain, CstKind::ProjectionSuffix).unwrap();
    let cst = checked("foo([a).next");
    assert_eq!(cst.diagnostics().len(), 2);
    assert!(cst.diagnostics().iter().any(|diagnostic| matches!(
        diagnostic.kind,
        DiagnosticKind::MissingClosingDelimiter {
            delimiter: Delimiter::Bracket,
            ..
        }
    )));
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
    assert_eq!(
        cst.source()
            .slice(child(&cst, chain, CstKind::ProjectionSuffix).unwrap()),
        Some(".next")
    );
    let cst = checked("(foo., next)");
    assert_eq!(grammar_errors(&cst).len(), 1);
    assert_eq!(grammar_errors(&cst)[0].0, Expected::Item("identifier"));
}

#[test]
fn postfix_groups_share_expression_depth_but_flat_chains_do_not_accumulate_it() {
    let limit = crate::MAX_EXPRESSION_NESTING;
    for depth in [limit, limit + 1] {
        let source = format!("{}x{}", "f(".repeat(depth), ")".repeat(depth));
        let cst = checked(&source);
        assert_eq!(cst.diagnostics().len(), usize::from(depth > limit));
        if depth > limit {
            assert_eq!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::ExpressionNestingLimitExceeded { limit }
            );
            assert_eq!(
                cst.diagnostics()[0].span,
                Span {
                    start: limit * 2 + 1,
                    end: limit * 2 + 2
                }
            );
        }
    }
    let source = format!("f{}", "()().field".repeat(4096));
    let cst = checked(&source);
    assert!(cst.diagnostics().is_empty());
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
    assert_eq!(cst.node(chain).unwrap().children().len(), 1 + 3 * 4096);
}

#[test]
fn call_arguments_do_not_conflate_tuples_or_chained_calls() {
    let a = ExpressionRecipe::name("a");
    let b = ExpressionRecipe::name("b");
    let tuple = ExpressionRecipe::primary(PrimaryRecipe::Tuple(vec![a.clone(), b.clone()]));
    for (source, suffixes) in [
        ("foo()", vec![SuffixRecipe::Call(vec![])]),
        (
            "foo(())",
            vec![SuffixRecipe::Call(vec![ExpressionRecipe::primary(
                PrimaryRecipe::Tuple(vec![]),
            )])],
        ),
        (
            "foo(a,b,)",
            vec![SuffixRecipe::Call(vec![a.clone(), b.clone()])],
        ),
        ("foo((a,b))", vec![SuffixRecipe::Call(vec![tuple])]),
        (
            "foo(a)(b)",
            vec![SuffixRecipe::Call(vec![a]), SuffixRecipe::Call(vec![b])],
        ),
    ] {
        let cst = checked(source);
        assert!(cst.diagnostics().is_empty(), "{source:?}");
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let expected = ExpressionRecipe::Postfix(
            PrimaryRecipe::Atom(Token::Identifier("foo".into())),
            suffixes,
        );
        assert_eq!(expression_shape(&cst, expression), expected, "{source:?}");
    }
}

#[test]
fn postfix_trivia_and_original_group_identities_survive_nested_chains() {
    let source =
        " /*é🦀*/ foo /*dot*/ . //name\r\n field /*call*/ (x.y(z), (a,b),) /*call*/ (q()) //tail\n";
    let cst = checked(source);
    assert!(cst.diagnostics().is_empty());
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
    let forms = node_children(&cst, chain);
    assert_eq!(forms.len(), 4);
    assert_eq!(cst.source().slice(forms[0]), Some(" /*é🦀*/ foo"));
    assert_eq!(
        cst.source().slice(forms[1]),
        Some(" /*dot*/ . //name\r\n field")
    );
    assert_eq!(cst.source().slice(forms[2]), Some("(x.y(z), (a,b),)"));
    assert_eq!(cst.source().slice(forms[3]), Some("(q())"));
    let grouped = group(lex(source));
    for index in grouped.tokens().len()..grouped.source().span_count() {
        let id = grouped.source().id(index).unwrap();
        let original = grouped.node(id).unwrap();
        if !matches!(original.kind(), CstKind::Group(_)) {
            continue;
        }
        let wrappers: Vec<_> = (cst.tokens().len()..cst.source().span_count())
            .map(|index| cst.source().id(index).unwrap())
            .filter(|parent| cst.node(*parent).unwrap().children() == [id])
            .collect();
        assert_eq!(wrappers.len(), 1);
        assert_eq!(cst.source().span(wrappers[0]), grouped.source().span(id));
        assert_eq!(cst.source().span(id), grouped.source().span(id));
        let retained = cst.node(id).unwrap();
        assert_eq!(retained.kind(), original.kind());
        assert_eq!(retained.opening_delimiter(), original.opening_delimiter());
        assert_eq!(retained.closing_delimiter(), original.closing_delimiter());
    }
}

#[test]
fn malformed_postfix_lists_recover_each_element_without_losing_later_operations() {
    for (interior, expected, focus, items) in [
        (",", Expected::Item("expression"), ",", vec![]),
        ("a,,b", Expected::Item("expression"), ",", vec!["a", "b"]),
        (
            "a b,c",
            Expected::Token(&Token::Comma),
            "b",
            vec!["a", " b", "c"],
        ),
        (
            "a, <{hidden: x}>, b",
            Expected::Item("expression"),
            "<",
            vec!["a", " b"],
        ),
        (
            "a, <hidden, <x>>, b",
            Expected::Item("expression"),
            "<",
            vec!["a", " b"],
        ),
    ] {
        let source = format!("foo({interior}).tail()()");
        let cst = checked(&source);
        let errors = grammar_errors(&cst);
        assert_eq!(errors.len(), 1, "{source:?}");
        assert_eq!(errors[0].0, expected, "{source:?}");
        assert_eq!(&source[errors[0].1.range()], focus, "{source:?}");
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
        let forms = node_children(&cst, chain);
        assert_eq!(forms.len(), 5);
        assert_eq!(cst.node(forms[1]).unwrap().kind(), CstKind::CallSuffix);
        let group = cst.node(forms[1]).unwrap().children()[0];
        let retained: Vec<_> = node_children(&cst, group)
            .into_iter()
            .filter(|id| cst.node(*id).unwrap().kind() == CstKind::Expression)
            .map(|id| cst.source().slice(id).unwrap())
            .collect();
        assert_eq!(retained, items, "{source:?}");
        assert!(cst.node(group).unwrap().closing_delimiter().is_some());
        assert_eq!(cst.source().slice(forms[2]), Some(".tail"));
        assert_eq!(cst.source().slice(forms[3]), Some("()"));
        assert_eq!(cst.source().slice(forms[4]), Some("()"));
    }
}

#[test]
fn malformed_projection_recovery_retains_names_suffixes_and_scope_boundaries() {
    for (source, focus, suffixes) in [
        ("foo. /*é*/ 0 recovered(x)(y)", "0", 3),
        ("foo..bar", "..", 0),
        ("foo. .next()(i)", ".", 4),
        ("foo.(x)(i).next", "(", 4),
    ] {
        let cst = checked(source);
        let errors = grammar_errors(&cst);
        assert_eq!(errors.len(), 1, "{source:?}");
        let expected = if suffixes == 0 {
            Expected::EndOfInput
        } else {
            Expected::Item("identifier")
        };
        assert_eq!(errors[0].0, expected, "{source:?}");
        assert_eq!(&source[errors[0].1.range()], focus);
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        if suffixes == 0 {
            assert!(child(&cst, expression, CstKind::PostfixExpression).is_none());
        } else {
            let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
            assert_eq!(node_children(&cst, chain).len(), suffixes + 1);
        }
    }
    for source in ["f(x., next).tail", "(x.).tail", "(x., next).tail"] {
        let cst = checked(source);
        let errors = grammar_errors(&cst);
        assert_eq!(errors.len(), 1, "{source:?}");
        assert_eq!(errors[0].0, Expected::Item("identifier"));
        assert_eq!(
            &source[errors[0].1.range()],
            if source.contains(',') { "," } else { "" }
        );
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
        let forms = node_children(&cst, chain);
        assert_eq!(cst.source().slice(*forms.last().unwrap()), Some(".tail"));
    }
}

#[test]
fn postfix_delimiter_recovery_does_not_duplicate_grouping_diagnostics() {
    for (source, delimiter) in [
        ("foo(", Delimiter::Parenthesis),
        ("foo(x)(y", Delimiter::Parenthesis),
    ] {
        let cst = checked(source);
        assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
        assert!(matches!(cst.diagnostics()[0].kind,
            DiagnosticKind::MissingClosingDelimiter { delimiter: found, .. } if found == delimiter));
        assert!(grammar_errors(&cst).is_empty());
    }
    let cst = checked("foo(\"bad\\q\", {x.)");
    assert_eq!(cst.diagnostics().len(), 3);
    assert_eq!(
        cst.diagnostics()[0].kind,
        DiagnosticKind::UnsupportedEscape { character: 'q' }
    );
    assert!(matches!(
        cst.diagnostics()[1].kind,
        DiagnosticKind::MissingClosingDelimiter {
            delimiter: Delimiter::Brace,
            ..
        }
    ));
    assert_eq!(
        cst.diagnostics()[2].kind,
        DiagnosticKind::ExpectedSyntax {
            expected: Expected::Item("identifier")
        }
    );
    assert_eq!(cst.diagnostics()[1].span, cst.diagnostics()[2].span);
}

#[test]
fn postfix_recognition_preserves_the_borrowed_tree_and_enclosing_boundaries() {
    for text in [
        "foo.bar(x(i), (a,b))()(j).tail",
        "((a,b),).field()",
        "42()().field",
    ] {
        for boundary in [", next", "| next", "& next", "-> next", "= next"] {
            let source = format!("name = /*lead*/ {text} /*gap*/ {boundary}");
            let cst = group(lex(&source));
            let before = cst.tree(cst.root()).unwrap().to_string();
            let spans = cst.source().span_count();
            let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
            cursor.bump();
            cursor.expect(&Token::Equals).unwrap();
            let start = cursor.position();
            let mut events = vec![Event::Placeholder];
            let mut recovery = Recovery {
                depth: crate::MAX_TYPE_NESTING,
                expression_depth: 3,
                ..Recovery::default()
            };
            recovery.report(cursor.error(Expected::Item("earlier error")));
            let diagnostics = recovery.diagnostics.clone();
            parse_expression(&mut cursor, &mut events, &mut recovery).unwrap();
            assert_eq!(events[0], Event::Placeholder);
            assert_eq!(recovery.depth, crate::MAX_TYPE_NESTING);
            assert_eq!(recovery.expression_depth, 3);
            assert_eq!(recovery.diagnostics, diagnostics);
            let consumed: String = cursor
                .consumed_from(start)
                .iter()
                .map(|id| cst.source().slice(*id).unwrap())
                .collect();
            assert_eq!(consumed, format!(" /*lead*/ {text}"));
            let remaining: String = cursor
                .remaining()
                .iter()
                .map(|id| cst.source().slice(*id).unwrap())
                .collect();
            assert_eq!(remaining, format!(" /*gap*/ {boundary}"));
            assert_eq!(cst.source().span_count(), spans);
            assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);
        }
    }
}

/// Alternates every recursive expression group, including singleton tuples.
fn mixed_groups(depth: usize, inner: &str) -> String {
    (0..depth).rev().fold(inner.into(), |body, index| {
        let (open, close) = [
            ("(", ")"),
            ("(", ",)"),
            ("f(", ")"),
            ("{field:", "}"),
            ("{", ";}"),
        ][index % 5];
        format!("{open}{body}{close}")
    })
}

#[test]
fn mixed_expression_depth_rejections_are_atomic_and_restore_following_budgets() {
    let limit = crate::MAX_EXPRESSION_NESTING;
    for depth in [limit - 1, limit, limit + 1] {
        let source = mixed_groups(depth, "x.field");
        let cst = checked(&source);
        assert_eq!(cst.diagnostics().len(), usize::from(depth > limit));
    }
    for (inner, rejected) in [
        ("(, def)", "(, def)"),
        ("{, def}", "{, def}"),
        ("f(, def).tail", "(, def)"),
    ] {
        let source = mixed_groups(limit, inner);
        let grouped = group(lex(&source));
        let cst = checked(&source);
        assert_eq!(cst.diagnostics().len(), 1, "{inner:?}");
        assert_eq!(
            cst.diagnostics()[0].kind,
            DiagnosticKind::ExpressionNestingLimitExceeded { limit }
        );
        let id = (grouped.tokens().len()..grouped.source().span_count())
            .map(|index| grouped.source().id(index).unwrap())
            .find(|id| grouped.source().slice(*id) == Some(rejected))
            .unwrap();
        assert_eq!(
            cst.node(id).unwrap().children(),
            grouped.node(id).unwrap().children()
        );
        assert!(
            (cst.tokens().len()..cst.source().span_count())
                .map(|index| cst.source().id(index).unwrap())
                .any(|parent| cst.node(parent).unwrap().kind() == CstKind::Error
                    && cst.node(parent).unwrap().children() == [id])
        );
    }
    let source = mixed_groups(limit - 1, "f((def), next)(ok)().tail");
    let cst = checked(&source);
    assert_eq!(cst.diagnostics().len(), 1);
    assert_eq!(
        cst.diagnostics()[0].kind,
        DiagnosticKind::ExpressionNestingLimitExceeded { limit }
    );
    for (kind, text) in [
        (CstKind::IdentifierExpression, " next"),
        (CstKind::CallSuffix, "(ok)"),
        (CstKind::CallSuffix, "()"),
        (CstKind::ProjectionSuffix, ".tail"),
    ] {
        assert!(
            (cst.tokens().len()..cst.source().span_count())
                .map(|index| cst.source().id(index).unwrap())
                .any(|id| cst.node(id).unwrap().kind() == kind
                    && cst.source().slice(id) == Some(text)),
            "{kind:?} {text:?}"
        );
    }
}

#[test]
fn long_operator_chains_parse_and_build_without_recursive_depth_per_operator() {
    let count = 16_384;
    for (source, kind, spine_index) in [
        (
            format!("{}x", "x+".repeat(count)),
            CstKind::BinaryExpression,
            0,
        ),
        (
            format!("{}x", "x^".repeat(count)),
            CstKind::BinaryExpression,
            2,
        ),
        (
            format!("{}x", "-".repeat(count)),
            CstKind::UnaryExpression,
            1,
        ),
    ] {
        let cst = checked(&source);
        assert!(cst.diagnostics().is_empty());
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let mut id = cst.node(expression).unwrap().children()[0];
        for _ in 0..count {
            let node = cst.node(id).unwrap();
            assert_eq!(node.kind(), kind);
            id = node.children()[spine_index];
        }
        assert_eq!(cst.node(id).unwrap().kind(), CstKind::IdentifierExpression);
    }
}

#[test]
fn long_powers_with_negated_exponents_preserve_a_late_missing_operand() {
    let count = 4096;
    let inner = format!("x{}^ *", "^-x".repeat(count));
    let source = mixed_groups(crate::MAX_EXPRESSION_NESTING, &inner);
    let cst = checked(&source);
    let errors = grammar_errors(&cst);
    assert_eq!(errors.len(), 1);
    assert_eq!(errors[0].0, Expected::Item("expression"));
    assert_eq!(&source[errors[0].1.range()], "*");
    assert_eq!(cst.diagnostics().len(), 1);
    let powers = (cst.tokens().len()..cst.source().span_count())
        .filter_map(|index| cst.source().id(index))
        .filter(|id| cst.node(*id).unwrap().kind() == CstKind::BinaryExpression)
        .count();
    assert_eq!(powers, count + 1);
}

#[test]
fn excluded_operators_keep_their_tokens_without_forming_valid_expressions() {
    for (source, focus, token) in [
        ("+x", "+", Token::Plus),
        ("!x", "!", Token::Bang),
        ("x & y", "&", Token::Ampersand),
        ("x | y", "|", Token::Pipe),
        ("x << y", "<", Token::LessThan),
        ("x >> y", ">", Token::GreaterThan),
        ("~x", "~", Token::Invalid("~".into())),
    ] {
        let cst = checked(source);
        let errors = grammar_errors(&cst);
        assert_eq!(errors.len(), 1, "{source:?}");
        assert_eq!(&source[errors[0].1.range()], focus);
        assert!(cst.tokens().contains(&token));
    }
    assert!(checked("a ^ b").diagnostics().is_empty()); // Power, not XOR.
}

#[test]
fn operator_operands_share_the_existing_group_budget_and_restore_it_for_siblings() {
    let limit = crate::MAX_EXPRESSION_NESTING;
    for (depth, errors) in [(limit - 2, 0), (limit, 1)] {
        let source = mixed_groups(depth, "-f^({x: -value}) + next");
        let cst = checked(&source);
        assert_eq!(cst.diagnostics().len(), errors);
        if errors > 0 {
            assert_eq!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::ExpressionNestingLimitExceeded { limit },
            );
            let grouped = group(lex(&source));
            let rejected = (grouped.tokens().len()..grouped.source().span_count())
                .filter_map(|index| grouped.source().id(index))
                .find(|id| grouped.source().slice(*id) == Some("({x: -value})"))
                .unwrap();
            assert_eq!(
                cst.node(rejected).unwrap().children(),
                grouped.node(rejected).unwrap().children()
            );
        }
    }
    let source = mixed_groups(limit - 1, "x^(f(inner)) + (next)");
    let cst = checked(&source);
    assert_eq!(cst.diagnostics().len(), 1);
    assert_eq!(
        cst.diagnostics()[0].kind,
        DiagnosticKind::ExpressionNestingLimitExceeded { limit }
    );
    assert!(
        (cst.tokens().len()..cst.source().span_count())
            .filter_map(|index| cst.source().id(index))
            .any(
                |id| cst.node(id).unwrap().kind() == CstKind::ParenthesizedExpression
                    && cst.source().slice(id) == Some("(next)")
            )
    );
}

#[test]
fn bounded_short_streams_match_independent_expression_recognition() {
    let alphabet = ["x", "0", ".", "(", ")", "[", "]", ","];
    for length in 0..=4 {
        for mut code in 0..alphabet.len().pow(length) {
            let parts: Vec<_> = (0..length)
                .map(|_| {
                    let part = alphabet[code % alphabet.len()];
                    code /= alphabet.len();
                    part
                })
                .collect();
            checked(&parts.join(" "));
        }
    }
}

#[test]
fn bounded_record_streams_match_independent_expression_recognition() {
    let alphabet = ["x", ":", ",", "{", "}"];
    for length in 0..=6 {
        for mut code in 0..alphabet.len().pow(length) {
            let parts: Vec<_> = (0..length)
                .map(|_| {
                    let part = alphabet[code % alphabet.len()];
                    code /= alphabet.len();
                    part
                })
                .collect();
            checked(&parts.join(" "));
        }
    }
}

#[test]
fn bounded_block_streams_match_independent_expression_recognition() {
    let alphabet = ["x", "let", "def", "=", ";", ":", "(x)", "{;}"];
    for length in 0..=4 {
        for mut code in 0..alphabet.len().pow(length) {
            let items: Vec<_> = (0..length)
                .map(|_| {
                    let text = alphabet[code % alphabet.len()];
                    code /= alphabet.len();
                    text
                })
                .collect();
            checked(&format!("{{{}}}", items.join(" ")));
        }
    }
}

#[test]
fn primary_forms_preserve_identifiers_grouping_and_tuples() {
    for (text, kind, elements) in [
        ("unknown", CstKind::IdentifierExpression, 0),
        ("_name42", CstKind::IdentifierExpression, 0),
        ("(x)", CstKind::ParenthesizedExpression, 1),
        ("((x))", CstKind::ParenthesizedExpression, 1),
        ("()", CstKind::TupleExpression, 0),
        ("( /*empty*/ )", CstKind::TupleExpression, 0),
        ("(x,)", CstKind::TupleExpression, 1),
        ("(1, \"foo\", (bar, baz),)", CstKind::TupleExpression, 3),
        ("((x,),)", CstKind::TupleExpression, 1),
        ("((x,))", CstKind::ParenthesizedExpression, 1),
    ] {
        let source = format!(" /*lead*/ {text} //tail\n");
        let cst = checked(&source);
        assert!(cst.diagnostics().is_empty(), "{source:?}");
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let form = child(&cst, expression, kind).unwrap();
        assert_eq!(
            cst.source().slice(expression),
            Some(format!(" /*lead*/ {text}").as_str())
        );
        if kind == CstKind::IdentifierExpression {
            assert_eq!(cst.source().slice(form), cst.source().slice(expression));
            assert_eq!(cst.node(form).unwrap().children().len(), 4);
        } else {
            let group = cst.node(form).unwrap().children()[0];
            assert_eq!(cst.source().slice(form), Some(text));
            assert_eq!(cst.source().span(form), cst.source().span(group));
            let items = cst
                .node(group)
                .unwrap()
                .children()
                .iter()
                .filter(|id| {
                    cst.node(**id)
                        .is_some_and(|node| node.kind() == CstKind::Expression)
                })
                .count();
            assert_eq!(items, elements, "{text:?}");
        }
    }
}

#[test]
fn primary_group_recovery_keeps_local_commas_closers_and_later_elements() {
    for (text, kind, count, expected) in [
        (
            "(,)",
            CstKind::TupleExpression,
            0,
            Expected::Item("expression"),
        ),
        (
            "(x,,y)",
            CstKind::TupleExpression,
            2,
            Expected::Item("expression"),
        ),
        (
            "(x y)",
            CstKind::ParenthesizedExpression,
            1,
            Expected::EndOfInput,
        ),
        (
            "(x, <{value: 1}>, y)",
            CstKind::TupleExpression,
            2,
            Expected::Item("expression"),
        ),
    ] {
        let cst = checked(text);
        let errors = grammar_errors(&cst);
        assert_eq!(errors.len(), 1, "{text:?}");
        assert_eq!(errors[0].0, expected, "{text:?}");
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let form = child(&cst, expression, kind).unwrap();
        let group = cst.node(form).unwrap().children()[0];
        assert!(cst.node(group).unwrap().closing_delimiter().is_some());
        assert_eq!(
            cst.node(group)
                .unwrap()
                .children()
                .iter()
                .filter(|id| cst
                    .node(**id)
                    .is_some_and(|node| node.kind() == CstKind::Expression))
                .count(),
            count
        );
    }
    for text in ["(", "(x", "((x,"] {
        let cst = checked(text);
        assert!(grammar_errors(&cst).is_empty(), "{text:?}");
        assert!(
            cst.diagnostics()
                .iter()
                .any(|error| matches!(error.kind, DiagnosticKind::MissingClosingDelimiter { .. }))
        );
    }
}

#[test]
fn brackets_are_neither_primaries_nor_postfix_operations() {
    for source in [
        "[]",
        "[x]",
        "[x, y]",
        "f()[0]",
        "(obj.field)[T]",
        "obj.field[T][U]",
    ] {
        let cst = checked(source);
        let errors = grammar_errors(&cst);
        assert_eq!(errors.len(), 1, "{source:?}");
        let expected = if source.starts_with('[') {
            Expected::Item("expression")
        } else {
            Expected::EndOfInput
        };
        assert_eq!(errors[0].0, expected, "{source:?}");
        assert_eq!(&source[errors[0].1.range()], "[", "{source:?}");
        let error = child(&cst, cst.root(), CstKind::Error).unwrap();
        assert!(child(&cst, error, CstKind::Group(Delimiter::Bracket)).is_some());
    }
}

#[test]
fn typed_projections_own_their_arguments_and_compose_with_calls() {
    let source = "pkg[A]::make[B](x).get /*gap*/ [A | B, Map[K, V],](y, z).next[(C) -> D]";
    let cst = checked(source);
    assert!(cst.diagnostics().is_empty());
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
    let forms = node_children(&cst, chain);
    assert_eq!(
        forms
            .iter()
            .map(|id| cst.node(*id).unwrap().kind())
            .collect::<Vec<_>>(),
        [
            CstKind::NamePathExpression,
            CstKind::CallSuffix,
            CstKind::ProjectionSuffix,
            CstKind::CallSuffix,
            CstKind::ProjectionSuffix,
        ],
    );
    let grouped = group(lex(source));
    for (projection, name, text, types) in [
        (
            forms[2],
            "get",
            "[A | B, Map[K, V],]",
            &["A | B", " Map[K, V]"][..],
        ),
        (forms[4], "next", "[(C) -> D]", &["(C) -> D"][..]),
    ] {
        let children = cst.node(projection).unwrap().children();
        let significant: Vec<_> = children
            .iter()
            .copied()
            .filter(|id| !matches!(cst.token(*id), Some(Token::Trivia(_))))
            .collect();
        let [dot, field, list] = significant.as_slice() else {
            panic!("expected dot, field name, and type arguments");
        };
        assert_eq!(cst.token(*dot), Some(&Token::Dot));
        assert_eq!(cst.token(*field), Some(&Token::Identifier(name.into())));
        let bracket = bracket_group(&cst, *list);
        assert_eq!(cst.source().slice(*list), Some(text));
        assert_eq!(
            grouped.node(bracket).unwrap().kind(),
            CstKind::Group(Delimiter::Bracket)
        );
        let items = node_children(&cst, bracket);
        assert!(
            items
                .iter()
                .all(|id| cst.node(*id).unwrap().kind() == CstKind::Type)
        );
        assert_eq!(
            items
                .iter()
                .map(|id| cst.source().slice(*id).unwrap())
                .collect::<Vec<_>>(),
            types
        );
    }
    assert_eq!(
        group_shapes(&cst, forms[3]),
        [ExpressionRecipe::name("y"), ExpressionRecipe::name("z")]
    );
}

#[test]
fn malformed_projection_arguments_leave_later_suffixes_and_call_arguments() {
    for (projection, expected, types) in [
        (".field[]", Expected::Item("type"), &[][..]),
        (".field[A,, B]", Expected::Item("type"), &["A", " B"][..]),
        (
            ".field[A B]",
            Expected::Token(&Token::Comma),
            &["A", " B"][..],
        ),
    ] {
        let source = format!("f(obj{projection}(x).tail[T], next)");
        let cst = checked(&source);
        assert_eq!(cst.diagnostics().len(), 1, "{source}");
        assert_eq!(grammar_errors(&cst)[0].0, expected);
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let outer = child(&cst, expression, CstKind::PostfixExpression).unwrap();
        let call = child(&cst, outer, CstKind::CallSuffix).unwrap();
        let args = node_children(&cst, cst.node(call).unwrap().children()[0]);
        assert_eq!(args.len(), 2);
        assert_eq!(cst.source().slice(args[1]), Some(" next"));
        let chain = child(&cst, args[0], CstKind::PostfixExpression).unwrap();
        let suffixes = node_children(&cst, chain);
        let list = child(&cst, suffixes[1], CstKind::GenericArguments).unwrap();
        let items = node_children(&cst, bracket_group(&cst, list));
        assert_eq!(
            items
                .iter()
                .filter(|id| cst.node(**id).unwrap().kind() == CstKind::Type)
                .map(|id| cst.source().slice(*id).unwrap())
                .collect::<Vec<_>>(),
            types
        );
        assert_eq!(cst.node(suffixes[2]).unwrap().kind(), CstKind::CallSuffix);
        assert_eq!(cst.source().slice(suffixes[3]), Some(".tail[T]"));
    }

    let cst = checked("(obj.field[A).tail[T]");
    assert!(matches!(
        cst.diagnostics(),
        [error] if matches!(error.kind,
            DiagnosticKind::MissingClosingDelimiter { delimiter: Delimiter::Bracket, .. })
    ));
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
    let tail = child(&cst, chain, CstKind::ProjectionSuffix).unwrap();
    assert_eq!(cst.source().slice(tail), Some(".tail[T]"));
}

#[test]
fn type_arguments_require_a_real_projection_name() {
    let cst = checked("obj.[A, B].next[T]");
    assert_eq!(cst.diagnostics().len(), 1);
    assert_eq!(grammar_errors(&cst)[0].0, Expected::Item("identifier"));
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
    let forms = node_children(&cst, chain);
    assert_eq!(forms.len(), 3);
    let error = child(&cst, forms[1], CstKind::Error).unwrap();
    assert!(child(&cst, error, CstKind::Group(Delimiter::Bracket)).is_some());
    assert!(child(&cst, forms[1], CstKind::GenericArguments).is_none());
    assert!(child(&cst, forms[2], CstKind::GenericArguments).is_some());
}

#[test]
fn static_names_have_flat_segments_with_original_type_argument_groups() {
    let source = " /*lead*/ foo /*gap*/ [A | B, Map[K, V],] :: mid::bar[(C) -> D].corge(x)";
    let cst = checked(source);
    assert!(cst.diagnostics().is_empty());
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
    let forms = node_children(&cst, chain);
    assert_eq!(
        forms
            .iter()
            .map(|id| cst.node(*id).unwrap().kind())
            .collect::<Vec<_>>(),
        [
            CstKind::NamePathExpression,
            CstKind::ProjectionSuffix,
            CstKind::CallSuffix
        ]
    );
    let path = cst.node(forms[0]).unwrap();
    let segments = node_children(&cst, forms[0]);
    let grouped = group(lex(source));
    for (segment, (text, arguments)) in segments.iter().zip([
        (
            " /*lead*/ foo /*gap*/ [A | B, Map[K, V],]",
            &["A | B", " Map[K, V]"][..],
        ),
        (" mid", &[][..]),
        ("bar[(C) -> D]", &["(C) -> D"][..]),
    ]) {
        assert_eq!(cst.node(*segment).unwrap().kind(), CstKind::NameSegment);
        assert_eq!(cst.source().slice(*segment), Some(text));
        if arguments.is_empty() {
            assert!(child(&cst, *segment, CstKind::GenericArguments).is_none());
            continue;
        }
        let list = child(&cst, *segment, CstKind::GenericArguments).unwrap();
        let bracket = bracket_group(&cst, list);
        let original = grouped.node(bracket).unwrap();
        assert_eq!(original.kind(), CstKind::Group(Delimiter::Bracket));
        assert_eq!(
            cst.node(bracket).unwrap().opening_delimiter(),
            original.opening_delimiter()
        );
        assert_eq!(
            cst.node(bracket).unwrap().closing_delimiter(),
            original.closing_delimiter()
        );
        let types = node_children(&cst, bracket);
        assert!(
            types
                .iter()
                .all(|id| cst.node(*id).unwrap().kind() == CstKind::Type)
        );
        assert_eq!(
            types
                .iter()
                .map(|id| cst.source().slice(*id).unwrap())
                .collect::<Vec<_>>(),
            arguments
        );
    }
    assert_eq!(segments.len(), 3);
    assert_eq!(
        path.children()
            .iter()
            .filter(|id| cst.token(**id) == Some(&Token::ColonColon))
            .count(),
        2
    );
}

#[test]
fn names_accept_arguments_on_every_segment_and_keep_comparison_syntax() {
    for source in [
        "foo[A, Blah]::bar[Qux]",
        "a[A]::b[B]::c[C,]",
        "f[T]",
        "a::b",
    ] {
        let cst = checked(source);
        assert!(cst.diagnostics().is_empty(), "{source}");
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let path = child(&cst, expression, CstKind::NamePathExpression).unwrap();
        assert_eq!(cst.source().slice(path), Some(source));
    }
    let cst = checked("f[A] < a::b > c");
    assert!(cst.diagnostics().is_empty());
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let greater = child(&cst, expression, CstKind::BinaryExpression).unwrap();
    let less = child(&cst, greater, CstKind::BinaryExpression).unwrap();
    assert_eq!(cst.source().slice(less), Some("f[A] < a::b"));

    for source in ["f()::x", "obj.field::x", "obj.field[T]::x", "(obj)::x"] {
        let cst = checked(source);
        assert_eq!(
            grammar_errors(&cst)
                .iter()
                .map(|error| error.0)
                .collect::<Vec<_>>(),
            [Expected::EndOfInput],
            "{source}"
        );
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let error = child(&cst, cst.root(), CstKind::Error).unwrap();
        assert!(cst.source().slice(error).unwrap().starts_with("::"));
        assert!(
            child(&cst, expression, CstKind::NamePathExpression).is_none(),
            "{source}"
        );
    }
}

#[test]
fn type_argument_commas_do_not_classify_value_parentheses_or_split_call_arguments() {
    for (source, kind, count) in [
        ("(f[A, B](x))", CstKind::ParenthesizedExpression, 1),
        ("(obj.field[A, B])", CstKind::ParenthesizedExpression, 1),
        ("(f[A, B](x), y[C, D])", CstKind::TupleExpression, 2),
        ("f(g[A, B], h[C, D])", CstKind::CallSuffix, 2),
    ] {
        let cst = checked(source);
        assert!(cst.diagnostics().is_empty(), "{source}");
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let parent = child(&cst, expression, CstKind::PostfixExpression).unwrap_or(expression);
        let wrapper = child(&cst, parent, kind).unwrap();
        let group = cst.node(wrapper).unwrap().children()[0];
        let items = node_children(&cst, group);
        assert_eq!(items.len(), count, "{source}");
        assert!(
            items
                .iter()
                .all(|id| cst.node(*id).unwrap().kind() == CstKind::Expression)
        );
    }
}

#[test]
fn missing_path_segments_recover_without_stealing_later_syntax() {
    for (source, expected, parts) in [
        ("a::", "", vec![(CstKind::NameSegment, "a")]),
        (
            "a::::b",
            "::",
            vec![(CstKind::NameSegment, "a"), (CstKind::NameSegment, "b")],
        ),
        (
            "a:: @ b[T]",
            "@",
            vec![
                (CstKind::NameSegment, "a"),
                (CstKind::Error, " @"),
                (CstKind::NameSegment, " b[T]"),
            ],
        ),
    ] {
        let cst = checked(source);
        let errors = grammar_errors(&cst);
        assert_eq!(errors.len(), 1, "{source}");
        assert_eq!(errors[0].0, Expected::Item("identifier"));
        assert_eq!(&source[errors[0].1.range()], expected);
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let path = child(&cst, expression, CstKind::NamePathExpression).unwrap();
        let actual = node_children(&cst, path)
            .into_iter()
            .map(|id| {
                (
                    cst.node(id).unwrap().kind(),
                    cst.source().slice(id).unwrap(),
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(actual, parts);
    }

    let source = "f(a:: @ .tail(x) < rhs, b::(y), c::, d:: < rhs, next)";
    let cst = checked(source);
    assert_eq!(grammar_errors(&cst).len(), 4);
    assert!(
        grammar_errors(&cst)
            .iter()
            .all(|error| error.0 == Expected::Item("identifier"))
    );
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
    let call = child(&cst, chain, CstKind::CallSuffix).unwrap();
    let items = node_children(&cst, cst.node(call).unwrap().children()[0]);
    assert_eq!(
        items
            .iter()
            .map(|id| cst.source().slice(*id).unwrap())
            .collect::<Vec<_>>(),
        [
            "a:: @ .tail(x) < rhs",
            " b::(y)",
            " c::",
            " d:: < rhs",
            " next",
        ]
    );
    let binary = child(&cst, items[0], CstKind::BinaryExpression).unwrap();
    let projected = child(&cst, binary, CstKind::PostfixExpression).unwrap();
    assert!(child(&cst, projected, CstKind::ProjectionSuffix).is_some());
    let called = child(&cst, items[1], CstKind::PostfixExpression).unwrap();
    assert!(child(&cst, called, CstKind::CallSuffix).is_some());
    let comparison = child(&cst, items[3], CstKind::BinaryExpression).unwrap();
    let lhs = child(&cst, comparison, CstKind::NamePathExpression).unwrap();
    assert_eq!(cst.source().slice(lhs), Some(" d::"));
}

#[test]
fn missing_path_segments_leave_later_record_fields_and_statements() {
    let cst = checked("{bad: a:: @ next: 2, last: 3}");
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let record = child(&cst, expression, CstKind::RecordExpression).unwrap();
    let fields = node_children(&cst, cst.node(record).unwrap().children()[0]);
    assert_eq!(
        fields
            .iter()
            .map(|id| cst.source().slice(*id).unwrap())
            .collect::<Vec<_>>(),
        ["bad: a:: @", " next: 2", " last: 3"]
    );
    assert_eq!(
        grammar_errors(&cst)
            .iter()
            .map(|error| error.0)
            .collect::<Vec<_>>(),
        [Expected::Item("identifier"), Expected::Token(&Token::Comma)]
    );

    let source = "a:: @ let x = b:: def y = c:: type T = D; y;";
    let cst = assert_parse_with(source, crate::parse_source_file);
    let list = child(&cst, cst.root(), CstKind::StatementList).unwrap();
    assert_eq!(
        node_children(&cst, list)
            .iter()
            .map(|id| cst.source().slice(*id).unwrap())
            .collect::<Vec<_>>(),
        ["a:: @", " let x = b::", " def y = c::", " type T = D", " y"]
    );
    assert_eq!(
        grammar_errors(&cst)
            .iter()
            .map(|error| error.0)
            .collect::<Vec<_>>(),
        [Expected::Item("identifier"); 3]
    );
}

#[test]
fn malformed_type_arguments_recover_inside_their_brackets() {
    for (source, expected) in [
        ("f[]::g[T](x)", Expected::Item("type")),
        ("f[A,, B]::g[T](x)", Expected::Item("type")),
        ("f[A B]::g[T](x)", Expected::Token(&Token::Comma)),
    ] {
        let cst = checked(source);
        assert_eq!(cst.diagnostics().len(), 1, "{source}");
        assert_eq!(grammar_errors(&cst)[0].0, expected);
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
        let path = child(&cst, chain, CstKind::NamePathExpression).unwrap();
        let segments = node_children(&cst, path);
        assert_eq!(segments.len(), 2);
        assert_eq!(cst.source().slice(segments[1]), Some("g[T]"));
        let arguments = child(&cst, segments[0], CstKind::GenericArguments).unwrap();
        let types = node_children(&cst, bracket_group(&cst, arguments))
            .into_iter()
            .filter(|id| cst.node(*id).unwrap().kind() == CstKind::Type)
            .map(|id| cst.source().slice(id).unwrap())
            .collect::<Vec<_>>();
        assert_eq!(
            types,
            if source.contains("[]") {
                vec![]
            } else {
                vec!["A", " B"]
            }
        );
        assert!(child(&cst, chain, CstKind::CallSuffix).is_some());
    }
    let cst = checked("(f[A).tail");
    assert!(grammar_errors(&cst).is_empty());
    assert!(matches!(cst.diagnostics(), [error] if matches!(error.kind,
        DiagnosticKind::MissingClosingDelimiter { delimiter: Delimiter::Bracket, .. })));
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
    assert!(child(&cst, chain, CstKind::ProjectionSuffix).is_some());
}

#[test]
fn value_paths_are_flat_and_type_arguments_have_a_separate_restored_budget() {
    let width = 4096;
    let cst = checked(&format!("{}x", "x[T]::".repeat(width - 1)));
    assert!(cst.diagnostics().is_empty());
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let path = child(&cst, expression, CstKind::NamePathExpression).unwrap();
    assert_eq!(node_children(&cst, path).len(), width);

    let limit = crate::MAX_TYPE_NESTING;
    let expression_depth = crate::MAX_EXPRESSION_NESTING;
    let source = format!(
        "{}f[{}T{}]::next[U]{}",
        "(".repeat(expression_depth),
        "A[".repeat(limit),
        "]".repeat(limit),
        ")".repeat(expression_depth)
    );
    let cst = checked(&source);
    assert_eq!(cst.diagnostics().len(), 1);
    assert_eq!(
        cst.diagnostics()[0].kind,
        DiagnosticKind::TypeNestingLimitExceeded { limit }
    );
    let path = crate::parser::tests::grammar_nodes(&cst)
        .into_iter()
        .find(|id| cst.node(*id).unwrap().kind() == CstKind::NamePathExpression)
        .unwrap();
    let next = node_children(&cst, path)[1];
    assert!(child(&cst, next, CstKind::GenericArguments).is_some());
}

#[test]
fn projection_arguments_use_the_type_budget_even_at_max_expression_depth() {
    let limit = crate::MAX_TYPE_NESTING;
    let expression_depth = crate::MAX_EXPRESSION_NESTING;
    let source = format!(
        "{}obj.field[{}T{}].next[U]{}",
        "(".repeat(expression_depth),
        "A[".repeat(limit),
        "]".repeat(limit),
        ")".repeat(expression_depth)
    );
    let cst = checked(&source);
    assert_eq!(cst.diagnostics().len(), 1);
    assert_eq!(
        cst.diagnostics()[0].kind,
        DiagnosticKind::TypeNestingLimitExceeded { limit }
    );
    let projections: Vec<_> = crate::parser::tests::grammar_nodes(&cst)
        .into_iter()
        .filter(|id| cst.node(*id).unwrap().kind() == CstKind::ProjectionSuffix)
        .collect();
    assert_eq!(projections.len(), 2);
    assert!(child(&cst, projections[1], CstKind::GenericArguments).is_some());
}

#[test]
fn unsupported_brackets_stay_atomic_in_call_recovery() {
    let source = "f([a, b], next).tail";
    let grouped = group(lex(source));
    let cst = checked(source);
    assert_eq!(grammar_errors(&cst).len(), 1);
    let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
    let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
    let call = child(&cst, chain, CstKind::CallSuffix).unwrap();
    let parens = cst.node(call).unwrap().children()[0];
    let error = child(&cst, parens, CstKind::Error).unwrap();
    let brackets = child(&cst, error, CstKind::Group(Delimiter::Bracket)).unwrap();
    assert_eq!(
        cst.node(brackets).unwrap().children(),
        grouped.node(brackets).unwrap().children()
    );
    let next = child(&cst, parens, CstKind::Expression).unwrap();
    assert_eq!(cst.source().slice(next), Some(" next"));
    assert!(child(&cst, chain, CstKind::ProjectionSuffix).is_some());
}

#[test]
fn expression_groups_have_an_independent_restored_nesting_budget() {
    let limit = crate::MAX_EXPRESSION_NESTING;
    for depth in [limit, limit + 1, 4096] {
        let source = format!("{}x{}", "(".repeat(depth), ")".repeat(depth));
        let cst = checked(&source);
        assert_eq!(cst.diagnostics().len(), usize::from(depth > limit));
        if depth > limit {
            assert_eq!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::ExpressionNestingLimitExceeded { limit }
            );
            assert_eq!(
                cst.diagnostics()[0].span,
                Span {
                    start: limit,
                    end: limit + 1
                }
            );
        }
    }
    let nested = format!("{}x{}", "(".repeat(limit - 1), ")".repeat(limit - 1));
    let cst = checked(&format!("({nested}, {nested}, y)"));
    assert!(cst.diagnostics().is_empty());
    let source = format!("({}x{}, y)", "(".repeat(limit), ")".repeat(limit));
    let cst = checked(&source);
    assert_eq!(cst.diagnostics().len(), 1);
    assert!(
        cst.tree(cst.root())
            .unwrap()
            .to_string()
            .contains("Identifier \"y\"")
    );

    let cst = group(lex("(x)"));
    let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
    let mut events = Vec::new();
    let mut recovery = Recovery {
        depth: crate::MAX_TYPE_NESTING,
        ..Recovery::default()
    };
    parse_expression(&mut cursor, &mut events, &mut recovery).unwrap();
    assert!(recovery.diagnostics.is_empty());
    assert_eq!(recovery.depth, crate::MAX_TYPE_NESTING);
    assert_eq!(recovery.expression_depth, 0);
}

/// Checks exact payloads and byte spans independently of numeric conversion.
fn assert_literal(cst: &Cst, expected: &Token, leading: &str, trailing: &str) {
    let (expression, literal, token) = literal_ids(cst);
    let text = spelling(expected);
    assert_eq!(cst.token(token), Some(expected));
    assert_eq!(
        cst.node(literal).unwrap().kind(),
        if matches!(expected, Token::StringLiteral(_)) {
            CstKind::StringLiteralExpression
        } else {
            CstKind::NumericLiteralExpression
        }
    );
    assert_eq!(
        cst.source().span(token),
        Some(Span {
            start: leading.len(),
            end: leading.len() + text.len(),
        })
    );
    assert_eq!(cst.source().slice(token), Some(text));
    assert_eq!(
        cst.source().slice(expression),
        Some(format!("{leading}{text}").as_str())
    );
    assert_eq!(cst.source().span(expression), cst.source().span(literal));
    let root = cst.node(cst.root()).unwrap();
    assert_eq!(root.children()[0], expression);
    let suffix: String = root.children()[1..]
        .iter()
        .map(|id| {
            assert!(matches!(cst.token(*id), Some(Token::Trivia(_))));
            cst.source().slice(*id).unwrap()
        })
        .collect();
    assert_eq!(suffix, trailing);
}

#[test]
fn numeric_expression_variants_preserve_zeros_signs_and_unbounded_spellings() {
    for (texts, make) in [
        (
            &["0", "000", "0042", "123456789012345678901234567890"][..],
            NumericLiteral::Integer as fn(String) -> NumericLiteral,
        ),
        (
            &[
                "0.0",
                "001.0200",
                "000.000",
                "12345678901234567890.0000000001",
            ],
            NumericLiteral::Decimal,
        ),
    ] {
        for text in texts {
            let expected = Token::NumericLiteral(make((*text).into()));
            let source = format!(" /*é🦀*/ {text} //tail\r\n");
            let cst = checked(&source);
            assert!(cst.diagnostics().is_empty(), "{source:?}");
            assert_literal(&cst, &expected, " /*é🦀*/ ", " //tail\r\n");
        }
    }
    let digits = "9".repeat(4096);
    for expected in [
        Token::NumericLiteral(NumericLiteral::Integer(digits.clone())),
        Token::NumericLiteral(NumericLiteral::Decimal(format!("{digits}.{digits}"))),
    ] {
        let cst = checked(spelling(&expected));
        assert!(cst.diagnostics().is_empty());
        assert_literal(&cst, &expected, "", "");
    }
    for text in [
        "-0".into(),
        "-0042".into(),
        "-0.0".into(),
        "-000.000".into(),
        "0/0".into(),
        "1/0".into(),
        "-0/00".into(),
        "002/004".into(),
        "-123/456".into(),
        "99999999999999999999/000".into(),
        format!("-{digits}.{digits}"),
        format!("{digits}/0"),
    ] {
        let mut expected = Vec::new();
        let unsigned = if let Some(unsigned) = text.strip_prefix('-') {
            expected.push(Token::Minus);
            unsigned
        } else {
            text.as_str()
        };
        if let Some((numerator, denominator)) = unsigned.split_once('/') {
            expected.extend([
                Token::NumericLiteral(NumericLiteral::Integer(numerator.into())),
                Token::Slash,
                Token::NumericLiteral(NumericLiteral::Integer(denominator.into())),
            ]);
        } else {
            expected.push(Token::NumericLiteral(if unsigned.contains('.') {
                NumericLiteral::Decimal(unsigned.into())
            } else {
                NumericLiteral::Integer(unsigned.into())
            }));
        }
        let source = format!(" /*é🦀*/ {text} //tail\r\n");
        let cst = checked(&source);
        assert!(cst.diagnostics().is_empty(), "{source:?}");
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        child(
            &cst,
            expression,
            if unsigned.contains('/') {
                CstKind::BinaryExpression
            } else {
                CstKind::UnaryExpression
            },
        )
        .unwrap();
        let actual: Vec<_> = cst
            .leaves(expression)
            .unwrap()
            .filter_map(|id| cst.token(id))
            .filter(|token| !matches!(token, Token::Trivia(_)))
            .cloned()
            .collect();
        assert_eq!(actual, expected);
        assert_eq!(
            cst.source().slice(expression),
            Some(format!(" /*é🦀*/ {text}").as_str())
        );
    }
}

#[test]
fn string_expression_spelling_is_not_decoded_or_parsed_as_delimiters() {
    for text in [
        r#""""#,
        r#""\"\\\n\r\t\0""#,
        "\"é🦀\0\t[]{}()<>\"",
        r#""// /*nested*/ [ { ( -> | & 1/0""#,
    ] {
        for (leading, trailing) in [
            ("", ""),
            ("/*outer /*inner*/ */\r\n", "/*tail*/"),
            ("//lead\r\n \t", " //tail\n"),
        ] {
            let cst = checked(&format!("{leading}{text}{trailing}"));
            assert!(cst.diagnostics().is_empty());
            assert_literal(&cst, &Token::StringLiteral(text.into()), leading, trailing);
            assert!(!cst.tree(cst.root()).unwrap().to_string().contains("Group("));
        }
    }
}

#[test]
fn unsupported_numeric_spellings_diagnose_the_first_unconsumed_or_invalid_token() {
    for (source, expected, focus, retained) in [
        ("1e3", Expected::EndOfInput, "e3", "1"),
        ("0x10", Expected::EndOfInput, "x10", "0"),
        ("1_000", Expected::EndOfInput, "_000", "1"),
        ("1.", Expected::Item("identifier"), "", "1"),
        ("1/", Expected::Item("expression"), "", "1"),
        ("+1", Expected::Item("expression"), "+", "1"),
        (".5", Expected::Item("expression"), ".", "5"),
    ] {
        let cst = checked(source);
        let errors = grammar_errors(&cst);
        assert_eq!(errors.len(), 1, "{source:?}");
        assert_eq!(errors[0].0, expected, "{source:?}");
        assert_eq!(&source[errors[0].1.range()], focus, "{source:?}");
        let (_, _, token) = literal_ids(&cst);
        assert_eq!(cst.source().slice(token), Some(retained), "{source:?}");
    }
    for source in [
        "1//comment",
        "1/*comment*/",
        "-1/2//comment",
        "1/**///comment",
    ] {
        assert!(checked(source).diagnostics().is_empty(), "{source:?}");
    }
}

#[test]
fn extra_input_is_one_error_region_and_does_not_create_a_second_expression() {
    for (first, suffix, focus) in [
        ("42", "43", "43"),
        ("\"a\"", "\"b\"", "\"b\""),
        ("1.0", "\nlet next = 2", "let"),
        ("42", "{x: 3}", "{"),
        ("42", "-> 3", "->"),
        ("42", "::<3>", "::"),
    ] {
        let source = format!("{first} /*gap*/ {suffix} //tail\n");
        let cst = checked(&source);
        let errors = grammar_errors(&cst);
        assert_eq!(errors.len(), 1, "{source:?}");
        assert_eq!(errors[0].0, Expected::EndOfInput);
        assert_eq!(&source[errors[0].1.range()], focus);
        let (expression, _, token) = literal_ids(&cst);
        assert_eq!(cst.source().slice(token), Some(first));
        let error = child(&cst, cst.root(), CstKind::Error).unwrap();
        assert_eq!(
            cst.source().slice(error),
            Some(format!(" /*gap*/ {suffix} //tail\n").as_str())
        );
        assert_eq!(
            cst.node(cst.root()).unwrap().children(),
            &[expression, error]
        );
    }
}

#[test]
fn initial_recovery_skips_group_interiors_and_nested_angle_text() {
    for (source, skipped, retained) in [
        (
            "<{name: (1, 2), value: [3]}> 5",
            "<{name: (1, 2), value: [3]}>",
            Some("5"),
        ),
        ("<1, <2>> -3.0", "<1, <2>>", Some("3.0")),
        ("<{x: <1}> \"ok\"", "<{x: <1}>", Some("\"ok\"")),
        ("def = \"value\"", "def =", Some("\"value\"")),
        ("<{x: (1, 2)}>", "<{x: (1, 2)}>", None),
        ("<1, 2 3", "<1, 2 3", None),
    ] {
        let cst = checked(source);
        let errors = grammar_errors(&cst);
        assert_eq!(errors.len(), 1, "{source:?}");
        assert_eq!(errors[0].0, Expected::Item("expression"));
        assert_eq!(errors[0].1.start, 0);
        let error = child(&cst, cst.root(), CstKind::Error).unwrap();
        assert_eq!(cst.source().slice(error), Some(skipped));
        if let Some(retained) = retained {
            let (_, _, token) = literal_ids(&cst);
            assert_eq!(cst.source().slice(token), Some(retained));
        } else {
            assert!(child(&cst, cst.root(), CstKind::Expression).is_none());
        }
    }
}

#[test]
fn physical_line_endings_end_malformed_strings_without_consuming_following_literals() {
    for ending in ["\n", "\r", "\r\n"] {
        for text in ["\"é", "\"é\\"] {
            let source = format!("{text}{ending}42");
            let cst = checked(&source);
            let errors = cst.diagnostics();
            assert_eq!(errors.len(), 2);
            assert_eq!(
                errors[0].kind,
                DiagnosticKind::UnterminatedString {
                    opening: Span { start: 0, end: 1 }
                }
            );
            assert_eq!(
                errors[0].span,
                Span {
                    start: text.len(),
                    end: text.len()
                }
            );
            assert_eq!(
                errors[1].kind,
                DiagnosticKind::ExpectedSyntax {
                    expected: Expected::EndOfInput
                }
            );
            assert_eq!(
                errors[1].span,
                Span {
                    start: text.len() + ending.len(),
                    end: source.len()
                }
            );
            let (_, _, token) = literal_ids(&cst);
            assert_eq!(cst.token(token), Some(&Token::StringLiteral(text.into())));
            let error = child(&cst, cst.root(), CstKind::Error).unwrap();
            assert_eq!(
                cst.source().slice(error),
                Some(format!("{ending}42").as_str())
            );
        }
    }
    let source = r#""é\🦀\q""#;
    let cst = checked(source);
    assert_eq!(cst.diagnostics().len(), 2);
    for (error, character, escape) in [
        (cst.diagnostics()[0], '🦀', "\\🦀"),
        (cst.diagnostics()[1], 'q', "\\q"),
    ] {
        assert_eq!(error.kind, DiagnosticKind::UnsupportedEscape { character });
        assert_eq!(&source[error.span.range()], escape);
    }
    assert!(grammar_errors(&cst).is_empty());
}

#[test]
fn expression_diagnostics_merge_lexical_grouping_and_grammar_ties_in_stage_order() {
    let source = "@ 1 )";
    let cst = checked(source);
    let errors = cst.diagnostics();
    assert_eq!(errors.len(), 4);
    assert_eq!(
        errors[0].kind,
        DiagnosticKind::UnrecognizedCharacter { character: '@' }
    );
    assert_eq!(
        errors[1].kind,
        DiagnosticKind::ExpectedSyntax {
            expected: Expected::Item("expression")
        }
    );
    assert_eq!(errors[0].span, errors[1].span);
    assert_eq!(
        errors[2].kind,
        DiagnosticKind::UnexpectedClosingDelimiter {
            delimiter: Delimiter::Parenthesis
        }
    );
    assert_eq!(
        errors[3].kind,
        DiagnosticKind::ExpectedSyntax {
            expected: Expected::EndOfInput
        }
    );
    assert_eq!(errors[2].span, errors[3].span);
    assert_eq!(&source[errors[3].span.range()], ")");

    let cst = checked("/*");
    assert_eq!(cst.diagnostics().len(), 2);
    assert!(matches!(
        cst.diagnostics()[0].kind,
        DiagnosticKind::UnterminatedBlockComment { .. }
    ));
    assert_eq!(
        cst.diagnostics()[1].kind,
        DiagnosticKind::ExpectedSyntax {
            expected: Expected::Item("expression")
        }
    );
    assert_eq!(cst.diagnostics()[0].span, cst.diagnostics()[1].span);
}

#[test]
fn literal_recognition_leaves_punctuation_and_existing_recovery_state_untouched() {
    for text in ["\"é\"", "-42", "001.0200", "-1/0", "\"bad\\q\""] {
        for suffix in [", next", "| next", "& next", "-> next", "= next"] {
            let source = format!(" /*lead*/ {text} /*gap*/ {suffix}");
            let cst = group(lex(&source));
            let before = cst.tree(cst.root()).unwrap().to_string();
            let spans = cst.source().span_count();
            let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
            let mut events = vec![Event::Placeholder];
            let mut recovery = Recovery {
                depth: crate::MAX_TYPE_NESTING,
                ..Recovery::default()
            };
            let seed = cursor.error(Expected::Item("earlier error"));
            recovery.report(seed);
            let diagnostics = recovery.diagnostics.clone();
            assert!(starts_expression(&cursor));
            parse_expression(&mut cursor, &mut events, &mut recovery).unwrap();
            assert_eq!(events[0], Event::Placeholder);
            let expected_events =
                6 + usize::from(text.starts_with('-')) + if text.contains('/') { 4 } else { 0 };
            assert_eq!(events.len(), expected_events);
            assert_eq!(recovery.depth, crate::MAX_TYPE_NESTING);
            assert_eq!(recovery.diagnostics, diagnostics);
            let consumed: String = cursor
                .consumed_from(0)
                .iter()
                .map(|id| cst.source().slice(*id).unwrap())
                .collect();
            assert_eq!(consumed, format!(" /*lead*/ {text}"));
            let remaining: String = cursor
                .remaining()
                .iter()
                .map(|id| cst.source().slice(*id).unwrap())
                .collect();
            assert_eq!(remaining, format!(" /*gap*/ {suffix}"));
            assert_eq!(cst.source().span_count(), spans);
            assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);
        }
    }
}

#[test]
fn scalar_literals_get_expression_and_literal_nodes_with_leading_trivia() {
    for (literal, kind) in [
        ("\"ok\"", CstKind::StringLiteralExpression),
        ("42", CstKind::NumericLiteralExpression),
        ("-001.0200", CstKind::UnaryExpression),
        ("-123/000", CstKind::BinaryExpression),
    ] {
        let source = format!(" /*lead*/ {literal} //tail\n");
        let cst = checked(&source);
        assert!(cst.diagnostics().is_empty(), "{source:?}");
        let expression = cst.node(cst.root()).unwrap().children()[0];
        let node = cst.node(expression).unwrap();
        assert_eq!(node.kind(), CstKind::Expression);
        assert_eq!(node.children().len(), 1);
        let value = node.children()[0];
        assert_eq!(cst.node(value).unwrap().kind(), kind);
        assert_eq!(
            cst.source().slice(expression),
            Some(format!(" /*lead*/ {literal}").as_str())
        );
        assert_eq!(cst.source().span(expression), cst.source().span(value));
    }
    let cst = checked(" /*lead*/ 42 //tail\n");
    let rendered = cst.tree(cst.root()).unwrap().to_string();
    assert!(rendered.starts_with("Root\n  Expression\n    NumericLiteralExpression\n"));
}

#[test]
fn empty_or_trivia_only_input_reports_missing_expression_without_a_node() {
    for source in [
        "",
        " \t\r\n",
        "// comment",
        "/*é🦀*/",
        " /*outer /*inner*/ */ \n",
        "/* unterminated",
        " \n /* outer /* inner",
    ] {
        let cst = checked(source);
        assert_eq!(
            cst.diagnostics().last().unwrap().to_string(),
            "expected expression"
        );
        assert_eq!(
            cst.diagnostics().last().unwrap().span,
            Span {
                start: source.len(),
                end: source.len()
            }
        );
        assert!(!cst.node(cst.root()).unwrap().children().iter().any(|id| {
            cst.node(*id)
                .is_some_and(|node| node.kind() == CstKind::Expression)
        }));
    }
}

#[test]
fn malformed_strings_keep_their_literal_shape_and_lexical_diagnostics() {
    for source in ["\"bad\\q\"", "\"unterminated", "\"dangling\\"] {
        let cst = checked(source);
        assert!(!cst.diagnostics().is_empty(), "{source:?}");
        assert!(!cst.diagnostics().iter().any(|diagnostic| matches!(
            diagnostic.kind,
            DiagnosticKind::ExpectedSyntax { .. }
                | DiagnosticKind::TypeNestingLimitExceeded { .. }
                | DiagnosticKind::ExpressionNestingLimitExceeded { .. }
        )));
        let expression = cst.node(cst.root()).unwrap().children()[0];
        let literal = cst.node(expression).unwrap().children()[0];
        assert_eq!(
            cst.node(literal).unwrap().kind(),
            CstKind::StringLiteralExpression
        );
    }
}

#[test]
fn unsupported_or_extra_input_is_diagnosed_not_wrapped_as_opaque_expressions() {
    for source in [
        "foo.0",
        "(,)",
        "[,]",
        "{x: 1;}",
        "| = ->",
        "@",
        "([)]",
        "42 43",
        "def first = x\nlet second = y",
        "x\n\ntype Alias = A",
        "let =\ndef :\nlet third =",
    ] {
        assert!(!checked(source).diagnostics().is_empty(), "{source:?}");
    }
}

#[test]
fn recognition_from_a_header_position_consumes_one_literal_only() {
    let cst = group(lex("name = /*lead*/ 42 //tail\n"));
    let before = cst.tree(cst.root()).unwrap().to_string();
    let spans = cst.source().span_count();
    let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
    cursor.bump();
    cursor.expect(&Token::Equals).unwrap();
    let start = cursor.position();
    let mut events = Vec::new();
    let mut recovery = Recovery::default();
    parse_expression(&mut cursor, &mut events, &mut recovery).unwrap();
    assert_eq!(cursor.remaining().len(), 3);
    assert!(matches!(events.as_slice(), [
        Event::Start { kind: GrammarKind::Expression, position },
        Event::Placeholder,
        Event::Start { kind: GrammarKind::NumericLiteralExpression, position: literal },
        Event::Finish { position: literal_end },
        Event::Finish { position: end },
    ] if *position == start && *literal == start
        && *literal_end == cursor.position() && *end == cursor.position()));
    assert!(recovery.diagnostics.is_empty());
    assert_eq!(recovery.depth, 0);
    assert_eq!(cst.source().span_count(), spans);
    assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);

    let cst = group(lex("( /*lead*/ \"ok\", 42 /*tail*/ ) = outside"));
    let group = cst.node(cst.root()).unwrap().children()[0];
    let mut cursor = Cursor::new(&cst, group).unwrap();
    let mut events = Vec::new();
    parse_expression(&mut cursor, &mut events, &mut recovery).unwrap();
    assert!(cursor.at(&Token::Comma));
    let text: String = cursor
        .consumed_from(0)
        .iter()
        .map(|id| cst.source().slice(*id).unwrap())
        .collect();
    assert_eq!(text, " /*lead*/ \"ok\"");
    assert_eq!(
        cst.token(cst.node(group).unwrap().closing_delimiter().unwrap()),
        Some(&Token::CloseParen)
    );
    assert!(recovery.diagnostics.is_empty());
    assert_eq!(recovery.depth, 0);
}

#[test]
fn initial_failure_leaves_cursor_events_and_recovery_unchanged() {
    for source in [
        "",
        " /*only trivia*/ ",
        "name = //missing",
        "def",
        "::value",
        "@",
        ".",
        ".field()[]",
    ] {
        let cst = group(lex(source));
        let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
        if source.starts_with("name") {
            cursor.bump();
            cursor.expect(&Token::Equals).unwrap();
        }
        let start = cursor.position();
        let error = cursor.error(Expected::Item("expression"));
        let mut events = vec![Event::Placeholder];
        let mut recovery = Recovery {
            depth: crate::MAX_TYPE_NESTING,
            expression_depth: crate::MAX_EXPRESSION_NESTING,
            ..Recovery::default()
        };
        recovery.report(cursor.error(Expected::Item("earlier error")));
        let diagnostics = recovery.diagnostics.clone();
        assert!(!starts_expression(&cursor));
        assert_eq!(
            parse_expression(&mut cursor, &mut events, &mut recovery),
            Err(error)
        );
        assert_eq!(cursor.position(), start);
        assert_eq!(events, [Event::Placeholder]);
        assert_eq!(recovery.diagnostics, diagnostics);
        assert_eq!(recovery.depth, crate::MAX_TYPE_NESTING);
        assert_eq!(recovery.expression_depth, crate::MAX_EXPRESSION_NESTING);
    }
}

#[test]
fn unsupported_wide_and_deep_input_is_retained_without_type_recursion() {
    checked(&"x ".repeat(4096));
    for source in [
        format!("{}x{}", "([".repeat(4096), "])".repeat(4096)),
        format!("{}1{} 42", "([".repeat(4096), "])".repeat(4096)),
        format!("{}x", "([".repeat(4096)),
        format!("{}A{}", "Box<".repeat(4096), ">".repeat(4096)),
    ] {
        checked(&source);
    }
}

#[test]
fn all_utf8_truncations_preserve_expression_input() {
    for source in [
        " /*é🦀*/ \"é\\\"🦀\\\\\\n\\0\" //tail\r\n",
        " /*é*/ -000123.004500 //tail\n",
        " /*é*/ -000123/000 //tail\n",
        "\"é\\🦀\\q\"\r\n42",
        " /*é🦀*/ f([x], {value: \"é\\q\"}) //tail\n",
        " /*é🦀*/ f[A | B, Map[K, V]]::g[T].field(x) //tail",
        "x /*outer /*inner*/ tail*/\nlet next = -1/0",
        " /*é🦀*/ (foo([\"é\",], (a,b,)).field)[x.y(),].next()[] //tail\r\n",
        "foo /*é*/ . /*🦀*/ 0 recovered([x,],).next[, y]",
        " /*é🦀*/ {x: \"é\\\"🦀\", nested: {y: f()[{i: 0}]}, x: (a,b,),}.nested //tail\r\n",
        "{bad: f. /*é🦀*/ good: {value: \"é\\q\"}, : [x,,y],}.good()[]",
        " /*é*/ -f(\"🦀\", -2^2)[i + 1] ^ -3 / /*🦀*/ 4 >= x && y != z",
        "{bad: -(\"é\" ^ /), following: a. >= /*🦀*/ b, final: x + < }",
    ] {
        for end in 0..=source.len() {
            if source.is_char_boundary(end) {
                checked(&source[..end]);
            }
        }
    }
}

/// Generates expected tokens directly from spelling recipes, not the lexer.
fn scalar_literals() -> impl Strategy<Value = Token> {
    prop_oneof![
        "[0-9]{1,40}".prop_map(|text| Token::NumericLiteral(NumericLiteral::Integer(text))),
        ("[0-9]{1,40}", "[0-9]{1,40}").prop_map(|(whole, fraction)| Token::NumericLiteral(
            NumericLiteral::Decimal(format!("{whole}.{fraction}"))
        )),
        prop::collection::vec(
            prop::sample::select(vec![
                "a",
                " ",
                "é",
                "🦀",
                "\\\"",
                "\\\\",
                "\\n",
                "\\r",
                "\\t",
                "\\0",
                "[{()}]",
                "//",
                "/*",
                "*/",
                "| & -> 1/0",
            ]),
            0..30
        )
        .prop_map(|parts| Token::StringLiteral(format!("\"{}\"", parts.concat()))),
    ]
}

proptest! {
    #[test]
    fn ambiguous_block_boundaries_preserve_the_actual_statement_shapes(
        left in prop::sample::select(vec!["f", "x", "_value"]),
        right in prop::sample::select(vec!["arg", "y", "_item"]),
        call in any::<bool>(),
        terminated in any::<bool>(),
        trivia in prop::sample::select(vec![" ", "\n", "/*é*/", "//gap\r\n"]),
    ) {
        let lhs = ExpressionRecipe::name(left);
        let rhs = ExpressionRecipe::name(right);
        let (suffix, second, joined) = if call {
            (
                format!("({right})"),
                ExpressionRecipe::primary(PrimaryRecipe::Grouping(Box::new(rhs.clone()))),
                ExpressionRecipe::Postfix(PrimaryRecipe::Atom(Token::Identifier(left.into())),
                    vec![SuffixRecipe::Call(vec![rhs])]),
            )
        } else {
            (
                format!("-{right}"),
                ExpressionRecipe::negate(rhs.clone()),
                ExpressionRecipe::binary(lhs.clone(), Token::Minus, rhs),
            )
        };
        let semicolon = if terminated { ";" } else { "" };
        let source = format!("{{{left}{semicolon}{trivia}{suffix}}}");
        let cst = checked(&source);
        prop_assert!(cst.diagnostics().is_empty());
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let block = child(&cst, expression, CstKind::Block).unwrap();
        let statement = |value, terminated| BlockStatementRecipe { declaration: None, value, terminated };
        let expected = if terminated {
            vec![statement(lhs, true), statement(second, false)]
        } else {
            vec![statement(joined, false)]
        };
        prop_assert_eq!(block_shape(&cst, block), expected, "{:?}", source);
    }

    #[test]
    fn generated_flat_chains_match_the_independent_precedence_model(
        first in 0usize..4,
        rest in prop::collection::vec((binary_operators(), 0usize..4), 1..18),
        trivia in prop::sample::select(vec!["", " ", "/*é*/", "//🦀\r\n"]),
    ) {
        let operators: Vec<_> = rest.iter().map(|(op, _)| op.clone()).collect();
        let operands: Vec<_> = std::iter::once(first)
            .chain(rest.iter().map(|(_, minuses)| *minuses))
            .enumerate()
            .map(|(index, minuses)| (minuses, ExpressionRecipe::name(&format!("x{index}"))))
            .collect();
        let operand_text = |(minuses, form): &(usize, ExpressionRecipe)| {
            format!("{}{}", format!("-{trivia}").repeat(*minuses), form.render(trivia, false))
        };
        let mut source = operand_text(&operands[0]);
        for (op, operand) in operators.iter().zip(&operands[1..]) {
            let text = reference_operator(op).unwrap().1;
            let gap = if text == "/" && trivia.starts_with('/') { " " } else { "" };
            source.push_str(&format!("{trivia}{text}{gap}{trivia}{}", operand_text(operand)));
        }
        let cst = checked(&source);
        prop_assert!(cst.diagnostics().is_empty(), "{source:?}");
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        prop_assert_eq!(expression_shape(&cst, expression), flat_chain_shape(&operands, &operators),
            "{:?}", source);
    }

    #[test]
    fn generated_bad_operands_retain_both_operands_and_the_following_argument(
        lhs in expression_recipes(), rhs in expression_recipes(), op in binary_operators(),
        junk in prop::sample::select(vec!["*", "<", "&&", "!", "->", "..", "def"]),
        trivia in prop::sample::select(vec![" ", " /*é*/ ", " //🦀\r\n "]),
    ) {
        // Grouping fixes the outer operator shape without relying on the recipe
        // constructor's precedence rules. The junk is always a distinct token.
        let left = lhs.render(trivia, true);
        let right = rhs.render(trivia, false);
        let operator = reference_operator(&op).unwrap().1;
        let source = format!("f(({left}){trivia}{operator}{trivia}{junk}{trivia}({right}), next)(i)");
        let cst = checked(&source);
        let errors = grammar_errors(&cst);
        prop_assert_eq!(errors.len(), 1, "{:?}", source);
        prop_assert_eq!(errors[0].0, Expected::Item("expression"));
        prop_assert_eq!(&source[errors[0].1.range()], junk);
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
        let call = child(&cst, chain, CstKind::CallSuffix).unwrap();
        let args = node_children(&cst, cst.node(call).unwrap().children()[0]);
        prop_assert_eq!(args.len(), 2);
        prop_assert_eq!(expression_shape(&cst, args[1]), ExpressionRecipe::name("next"));
        let binary = child(&cst, args[0], CstKind::BinaryExpression).unwrap();
        let parts: Vec<_> = cst.node(binary).unwrap().children().iter().copied()
            .filter(|id| !matches!(cst.token(*id), Some(Token::Trivia(_)))).collect();
        prop_assert_eq!(parts.len(), 4);
        prop_assert_eq!(cst.token(parts[1]), Some(&op));
        prop_assert_eq!(cst.node(parts[2]).unwrap().kind(), CstKind::Error);
        prop_assert_eq!(cst.source().slice(parts[2]).unwrap().trim_end().strip_prefix(trivia), Some(junk));
        for (id, body) in [(parts[0], lhs), (parts[3], rhs)] {
            prop_assert_eq!(form_shape(&cst, id), ExpressionRecipe::primary(PrimaryRecipe::Grouping(Box::new(body))));
        }
    }

    #[test]
    fn generated_record_recipes_keep_duplicate_labels_and_full_value_shapes(
        first in expression_recipes(),
        second in expression_recipes(),
        name in prop::sample::select(vec!["x", "_field2", "forall"]),
        trivia in prop::sample::select(vec!["", " ", "/*é🦀 , : {}*/", "//gap\r\n"]),
        trailing in any::<bool>(),
    ) {
        let expected = ExpressionRecipe::Postfix(
            PrimaryRecipe::Record(vec![(name.into(), first), (name.into(), second)]),
            vec![SuffixRecipe::Projection(name.into()),
                SuffixRecipe::Call(vec![])],
        );
        let source = expected.render(trivia, trailing);
        let cst = checked(&source);
        prop_assert!(cst.diagnostics().is_empty(), "{source:?}");
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        prop_assert_eq!(expression_shape(&cst, expression), expected);
    }

    #[test]
    fn generated_record_field_errors_preserve_both_neighbor_value_shapes(
        first in expression_recipes(),
        second in expression_recipes(),
        defect in 0usize..4,
    ) {
        let a = first.render("/*é*/", true);
        let b = second.render("//gap\r\n", false);
        let (source, expected_error) = match defect {
            0 => (format!("{{anchor: 0, first: {a} /*missing comma*/ second: {b}}}"),
                Expected::Token(&Token::Comma)),
            1 => (format!("{{anchor: 0, first: {a},, second: {b}}}"),
                Expected::Item("record field")),
            2 => (format!("{{anchor: 0, first {a}, second: {b}}}"),
                Expected::Token(&Token::Colon)),
            _ => (format!("{{anchor: 0, : {a}, second: {b}}}"),
                Expected::Item("identifier")),
        };
        let cst = checked(&source);
        let errors = grammar_errors(&cst);
        prop_assert_eq!(errors.len(), 1, "{:?}", source);
        prop_assert_eq!(errors[0].0, expected_error);
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let record = child(&cst, expression, CstKind::RecordExpression).unwrap();
        let group = cst.node(record).unwrap().children()[0];
        let fields: Vec<_> = node_children(&cst, group).into_iter()
            .filter(|id| cst.node(*id).unwrap().kind() == CstKind::RecordField).skip(1).collect();
        prop_assert_eq!(fields.len(), 2);
        for (index, expected) in [first, second].into_iter().enumerate() {
            let value = child(&cst, fields[index], CstKind::Expression).unwrap();
            prop_assert_eq!(expression_shape(&cst, value), expected);
        }
        let names: Vec<_> = fields.iter().map(|field| {
            cst.node(*field).unwrap().children().iter().find_map(|id| match cst.token(*id) {
                Some(Token::Identifier(name)) => Some(name.as_str()),
                _ => None,
            })
        }).collect();
        prop_assert_eq!(names, [if defect == 3 { None } else { Some("first") }, Some("second")]);
        if defect == 3 {
            let leading = cst.node(fields[0]).unwrap().children().iter()
                .filter_map(|id| cst.token(*id)).find(|token| !matches!(token, Token::Trivia(_)));
            prop_assert_eq!(leading, Some(&Token::Colon));
        }
    }

    #[test]
    fn generated_malformed_record_prefixes_preserve_the_later_field_and_suffixes(
        expected in expression_recipes(),
        prefix in prop::sample::select(vec![
            "bad:", "bad: f.", ": 1,", "bad 1,", "bad: <hidden: 1>,",
            "bad: 1,,", "\"bad\": 1,", "[key]: 1,", "..,", "..source,",
            "bad: -", "bad: a + *", "bad: f. <", "bad: a ^ < +",
        ]),
        trivia in prop::sample::select(vec![" ", "/*é🦀*/", "//gap\r\n"]),
    ) {
        let source = format!("{{anchor: 0, {prefix}{trivia}good: {},}}.good()(ok)",
            expected.render(trivia, true));
        let cst = checked(&source);
        prop_assert!(!cst.diagnostics().is_empty());
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
        let forms = node_children(&cst, chain);
        prop_assert_eq!(forms.len(), 4);
        let group = cst.node(forms[0]).unwrap().children()[0];
        let field = node_children(&cst, group).into_iter().rev()
            .find(|id| cst.node(*id).unwrap().kind() == CstKind::RecordField).unwrap();
        prop_assert_eq!(field_shape(&cst, field), ("good".into(), expected));
        prop_assert_eq!(cst.source().slice(forms[1]), Some(".good"));
        prop_assert_eq!(cst.source().slice(forms[2]), Some("()"));
        prop_assert_eq!(cst.source().slice(forms[3]), Some("(ok)"));
    }

    #[test]
    fn generated_mixed_interiors_obey_the_expression_nesting_limit(
        depth in (crate::MAX_EXPRESSION_NESTING - 2)..(crate::MAX_EXPRESSION_NESTING + 4),
        offset in 0usize..5,
    ) {
        let forms = [("(", ")"), ("(", ",)"),
            ("f(", ")"), ("{field:", "}"), ("{", ";}")];
        let source = (0..depth).rev().fold("-x.field^-2 * y".into(), |body, index| {
            let (open, close) = forms[(index + offset) % forms.len()];
            format!("{open}{body}{close}")
        });
        let cst = checked(&source);
        let limit = crate::MAX_EXPRESSION_NESTING;
        prop_assert_eq!(cst.diagnostics().len(), usize::from(depth > limit));
        if depth > limit {
            prop_assert_eq!(cst.diagnostics()[0].kind,
                DiagnosticKind::ExpressionNestingLimitExceeded { limit });
        }
    }

    #[test]
    fn recursive_expression_recipes_preserve_exact_expression_shapes(
        expected in expression_recipes(),
        trivia in prop::sample::select(vec!["", " ", "/*é🦀*/", "//gap\r\n"]),
        trailing in any::<bool>(),
    ) {
        let body = expected.render(trivia, trailing);
        let source = format!(" /*lead*/ {body} //tail\n");
        let cst = checked(&source);
        prop_assert!(cst.diagnostics().is_empty(), "{source:?}");
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        prop_assert_eq!(expression_shape(&cst, expression), expected);
        let expected_text = format!(" /*lead*/ {body}");
        prop_assert_eq!(cst.source().slice(expression), Some(expected_text.as_str()));
    }

    #[test]
    fn malformed_generated_call_lists_keep_the_valid_neighbor_shapes(
        first in expression_recipes(),
        second in expression_recipes(),
    ) {
        let source = format!("foo({},,{}).tail()",
            first.render(" ", true), second.render("/*é*/", false));
        let cst = checked(&source);
        let errors = grammar_errors(&cst);
        prop_assert_eq!(errors.len(), 1);
        prop_assert_eq!(errors[0].0, Expected::Item("expression"));
        prop_assert_eq!(&source[errors[0].1.range()], ",");
        let expression = child(&cst, cst.root(), CstKind::Expression).unwrap();
        let chain = child(&cst, expression, CstKind::PostfixExpression).unwrap();
        let forms = node_children(&cst, chain);
        prop_assert_eq!(forms.len(), 4);
        prop_assert_eq!(cst.node(forms[1]).unwrap().kind(), CstKind::CallSuffix);
        // Ignore the real comma's Error wrapper, not any valid expression.
        let group = cst.node(forms[1]).unwrap().children()[0];
        let retained: Vec<_> = node_children(&cst, group).into_iter()
            .filter(|id| cst.node(*id).unwrap().kind() == CstKind::Expression)
            .map(|id| expression_shape(&cst, id)).collect();
        prop_assert_eq!(retained, vec![first, second]);
        prop_assert_eq!(cst.source().slice(forms[2]), Some(".tail"));
        prop_assert_eq!(cst.source().slice(forms[3]), Some("()"));
    }

    #[test]
    fn generated_scalar_recipes_preserve_expected_tokens_and_trivia(
        expected in scalar_literals(),
        leading in prop::sample::select(vec!["", " /*é🦀*/ ", "//lead\r\n", "/*outer /*inner*/ */"]),
        trailing in prop::sample::select(vec!["", " //tail\r\n", "/*tail*/", "\t\n"]),
    ) {
        let source = format!("{leading}{}{trailing}", spelling(&expected));
        let cst = checked(&source);
        prop_assert!(cst.diagnostics().is_empty());
        assert_literal(&cst, &expected, leading, trailing);
    }

    #[test]
    fn generated_literal_pairs_retain_only_the_first_expression(
        first in scalar_literals(),
        second in scalar_literals(),
    ) {
        let first_text = spelling(&first);
        let second_text = spelling(&second);
        let source = format!("{first_text} /*gap*/ {second_text} //tail\n");
        let cst = checked(&source);
        let errors = grammar_errors(&cst);
        prop_assert_eq!(errors, vec![(Expected::EndOfInput, Span {
            start: first_text.len() + " /*gap*/ ".len(),
            end: first_text.len() + " /*gap*/ ".len() + second_text.len(),
        })]);
        let (_, _, token) = literal_ids(&cst);
        prop_assert_eq!(cst.token(token), Some(&first));
        let error = child(&cst, cst.root(), CstKind::Error).unwrap();
        let expected = format!(" /*gap*/ {second_text} //tail\n");
        prop_assert_eq!(cst.source().slice(error), Some(expected.as_str()));
    }

    #[test]
    fn arbitrary_utf8_input_retains_source_and_grouping(
        characters in prop::collection::vec(any::<char>(), 0..100),
    ) {
        checked(&characters.into_iter().collect::<String>());
    }

    #[test]
    fn generated_token_streams_retain_all_source(
        parts in prop::collection::vec(prop::sample::select(vec![
            "A", "T", "<", ">", ",", "type", "def", "let", "=", "->", "|", "&",
            "::", ":", "..", "(", ")", "[", "]", "{", "}", "/*é*/", "//tail\n",
            "/*unterminated", "@", "\"ok\"", "\"bad\\q\"", "-1/0",
            "0", "-42", "001.0200", "-0/0", "1e3", "1 / 2", "\"unterminated\n",
            ".", "f(x)[i].field", ".0", "()[].next", "(a,,b)", "[(x,)]",
            "{x: f()[i],}", "{bad: good: 2}", "{bad: f. good: 2}", "{..other}",
            "+", "-", "*", "/", "%", "^", "&&", "||", "==", "!=", "<=", ">=", "!", "~",
        ]), 0..100),
    ) {
        checked(&parts.join(" "));
    }
}
