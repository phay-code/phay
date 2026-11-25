use phay_syntax::cst::CstKind as Kind;
use phay_syntax::diagnostic::{DiagnosticKind, ExpectedSyntax};
use phay_syntax::source::CstId;
use phay_syntax::token::{Delimiter, Token};
use phay_syntax::{
    Cst, Lexed, MAX_EXPRESSION_NESTING, lex, parse_definition, parse_expression, parse_let_binding,
    parse_pattern, parse_source_file,
};

const PAREN: Kind = Kind::Group(Delimiter::Parenthesis);

fn parse_losslessly(source: &str, parse: fn(Lexed) -> Cst) -> Cst {
    let cst = parse(lex(source));
    let reconstructed: String = cst
        .leaves(cst.root())
        .unwrap()
        .map(|id| text(&cst, id))
        .collect();
    assert_eq!(reconstructed, source);
    cst
}

fn text(cst: &Cst, id: CstId) -> &str {
    cst.source().slice(id).unwrap()
}

fn children(cst: &Cst, parent: CstId, kind: Kind) -> impl Iterator<Item = CstId> {
    cst.node(parent)
        .unwrap()
        .children()
        .iter()
        .copied()
        .filter(move |&id| cst.node(id).is_some_and(|node| node.kind() == kind))
}

fn child(cst: &Cst, parent: CstId, kind: Kind) -> CstId {
    let mut matches = children(cst, parent, kind);
    let first = matches
        .next()
        .unwrap_or_else(|| panic!("missing {kind:?} under {:?}", cst.node(parent)));
    assert!(matches.next().is_none(), "multiple {kind:?} children");
    first
}

fn direct_tokens(cst: &Cst, parent: CstId) -> Vec<&Token> {
    cst.node(parent)
        .unwrap()
        .children()
        .iter()
        .filter_map(|&id| cst.token(id))
        .filter(|token| !matches!(token, Token::Trivia(_)))
        .collect()
}

fn check_pattern_error(cst: &Cst, source: &str, unexpected: &str) {
    let [diagnostic] = cst.diagnostics() else {
        panic!(
            "expected one pattern diagnostic, got {:?}",
            cst.diagnostics()
        );
    };
    assert_eq!(
        diagnostic.kind,
        DiagnosticKind::ExpectedSyntax {
            expected: ExpectedSyntax::Item("pattern"),
        }
    );
    assert_eq!(&source[diagnostic.span.range()], unexpected);
}

#[test]
fn both_declarations_use_the_standalone_pattern_grammar() {
    let pattern = "((first), /* discard */ _, (last,), ())";
    let standalone = parse_losslessly(pattern, parse_pattern);
    assert!(standalone.diagnostics().is_empty());
    let expected = child(&standalone, standalone.root(), Kind::TuplePattern);
    let expected = standalone.tree(expected).unwrap().to_string();

    for (keyword, kind, parse) in [
        (
            "let",
            Kind::LetBinding,
            parse_let_binding as fn(Lexed) -> Cst,
        ),
        ("def", Kind::Definition, parse_definition),
    ] {
        let source = format!("{keyword} {pattern}: Shape = value;");
        let cst = parse_losslessly(&source, parse);
        assert!(cst.diagnostics().is_empty(), "{source}");
        let declaration = child(&cst, cst.root(), kind);
        let actual = child(&cst, declaration, Kind::TuplePattern);
        assert_eq!(cst.tree(actual).unwrap().to_string(), expected);
        assert_eq!(
            text(&cst, child(&cst, declaration, Kind::TypeAnnotation)),
            " Shape"
        );
        assert_eq!(
            text(&cst, child(&cst, declaration, Kind::Expression)),
            " value"
        );
    }
}

#[test]
fn one_tuple_parameter_is_distinct_from_two_name_parameters() {
    for (head, expected_patterns, annotated) in [
        ("((x, y),)", &[Kind::TuplePattern][..], false),
        ("(x, y)", &[Kind::NamePattern, Kind::NamePattern][..], false),
        ("((x, y): Pair)", &[Kind::TuplePattern][..], true),
    ] {
        let source = format!("{head} -> x + y");
        let cst = parse_losslessly(&source, parse_expression);
        assert!(cst.diagnostics().is_empty(), "{source}");
        let expression = child(&cst, cst.root(), Kind::Expression);
        let function = child(&cst, expression, Kind::FunctionExpression);
        let list = child(&cst, child(&cst, function, Kind::FunctionParameters), PAREN);
        let parameters: Vec<_> = children(&cst, list, Kind::FunctionParameter).collect();
        assert_eq!(parameters.len(), expected_patterns.len(), "{source}");
        for (&parameter, &kind) in parameters.iter().zip(expected_patterns) {
            child(&cst, parameter, kind);
            assert_eq!(
                children(&cst, parameter, Kind::TypeAnnotation).count(),
                usize::from(annotated)
            );
        }
        if annotated {
            let parameter = parameters[0];
            let pattern = child(&cst, parameter, Kind::TuplePattern);
            let annotation = child(&cst, parameter, Kind::TypeAnnotation);
            assert_eq!(text(&cst, pattern), "(x, y)");
            assert_eq!(text(&cst, annotation), " Pair");
            assert_eq!(direct_tokens(&cst, parameter), [&Token::Colon]);
        }
    }
}

#[test]
fn bare_underscore_is_an_unannotated_wildcard_parameter() {
    let cst = parse_losslessly("_ -> 0", parse_expression);
    assert!(cst.diagnostics().is_empty());
    let expression = child(&cst, cst.root(), Kind::Expression);
    let function = child(&cst, expression, Kind::FunctionExpression);
    let parameter = child(&cst, function, Kind::FunctionParameter);
    let wildcard = child(&cst, parameter, Kind::WildcardPattern);
    assert_eq!(cst.node(parameter).unwrap().children(), &[wildcard]);
    assert_eq!(text(&cst, wildcard), "_");
}

#[test]
fn malformed_tuple_bindings_leave_header_and_later_statement_intact() {
    for (keyword, token, kind) in [
        ("let", Token::Let, Kind::LetBinding),
        ("def", Token::Def, Kind::Definition),
    ] {
        let source = format!("{keyword} (first,, last): Pair = make(); next()");
        let cst = parse_losslessly(&source, parse_source_file);
        check_pattern_error(&cst, &source, ",");
        let list = child(&cst, cst.root(), Kind::StatementList);
        let declaration = child(&cst, list, kind);
        let group = child(&cst, child(&cst, declaration, Kind::TuplePattern), PAREN);
        assert_eq!(text(&cst, child(&cst, group, Kind::Error)), ",");
        assert!(
            children(&cst, group, Kind::NamePattern)
                .map(|id| text(&cst, id))
                .eq(["first", " last"])
        );
        assert_eq!(
            direct_tokens(&cst, declaration),
            [&token, &Token::Colon, &Token::Equals]
        );
        assert_eq!(
            text(&cst, child(&cst, declaration, Kind::TypeAnnotation)),
            " Pair"
        );
        assert_eq!(
            text(&cst, child(&cst, declaration, Kind::Expression)),
            " make()"
        );
        assert_eq!(
            text(&cst, child(&cst, list, Kind::Expression)).trim(),
            "next()"
        );
    }
}

#[test]
fn malformed_tuple_parameter_leaves_later_parameter_arrow_body_and_call_argument_intact() {
    let source = "call(((first, 42, last): Pair, later: T) -> apply(later), untouched)";
    let cst = parse_losslessly(source, parse_expression);
    check_pattern_error(&cst, source, "42");

    let expression = child(&cst, cst.root(), Kind::Expression);
    let postfix = child(&cst, expression, Kind::PostfixExpression);
    let arguments = child(&cst, child(&cst, postfix, Kind::CallSuffix), PAREN);
    let args: Vec<_> = children(&cst, arguments, Kind::Expression).collect();
    let [lambda, untouched] = args[..] else {
        panic!("expected two arguments");
    };
    assert_eq!(text(&cst, untouched), " untouched");

    let function = child(&cst, lambda, Kind::FunctionExpression);
    assert_eq!(direct_tokens(&cst, function), [&Token::Arrow]);
    assert_eq!(
        text(&cst, child(&cst, function, Kind::Expression)),
        " apply(later)"
    );
    let parameters = child(&cst, child(&cst, function, Kind::FunctionParameters), PAREN);
    let parameters: Vec<_> = children(&cst, parameters, Kind::FunctionParameter).collect();
    let [first, second] = parameters[..] else {
        panic!("expected two parameters");
    };
    assert_eq!(
        text(&cst, child(&cst, first, Kind::TypeAnnotation)),
        " Pair"
    );
    assert_eq!(text(&cst, child(&cst, second, Kind::NamePattern)), " later");
    assert_eq!(text(&cst, child(&cst, second, Kind::TypeAnnotation)), " T");
    let group = child(&cst, child(&cst, first, Kind::TuplePattern), PAREN);
    assert!(children(&cst, group, Kind::Error).any(|id| text(&cst, id) == " 42"));
    assert!(
        children(&cst, group, Kind::NamePattern)
            .map(|id| text(&cst, id))
            .eq(["first", " last"])
    );
}

/// Generate nested singleton tuples so every accepted group is a tuple pattern.
fn nested_tuples(depth: usize) -> String {
    format!("{}x{}", "(".repeat(depth), ",)".repeat(depth))
}

fn check_nested_pattern(cst: &Cst, mut parent: CstId, accepted: usize, over_limit: bool) {
    for _ in 0..accepted {
        parent = child(cst, child(cst, parent, Kind::TuplePattern), PAREN);
    }
    if over_limit {
        let [diagnostic] = cst.diagnostics() else {
            panic!(
                "expected one nesting diagnostic, got {:?}",
                cst.diagnostics()
            );
        };
        assert_eq!(
            diagnostic.kind,
            DiagnosticKind::ExpressionNestingLimitExceeded {
                limit: MAX_EXPRESSION_NESTING,
            }
        );
        let rejected = child(cst, child(cst, parent, Kind::Error), PAREN);
        let opener = cst.node(rejected).unwrap().opening_delimiter().unwrap();
        assert_eq!(cst.source().span(opener), Some(diagnostic.span));
        assert_eq!(text(cst, rejected), "(x,)");
        assert_eq!(
            direct_tokens(cst, rejected),
            [
                &Token::OpenParen,
                &Token::Identifier("x".into()),
                &Token::Comma,
                &Token::CloseParen
            ]
        );
    } else {
        assert!(cst.diagnostics().is_empty(), "{:?}", cst.diagnostics());
        assert_eq!(text(cst, child(cst, parent, Kind::NamePattern)), "x");
    }
}

#[test]
fn tuple_binding_shares_the_block_budget_and_restores_it_for_the_initializer() {
    let accepted = MAX_EXPRESSION_NESTING - 1; // The block uses one level.
    for over_limit in [false, true] {
        let pattern = nested_tuples(accepted + usize::from(over_limit));
        let source = format!("{{ let {pattern}: Pair = make(); next() }}");
        let cst = parse_losslessly(&source, parse_expression);
        let expression = child(&cst, cst.root(), Kind::Expression);
        let block = child(&cst, expression, Kind::Block);
        let brace = child(&cst, block, Kind::Group(Delimiter::Brace));
        let list = child(&cst, brace, Kind::StatementList);
        let binding = child(&cst, list, Kind::LetBinding);
        check_nested_pattern(&cst, binding, accepted, over_limit);
        assert_eq!(
            text(&cst, child(&cst, binding, Kind::TypeAnnotation)),
            " Pair"
        );
        assert_eq!(
            text(&cst, child(&cst, binding, Kind::Expression)),
            " make()"
        );
        assert_eq!(
            text(&cst, child(&cst, list, Kind::Expression)).trim(),
            "next()"
        );
    }
}

#[test]
fn tuple_parameter_shares_the_function_budget_and_restores_it_for_the_body() {
    let accepted = MAX_EXPRESSION_NESTING - 2; // The outer body and parameter list each use one.
    for over_limit in [false, true] {
        let pattern = nested_tuples(accepted + usize::from(over_limit));
        let source = format!("outer -> ({pattern}: Pair, later) -> apply(later)");
        let cst = parse_losslessly(&source, parse_expression);
        let expression = child(&cst, cst.root(), Kind::Expression);
        let outer = child(&cst, expression, Kind::FunctionExpression);
        let body = child(&cst, outer, Kind::Expression);
        let inner = child(&cst, body, Kind::FunctionExpression);
        let list = child(&cst, child(&cst, inner, Kind::FunctionParameters), PAREN);
        let parameters: Vec<_> = children(&cst, list, Kind::FunctionParameter).collect();
        let [first, second] = parameters[..] else {
            panic!("expected two parameters");
        };
        check_nested_pattern(&cst, first, accepted, over_limit);
        assert_eq!(
            text(&cst, child(&cst, first, Kind::TypeAnnotation)),
            " Pair"
        );
        assert_eq!(text(&cst, child(&cst, second, Kind::NamePattern)), " later");
        assert_eq!(direct_tokens(&cst, inner), [&Token::Arrow]);
        assert_eq!(
            text(&cst, child(&cst, inner, Kind::Expression)),
            " apply(later)"
        );
    }
}
