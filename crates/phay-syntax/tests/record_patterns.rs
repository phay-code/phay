use phay_syntax::cst::CstKind as Kind;
use phay_syntax::source::CstId;
use phay_syntax::token::{Delimiter, Token};
use phay_syntax::{Cst, parse_expression, parse_pattern, parse_source_file, parse_type};

mod support;

use support::{check_pattern_error, child, children, direct_tokens, parse_losslessly, text};

const BRACE: Kind = Kind::Group(Delimiter::Brace);
const PAREN: Kind = Kind::Group(Delimiter::Parenthesis);

fn record_group(cst: &Cst, parent: CstId) -> CstId {
    child(cst, child(cst, parent, Kind::RecordPattern), BRACE)
}

fn parameter_group(cst: &Cst, function: CstId) -> CstId {
    child(cst, child(cst, function, Kind::FunctionParameters), PAREN)
}

#[test]
fn nested_record_patterns_have_the_same_shape_in_declarations_and_parameters() {
    let pattern = "{ /* é */ pair: (x, { label: name, .. }), empty: {}, .., }";
    let standalone = parse_losslessly(pattern, parse_pattern);
    assert!(standalone.diagnostics().is_empty());
    let record = child(&standalone, standalone.root(), Kind::RecordPattern);
    let group = child(&standalone, record, BRACE);
    let fields: Vec<_> = children(&standalone, group, Kind::RecordPatternField).collect();
    let [pair, empty] = fields[..] else {
        panic!("expected two outer fields");
    };
    let tuple = child(
        &standalone,
        child(&standalone, pair, Kind::TuplePattern),
        PAREN,
    );
    let inner = record_group(&standalone, tuple);
    let label = child(&standalone, inner, Kind::RecordPatternField);
    assert_eq!(
        text(&standalone, child(&standalone, label, Kind::NamePattern)),
        " name"
    );
    assert!(direct_tokens(&standalone, inner).contains(&&Token::DotDot));
    assert_eq!(
        direct_tokens(&standalone, record_group(&standalone, empty)),
        [&Token::OpenBrace, &Token::CloseBrace]
    );

    let source =
        format!("let {pattern}: Shape = a;\ndef {pattern}: Shape = b;\n({pattern}: Shape,) -> x;");
    let cst = parse_losslessly(&source, parse_source_file);
    assert!(cst.diagnostics().is_empty(), "{:?}", cst.diagnostics());
    let list = child(&cst, cst.root(), Kind::StatementList);
    let function = child(
        &cst,
        child(&cst, list, Kind::Expression),
        Kind::FunctionExpression,
    );
    let parameter = child(
        &cst,
        parameter_group(&cst, function),
        Kind::FunctionParameter,
    );
    let expected = standalone.tree(record).unwrap().to_string();
    for context in [
        child(&cst, list, Kind::LetBinding),
        child(&cst, list, Kind::Definition),
        parameter,
    ] {
        let actual = child(&cst, context, Kind::RecordPattern);
        assert_eq!(cst.tree(actual).unwrap().to_string(), expected);
        assert_eq!(
            text(&cst, child(&cst, context, Kind::TypeAnnotation)),
            " Shape"
        );
    }
}

/// Views only original record-group children, treating type properties and
/// pattern fields alike. A wrapper around `..` would not match this shape.
fn record_items(cst: &Cst, record: CstId, field: Kind) -> Vec<&str> {
    let group = child(cst, record, BRACE);
    cst.node(group)
        .unwrap()
        .children()
        .iter()
        .filter_map(|&id| match cst.token(id) {
            Some(Token::Trivia(_)) => None,
            Some(Token::OpenBrace | Token::CloseBrace | Token::Comma | Token::DotDot) => {
                Some(text(cst, id))
            }
            _ => {
                assert_eq!(cst.node(id).map(|node| node.kind()), Some(field));
                Some(text(cst, id).trim())
            }
        })
        .collect()
}

#[test]
fn openness_markers_share_record_type_list_syntax() {
    for (source, expected) in [
        ("{ }", &["{", "}"][..]),
        ("{..}", &["{", "..", "}"][..]),
        ("{..,}", &["{", "..", ",", "}"][..]),
        ("{x: X, ..}", &["{", "x: X", ",", "..", "}"][..]),
        (
            "{.., x: X, /* middle */ .., x: Y, ..,}",
            &[
                "{", "..", ",", "x: X", ",", "..", ",", "x: Y", ",", "..", ",", "}",
            ][..],
        ),
    ] {
        let cst = parse_losslessly(source, parse_pattern);
        let ty = parse_losslessly(source, parse_type);
        assert!(cst.diagnostics().is_empty(), "{source}");
        assert!(ty.diagnostics().is_empty(), "{source}");
        let pattern = child(&cst, cst.root(), Kind::RecordPattern);
        let record = child(&ty, child(&ty, ty.root(), Kind::Type), Kind::Record);
        assert_eq!(
            record_items(&cst, pattern, Kind::RecordPatternField),
            expected
        );
        assert_eq!(record_items(&ty, record, Kind::RecordProperty), expected);
    }

    for source in ["{.. ..}", "{..,,}", "{..x}", "{x: ..}", "{x}"] {
        for parse in [parse_pattern, parse_type] {
            assert!(
                !parse_losslessly(source, parse).diagnostics().is_empty(),
                "{source}"
            );
        }
    }
}

#[test]
fn record_patterns_do_not_change_record_expressions_or_bare_function_heads() {
    let cst = parse_losslessly("{x: value}", parse_expression);
    assert!(cst.diagnostics().is_empty());
    let expression = child(&cst, cst.root(), Kind::Expression);
    child(&cst, expression, Kind::RecordExpression);
    for source in ["{x: value, ..}", "{x: value} -> value"] {
        assert!(
            !parse_losslessly(source, parse_expression)
                .diagnostics()
                .is_empty(),
            "{source}"
        );
    }
}

fn check_recovered_record(cst: &Cst, parent: CstId, incomplete: &str) {
    let group = record_group(cst, parent);
    let fields: Vec<_> = children(cst, group, Kind::RecordPatternField).collect();
    let [bad, good] = fields[..] else {
        panic!("expected both record fields");
    };
    assert_eq!(text(cst, bad).trim(), incomplete);
    assert_eq!(text(cst, good).trim(), "good: found");
    assert_eq!(text(cst, child(cst, good, Kind::NamePattern)), " found");
    assert_eq!(
        direct_tokens(cst, group)
            .iter()
            .filter(|&&token| token == &Token::DotDot)
            .count(),
        1
    );
}

#[test]
fn malformed_record_patterns_preserve_declaration_headers_and_next_statement() {
    for (keyword, token, kind) in [
        ("let", Token::Let, Kind::LetBinding),
        ("def", Token::Def, Kind::Definition),
    ] {
        let source = format!("{keyword} {{bad: <junk, .., good: found}}: Shape = get(); next()");
        let cst = parse_losslessly(&source, parse_source_file);
        check_pattern_error(&cst, &source, "<");
        let list = child(&cst, cst.root(), Kind::StatementList);
        let declaration = child(&cst, list, kind);
        check_recovered_record(&cst, declaration, "bad: <junk");
        assert_eq!(
            direct_tokens(&cst, declaration),
            [&token, &Token::Colon, &Token::Equals]
        );
        assert_eq!(
            text(&cst, child(&cst, declaration, Kind::TypeAnnotation)),
            " Shape"
        );
        assert_eq!(
            text(&cst, child(&cst, declaration, Kind::Expression)),
            " get()"
        );
        assert_eq!(
            text(&cst, child(&cst, list, Kind::Expression)).trim(),
            "next()"
        );
    }
}

#[test]
fn malformed_record_parameter_preserves_later_parameter_body_and_call_argument() {
    let source = "call(({bad: good: found, ..}: Shape, later: T) -> apply(later), next)";
    let cst = parse_losslessly(source, parse_expression);
    check_pattern_error(&cst, source, "good");
    let expression = child(&cst, cst.root(), Kind::Expression);
    let postfix = child(&cst, expression, Kind::PostfixExpression);
    let args = child(&cst, child(&cst, postfix, Kind::CallSuffix), PAREN);
    let args: Vec<_> = children(&cst, args, Kind::Expression).collect();
    let [lambda, next] = args[..] else {
        panic!("expected two call arguments");
    };
    assert_eq!(text(&cst, next), " next");

    let function = child(&cst, lambda, Kind::FunctionExpression);
    let params: Vec<_> = children(
        &cst,
        parameter_group(&cst, function),
        Kind::FunctionParameter,
    )
    .collect();
    let [first, later] = params[..] else {
        panic!("expected two parameters");
    };
    check_recovered_record(&cst, first, "bad:");
    assert_eq!(
        text(&cst, child(&cst, first, Kind::TypeAnnotation)),
        " Shape"
    );
    assert_eq!(text(&cst, later).trim(), "later: T");
    assert_eq!(direct_tokens(&cst, function), [&Token::Arrow]);
    assert_eq!(
        text(&cst, child(&cst, function, Kind::Expression)),
        " apply(later)"
    );
}
