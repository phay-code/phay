use phay_syntax::cst::CstKind as Kind;
use phay_syntax::diagnostic::{DiagnosticKind, ExpectedSyntax};
use phay_syntax::source::CstId;
use phay_syntax::token::Token;
use phay_syntax::{Cst, Lexed, lex};

pub(super) fn parse_losslessly(source: &str, parse: fn(Lexed) -> Cst) -> Cst {
    let cst = parse(lex(source));
    let reconstructed: String = cst
        .leaves(cst.root())
        .unwrap()
        .map(|id| text(&cst, id))
        .collect();
    assert_eq!(reconstructed, source);
    cst
}

pub(super) fn text(cst: &Cst, id: CstId) -> &str {
    cst.source().slice(id).unwrap()
}

pub(super) fn children(cst: &Cst, parent: CstId, kind: Kind) -> impl Iterator<Item = CstId> {
    cst.node(parent)
        .unwrap()
        .children()
        .iter()
        .copied()
        .filter(move |&id| cst.node(id).is_some_and(|node| node.kind() == kind))
}

pub(super) fn child(cst: &Cst, parent: CstId, kind: Kind) -> CstId {
    let mut matches = children(cst, parent, kind);
    let first = matches
        .next()
        .unwrap_or_else(|| panic!("missing {kind:?} under {:?}", cst.node(parent)));
    assert!(matches.next().is_none(), "multiple {kind:?} children");
    first
}

pub(super) fn direct_tokens(cst: &Cst, parent: CstId) -> Vec<&Token> {
    cst.node(parent)
        .unwrap()
        .children()
        .iter()
        .filter_map(|&id| cst.token(id))
        .filter(|token| !matches!(token, Token::Trivia(_)))
        .collect()
}

pub(super) fn check_pattern_error(cst: &Cst, source: &str, unexpected: &str) {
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
