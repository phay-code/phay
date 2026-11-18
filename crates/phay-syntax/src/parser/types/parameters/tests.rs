use super::*;
use crate::{group, lex};

#[test]
fn parameter_recognition_is_immutable_nonrecursive_and_leaves_following_syntax() {
    for source in ["<> next", "<T, U,> next", "<T, T> next"] {
        let cst = group(lex(source));
        let before = cst.tree(cst.root()).unwrap().to_string();
        let spans = cst.source().span_count();
        let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
        let mut events = Vec::new();
        let mut recovery = Recovery::default();
        parse_parameters(&mut cursor, &mut events, &mut recovery, |_| false).unwrap();
        assert_eq!(cursor.peek_token(), Some(&Token::Identifier("next".into())));
        assert!(recovery.diagnostics.is_empty());
        assert_eq!(recovery.depth, 0);
        assert_eq!(cst.source().span_count(), spans);
        assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);
    }
}

#[test]
fn caller_boundaries_stop_even_inside_skipped_unbalanced_angle_text() {
    let cst = group(lex("<T<Bad = Next"));
    let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
    let mut events = Vec::new();
    let mut recovery = Recovery::default();
    parse_parameters(&mut cursor, &mut events, &mut recovery, |cursor| {
        cursor.at(&Token::Equals)
    })
    .unwrap();
    assert!(cursor.at(&Token::Equals));
    assert_eq!(recovery.diagnostics.len(), 1);
    assert_eq!(recovery.depth, 0);
}
