//! Record atoms and their source-ordered property and `..` items.
//!
//! Brace interiors use their own cursors under the shared type nesting budget.
//! Properties delegate values to the full type grammar. Marker placement,
//! multiplicity, property uniqueness, and name binding are not syntax checks.

use super::grammar::{
    Event, GrammarKind, Recovery, parse_group, parse_group_items, parse_node, skip_to,
};
use super::{Cursor, Expected, ParseError, types};
use crate::token::Token;

/// Parses a recognized brace group as one record, retaining its original group
/// identity and real delimiters under a Record wrapper, even after recovery.
pub(super) fn parse_record(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group(
        GrammarKind::Record,
        cursor,
        events,
        recovery,
        parse_items,
        starts_item,
    )
}

/// Parses an empty or comma-separated list with an optional trailing comma.
/// An open marker is an ordinary item, not a terminator or a property modifier.
fn parse_items(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    parse_group_items(
        cursor,
        events,
        recovery,
        "record item",
        parse_item,
        starts_item,
    )
}

/// Includes a bare colon as a recovery start, so a missing name does not discard
/// its property's type. Valid items start with an identifier or `..` only.
fn starts_item(cursor: &Cursor<'_>) -> bool {
    matches!(
        cursor.peek_token(),
        Some(Token::Identifier(_) | Token::DotDot | Token::Colon)
    )
}

/// Consumes a real `..` token directly under the brace group or parses a property.
/// Keeping markers as tokens preserves all occurrences without semantic flags.
fn parse_item(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if cursor.eat(&Token::DotDot).is_some() {
        return Ok(());
    }
    parse_property(cursor, events, recovery)
}

/// Parses an identifier, colon, and full type. Initial failure consumes nothing;
/// a name or colon commits to completing this node with focused recovery. A
/// visible next property or marker is preserved when the current type is missing.
fn parse_property(
    cursor: &mut Cursor<'_>,
    events: &mut Vec<Event>,
    recovery: &mut Recovery,
) -> Result<(), ParseError> {
    if !matches!(
        cursor.peek_token(),
        Some(Token::Identifier(_) | Token::Colon)
    ) {
        return Err(cursor.error(Expected::Item("record item")));
    }
    parse_node(
        GrammarKind::RecordProperty,
        cursor,
        events,
        |cursor, events| {
            if matches!(cursor.peek_token(), Some(Token::Identifier(_))) {
                cursor.bump();
            } else {
                recovery.report_once(cursor.error(Expected::Item("identifier")));
            }

            if cursor.eat(&Token::Colon).is_none() {
                recovery.report_once(cursor.error(Expected::Token(&Token::Colon)));
                skip_to(
                    cursor,
                    events,
                    |cursor| value_boundary(cursor) || cursor.at(&Token::Colon),
                    |_| false,
                );
                cursor.eat(&Token::Colon);
            }
            if types::starts_type(cursor) && !at_property(cursor) {
                return types::parse_type(cursor, events, recovery);
            }
            recovery.report_once(cursor.error(Expected::Item("type")));
            skip_to(cursor, events, value_boundary, |_| false);
            if types::starts_type(cursor) && !at_property(cursor) {
                types::parse_type(cursor, events, recovery)?;
            }
            Ok(())
        },
    )
}

/// Significant two-item lookahead within this scope only. `name :` cannot begin
/// a valid type, so it marks a later property rather than the missing value.
fn at_property(cursor: &Cursor<'_>) -> bool {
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

/// Values may recover at a type start; commas and markers stay with the item list.
/// Fixed groups are inspected atomically and malformed angle text is skipped.
fn value_boundary(cursor: &Cursor<'_>) -> bool {
    types::starts_type(cursor) || matches!(cursor.peek_token(), Some(Token::Comma | Token::DotDot))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cst::{Cst, CstKind};
    use crate::diagnostic::DiagnosticKind;
    use crate::parser::tests::assert_parse_with;
    use crate::source::CstId;
    use crate::token::Delimiter;
    use crate::{MAX_TYPE_NESTING, group, lex, parse_type, parse_type_definition};
    use proptest::prelude::*;

    /// Checks all original IDs, spans, groups, tokens, and diagnostic stage order.
    fn checked(source: &str) -> Cst {
        assert_parse_with(source, parse_type)
    }

    fn child(cst: &Cst, parent: CstId, kind: CstKind) -> CstId {
        *cst.node(parent)
            .unwrap()
            .children()
            .iter()
            .find(|id| cst.node(**id).is_some_and(|node| node.kind() == kind))
            .unwrap()
    }

    fn record_group(cst: &Cst) -> CstId {
        let ty = child(cst, cst.root(), CstKind::Type);
        let record = child(cst, ty, CstKind::Record);
        child(cst, record, CstKind::Group(Delimiter::Brace))
    }

    fn properties(cst: &Cst, group: CstId) -> Vec<CstId> {
        cst.node(group)
            .unwrap()
            .children()
            .iter()
            .copied()
            .filter(|id| {
                cst.node(*id)
                    .is_some_and(|node| node.kind() == CstKind::RecordProperty)
            })
            .collect()
    }

    #[test]
    fn empty_closed_and_open_records_and_permissive_markers_match_the_grammar() {
        for source in [
            "{ foo: SomeType }",
            "{ }",
            "{ .. }",
            "{ foo: SomeType, bar: type OtherType, }",
            "{ foo: SomeType, bar: OtherType, .. }",
            "{ foo: SomeType, bar: OtherType, .., }",
            "{ foo: SomeType, .., bar: OtherType }",
            "{ .., .., foo: A, foo: B, .., }",
        ] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
        let cst = checked("{ /*é*/ }");
        assert!(properties(&cst, record_group(&cst)).is_empty());
        assert!(
            !cst.tree(cst.root())
                .unwrap()
                .to_string()
                .contains("RecordProperty")
        );
        let cst = checked("{ .., foo: A, .., foo: B, .., }");
        let group = record_group(&cst);
        let items: Vec<_> = cst
            .node(group)
            .unwrap()
            .children()
            .iter()
            .filter_map(|id| {
                if cst.token(*id) == Some(&Token::DotDot) {
                    Some("..".to_owned())
                } else if cst
                    .node(*id)
                    .is_some_and(|node| node.kind() == CstKind::RecordProperty)
                {
                    Some(cst.source().slice(*id).unwrap().trim().to_owned())
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(items, ["..", "foo: A", "..", "foo: B", ".."]);
    }

    #[test]
    fn record_properties_parse_full_types_and_preserve_definition_body_association() {
        let source = "{ foo: type Alias<T> = A | B & C, bar: { nested: Box<()>, .. }, }";
        let cst = checked(source);
        assert!(cst.diagnostics().is_empty());
        let props = properties(&cst, record_group(&cst));
        assert_eq!(props.len(), 2);
        let value = child(&cst, props[0], CstKind::Type);
        let definition = child(&cst, value, CstKind::TypeDefinition);
        let body = child(&cst, definition, CstKind::Type);
        assert_eq!(cst.source().slice(body), Some(" A | B & C"));
        child(&cst, body, CstKind::Union);
        let value = child(&cst, props[1], CstKind::Type);
        child(&cst, value, CstKind::Record);
        for source in [
            "Box<{foo: A | B, ..}, {bar: (C, D),}>",
            "type Foo<T>({ value: T },) = { result: T, .. }",
            "({foo: A}, {bar: B})",
            "{foo: A} & B | {bar: C}",
            "Foo({field: type Tag(A)},)",
        ] {
            assert!(checked(source).diagnostics().is_empty(), "{source:?}");
        }
        assert!(
            assert_parse_with("type Foo = { value: A }", parse_type_definition)
                .diagnostics()
                .is_empty()
        );
        assert!(
            !assert_parse_with("{ value: A }", parse_type_definition)
                .diagnostics()
                .is_empty()
        );
    }

    #[test]
    fn parsed_records_retain_group_identity_real_delimiters_and_trivia() {
        let source = " /*lead*/ { /*name*/ foo /*colon*/ : /*value*/ A, .., } //tail";
        let grouped = group(lex(source));
        let cst = checked(source);
        let id = record_group(&cst);
        let original = grouped.node(id).unwrap();
        let parsed = cst.node(id).unwrap();
        assert_eq!(parsed.opening_delimiter(), original.opening_delimiter());
        assert_eq!(parsed.closing_delimiter(), original.closing_delimiter());
        let property = properties(&cst, id)[0];
        assert_eq!(
            cst.source().slice(property),
            Some(" /*name*/ foo /*colon*/ : /*value*/ A")
        );
        let dump = cst.tree(cst.root()).unwrap().to_string();
        assert!(dump.contains("Record\n"));
        assert!(dump.contains("RecordProperty\n"));
        assert!(dump.contains("Colon \":\""));
        assert!(dump.contains("DotDot \"..\""));
    }

    #[test]
    fn malformed_properties_recover_at_later_properties_markers_and_local_commas() {
        for (source, expected) in [
            ("{foo A, bar:B}", Expected::Token(&Token::Colon)),
            ("{foo:, bar:B}", Expected::Item("type")),
            ("{foo: bar:B}", Expected::Item("type")),
            ("{:A, bar:B}", Expected::Item("identifier")),
            ("{foo:A bar:B}", Expected::Token(&Token::Comma)),
            ("{foo:A,,bar:B}", Expected::Item("record item")),
            ("{foo:[A,,B],bar:B}", Expected::Item("type")),
            ("{foo:=<A,B>,bar:B}", Expected::Item("type")),
            ("{foo:..,bar:B}", Expected::Item("type")),
            ("{foo:A |,bar:B}", Expected::Item("type")),
        ] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert_eq!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::ExpectedSyntax { expected },
                "{source:?}"
            );
            let props = properties(&cst, record_group(&cst));
            assert_eq!(props.len(), 2, "{source:?}");
            assert_eq!(cst.source().slice(props[1]).unwrap().trim(), "bar:B");
        }
        for source in [
            "{,}",
            "{\"foo\":A}",
            "{foo:A, @,bar:B}",
            "{foo:A, [)]",
            "{foo: A & }",
        ] {
            assert!(!checked(source).diagnostics().is_empty(), "{source:?}");
        }
        for source in ["{", "{foo:A,", "{..,"] {
            let cst = checked(source);
            assert_eq!(cst.diagnostics().len(), 1, "{source:?}");
            assert!(matches!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::MissingClosingDelimiter {
                    delimiter: Delimiter::Brace,
                    ..
                }
            ));
        }
    }

    #[test]
    fn record_width_is_iterative_and_record_interiors_share_the_depth_budget() {
        let source = format!(
            "{{ {} }}",
            (0..4096)
                .map(|index| format!("p{index}: A, ..,"))
                .collect::<Vec<_>>()
                .join(" ")
        );
        let cst = checked(&source);
        assert!(cst.diagnostics().is_empty());
        assert_eq!(properties(&cst, record_group(&cst)).len(), 4096);
        for depth in [MAX_TYPE_NESTING, MAX_TYPE_NESTING + 1, 4096] {
            let cst = checked(&format!("{}A{}", "{x:".repeat(depth), "}".repeat(depth)));
            assert_eq!(
                cst.diagnostics().len(),
                usize::from(depth > MAX_TYPE_NESTING)
            );
        }
        for source in [
            format!("{}A{}", "{x: Box<(".repeat(40), ")>}".repeat(40)),
            format!(
                "({}A{}, {{later: B}})",
                "{x:".repeat(4096),
                "}".repeat(4096)
            ),
        ] {
            let cst = checked(&source);
            assert_eq!(cst.diagnostics().len(), 1);
            assert!(matches!(
                cst.diagnostics()[0].kind,
                DiagnosticKind::TypeNestingLimitExceeded { .. }
            ));
        }
    }

    #[test]
    fn every_utf8_truncation_and_recognition_preserves_all_record_scopes() {
        for source in [
            " /*é🦀*/ { foo: type Bar<T>({nested: T},) = A | B, .., baz: Box<{x: C}>, } //tail",
            "({x: {y: A}, ..},) & Box<{bad: @, good: B}>",
        ] {
            for end in 0..=source.len() {
                if source.is_char_boundary(end) {
                    checked(&source[..end]);
                }
            }
        }
        let cst = group(lex("{foo: Box<{bar: A}>, ..}, Next"));
        let before = cst.tree(cst.root()).unwrap().to_string();
        let spans = cst.source().span_count();
        let mut cursor = Cursor::new(&cst, cst.root()).unwrap();
        let mut events = Vec::new();
        let mut recovery = Recovery::default();
        super::parse_record(&mut cursor, &mut events, &mut recovery).unwrap();
        assert!(recovery.diagnostics.is_empty());
        assert_eq!(recovery.depth, 0);
        assert!(cursor.at(&Token::Comma));
        assert_eq!(cst.source().span_count(), spans);
        assert_eq!(cst.tree(cst.root()).unwrap().to_string(), before);
    }

    proptest! {
        #[test]
        fn malformed_record_streams_are_lossless(parts in prop::collection::vec(prop::sample::select(vec!["foo", "bar", "type", ":", "::", "..", ",", "=", "|", "&", "<", ">", "(", ")", "[", "]", "{", "}", "/*é*/", "@", "\"..:}\""]), 0..100)) {
            checked(&format!("{{ {} }}", parts.join(" ")));
        }
    }
}
