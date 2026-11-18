use super::{CstId, Source, Span};

#[test]
fn source_owns_its_original_text_without_normalizing_line_endings() {
    let text = String::from("type A = Int\r\n// café\n");
    let source = Source::new(text.clone());
    assert_eq!(source.text(), text);
    assert_eq!(source.span_count(), 0);
    assert_eq!(source.id(0), None);
}

#[test]
fn ids_are_dense_monotonic_and_stable_as_the_table_grows() {
    let mut source = Source::new("abc");
    let first = source.alloc_span(Span { start: 0, end: 1 }).unwrap();
    let second = source.alloc_span(Span { start: 1, end: 2 }).unwrap();
    let third = source.alloc_span(Span { start: 2, end: 3 }).unwrap();
    assert_eq!([first.index(), second.index(), third.index()], [0, 1, 2]);
    assert_eq!(source.span_count(), 3);
    assert_eq!(source.id(0), Some(first));
    assert_eq!(source.id(2), Some(third));
    assert_eq!(source.id(3), None);
    assert_eq!(source.slice(first), Some("a"));
    assert_eq!(source.slice(second), Some("b"));
    assert_eq!(source.slice(third), Some("c"));
}

#[test]
fn utf8_spans_use_byte_offsets() {
    let mut source = Source::new("aé🦀z");
    for (span, expected) in [
        (Span { start: 0, end: 1 }, "a"),
        (Span { start: 1, end: 3 }, "é"),
        (Span { start: 3, end: 7 }, "🦀"),
        (Span { start: 7, end: 8 }, "z"),
    ] {
        let id = source.alloc_span(span).unwrap();
        assert_eq!(source.span(id), Some(span));
        assert_eq!(source.slice(id), Some(expected));
        assert_eq!(&source.text()[span.range()], expected);
    }
}

#[test]
fn invalid_ranges_do_not_allocate_or_disturb_existing_spans() {
    let mut source = Source::new("é");
    let first = source.alloc_span(Span { start: 0, end: 2 }).unwrap();
    for span in [
        Span { start: 2, end: 0 },
        Span { start: 0, end: 3 },
        Span { start: 3, end: 3 },
        Span { start: 0, end: 1 },
        Span { start: 1, end: 2 },
        Span { start: 1, end: 1 },
        Span {
            start: 0,
            end: usize::MAX,
        },
    ] {
        assert_eq!(source.alloc_span(span), None, "accepted {span:?}");
        assert_eq!(source.span_count(), 1);
        assert_eq!(source.slice(first), Some("é"));
    }
    let next = source.alloc_span(Span { start: 2, end: 2 }).unwrap();
    assert_eq!(next.index(), 1);
}

#[test]
fn empty_spans_are_valid_at_character_boundaries_including_eof() {
    let mut source = Source::new("é");
    for offset in [0, 2] {
        let span = Span {
            start: offset,
            end: offset,
        };
        let id = source.alloc_span(span).unwrap();
        assert_eq!(source.span(id), Some(span));
        assert_eq!(source.slice(id), Some(""));
    }
    let mut empty = Source::new("");
    let id = empty.alloc_span(Span { start: 0, end: 0 }).unwrap();
    assert_eq!(empty.slice(id), Some(""));
}

#[test]
fn equal_and_overlapping_spans_have_distinct_ids() {
    let mut source = Source::new("abc");
    let first = source.alloc_span(Span { start: 0, end: 1 }).unwrap();
    let repeated = source.alloc_span(Span { start: 0, end: 1 }).unwrap();
    let enclosing = source.alloc_span(Span { start: 0, end: 3 }).unwrap();
    assert_ne!(first, repeated);
    assert_ne!(first, enclosing);
    assert_eq!(source.span(first), source.span(repeated));
    assert_eq!(source.slice(enclosing), Some("abc"));
}

#[test]
fn unallocated_ids_return_none() {
    let source = Source::new("abc");
    assert_eq!(source.span(CstId(0)), None);
    assert_eq!(source.slice(CstId(usize::MAX)), None);
}

#[test]
fn ids_are_local_to_each_source() {
    let mut left = Source::new("a");
    let mut right = Source::new("b");
    let left_id = left.alloc_span(Span { start: 0, end: 1 }).unwrap();
    let right_id = right.alloc_span(Span { start: 0, end: 1 }).unwrap();
    assert_eq!(left_id, right_id);
    assert_eq!(left.slice(left_id), Some("a"));
    assert_eq!(right.slice(right_id), Some("b"));
}
