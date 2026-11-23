use phay_compiler::Revision;
use serde_json::json;

use super::*;

const URI: &str = "untitled:Phay-1";

fn open(sync: &mut DocumentSync, uri: &str, version: i32, text: &str) {
    sync.handle(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "phay", "version": version, "text": text } }),
    )
    .unwrap();
}

fn change(
    sync: &mut DocumentSync,
    uri: &str,
    version: i32,
    changes: Value,
) -> Result<(), Box<dyn Error>> {
    sync.handle(
        "textDocument/didChange",
        json!({ "textDocument": { "uri": uri, "version": version }, "contentChanges": changes }),
    )
    .map(|_| ())
}

fn close(sync: &mut DocumentSync, uri: &str) {
    sync.handle(
        "textDocument/didClose",
        json!({ "textDocument": { "uri": uri } }),
    )
    .unwrap();
}

fn snapshot(sync: &DocumentSync, uri: &str) -> (Revision, String) {
    let source = sync.compiler.source(&SourceKey::new(uri)).unwrap();
    (source.revision(), source.text_snapshot())
}

#[test]
fn applies_range_edits_to_unsaved_text_with_utf16_columns() {
    let mut sync = DocumentSync::default();
    open(&mut sync, URI, 1, "a😀b\r\nsecond\rthird\n");
    change(
        &mut sync,
        URI,
        4,
        json!([{
            "range": {
                "start": { "line": 0, "character": 1 },
                "end": { "line": 0, "character": 3 }
            },
            "text": "é"
        }]),
    )
    .unwrap();
    assert_eq!(snapshot(&sync, URI).1, "aéb\r\nsecond\rthird\n");

    change(
        &mut sync,
        URI,
        5,
        json!([{
            "range": {
                "start": { "line": 1, "character": 80 },
                "end": { "line": 3, "character": 0 }
            },
            "text": "\n"
        }]),
    )
    .unwrap();
    assert_eq!(snapshot(&sync, URI).1, "aéb\r\nsecond\n");
}

#[test]
fn later_ranges_in_a_batch_use_the_text_produced_by_earlier_changes() {
    let mut sync = DocumentSync::default();
    open(&mut sync, URI, 0, "original");
    change(
        &mut sync,
        URI,
        1,
        json!([
            { "text": "one\ntwo" },
            { "range": { "start": { "line": 1, "character": 0 }, "end": { "line": 1, "character": 3 } }, "text": "😀!" },
            { "range": { "start": { "line": 1, "character": 2 }, "end": { "line": 1, "character": 3 } }, "text": "?" }
        ]),
    )
    .unwrap();
    assert_eq!(snapshot(&sync, URI).1, "one\n😀?");
}

#[test]
fn opening_and_editing_a_document_updates_the_compiler_cst() {
    let mut sync = DocumentSync::default();
    let key = SourceKey::new(URI);
    open(&mut sync, URI, 1, "let value =");
    let source = sync.compiler.source(&key).unwrap();
    let initial_revision = source.revision();
    assert_eq!(source.cst().source().text(), "let value =");
    assert!(!source.cst().diagnostics().is_empty());

    change(
        &mut sync,
        URI,
        2,
        json!([
            { "range": { "start": { "line": 0, "character": 11 }, "end": { "line": 0, "character": 11 } }, "text": " (1" },
            { "range": { "start": { "line": 0, "character": 14 }, "end": { "line": 0, "character": 14 } }, "text": ")" }
        ]),
    )
    .unwrap();
    let source = sync.compiler.source(&key).unwrap();
    assert_ne!(source.revision(), initial_revision);
    assert_eq!(source.cst().source().text(), "let value = (1)");
    assert!(source.cst().diagnostics().is_empty());
}

#[test]
fn rejects_a_whole_invalid_batch_and_requires_a_fresh_text_baseline() {
    let mut sync = DocumentSync::default();
    open(&mut sync, URI, 1, "original");
    let original = snapshot(&sync, URI);
    let range_edit = json!({
        "range": { "start": { "line": 0, "character": 1 }, "end": { "line": 0, "character": 2 } },
        "text": "!"
    });
    assert!(change(&mut sync, URI, 2, json!([{ "text": "😀" }, range_edit]),).is_err());
    assert_eq!(snapshot(&sync, URI), original);
    assert!(change(&mut sync, URI, 3, json!([range_edit])).is_err());
    assert_eq!(snapshot(&sync, URI), original);
    assert!(change(&mut sync, URI, 2, json!([{ "text": "stale" }])).is_err());

    change(&mut sync, URI, 4, json!([{ "text": "fresh" }])).unwrap();
    change(&mut sync, URI, 5, json!([range_edit])).unwrap();
    assert_eq!(snapshot(&sync, URI).1, "f!esh");
}

#[test]
fn malformed_change_payload_with_a_known_version_invalidates_the_range_baseline() {
    let mut sync = DocumentSync::default();
    open(&mut sync, URI, 1, "original");
    let original = snapshot(&sync, URI);
    assert!(change(&mut sync, URI, 2, json!([{ "text": 42 }])).is_err());
    assert!(
        change(
            &mut sync,
            URI,
            3,
            json!([{
                "range": {
                    "start": { "line": 0, "character": 0 },
                    "end": { "line": 0, "character": 0 }
                },
                "text": "!"
            }]),
        )
        .is_err()
    );
    assert_eq!(snapshot(&sync, URI), original);
}

#[test]
fn versions_are_independent_and_close_reopens_with_a_fresh_revision() {
    let mut sync = DocumentSync::default();
    let other = "file:///not-read-from-disk.phay";
    open(&mut sync, URI, 10, "before close");
    open(&mut sync, other, 0, "supplied by client");
    change(&mut sync, other, 1, json!([{ "text": "updated" }])).unwrap();
    let other_snapshot = snapshot(&sync, other);
    let before_close = snapshot(&sync, URI);
    assert!(change(&mut sync, URI, 10, json!([{ "text": "duplicate" }])).is_err());
    assert!(change(&mut sync, URI, 9, json!([{ "text": "stale" }])).is_err());
    assert_eq!(snapshot(&sync, URI), before_close);

    close(&mut sync, URI);
    assert!(sync.compiler.source(&SourceKey::new(URI)).is_none());
    assert!(change(&mut sync, URI, 11, json!([{ "text": "closed" }])).is_err());
    open(&mut sync, URI, 1, "after reopen");
    let reopened = snapshot(&sync, URI);
    assert_ne!(reopened.0, before_close.0);
    assert_eq!(reopened.1, "after reopen");
    assert_eq!(snapshot(&sync, other), other_snapshot);
}

#[test]
fn rejects_out_of_bounds_lines_and_reversed_ranges() {
    for (start, end) in [
        (
            json!({ "line": 1, "character": 0 }),
            json!({ "line": 1, "character": 0 }),
        ),
        (
            json!({ "line": 0, "character": 1 }),
            json!({ "line": 0, "character": 0 }),
        ),
    ] {
        let mut sync = DocumentSync::default();
        open(&mut sync, URI, 1, "a");
        let original = snapshot(&sync, URI);
        assert!(
            change(
                &mut sync,
                URI,
                2,
                json!([{ "range": { "start": start, "end": end }, "text": "!" }]),
            )
            .is_err()
        );
        assert_eq!(snapshot(&sync, URI), original);
    }
}
