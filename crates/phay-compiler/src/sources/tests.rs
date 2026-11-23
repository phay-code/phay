use phay_syntax::diagnostic::{DiagnosticKind, ExpectedSyntax};

use super::*;

#[test]
fn keeps_a_lossless_tree_and_all_syntax_diagnostics_for_malformed_source() {
    let mut compiler = Compiler::new();
    let key = SourceKey::new("example.phay");
    let text = "let x = ;\r\n)\r\n@";
    let revision = compiler.add_source(key.clone(), text).unwrap();
    let source = compiler.source(&key).unwrap();
    assert_eq!(source.revision(), revision);
    assert_eq!(source.cst().source().text(), text);
    let diagnostics = source.cst().diagnostics();
    let lexical_error = diagnostics
        .iter()
        .find(|error| error.kind == DiagnosticKind::UnrecognizedCharacter { character: '@' })
        .expect("the CST retains the unrecognized character diagnostic");
    assert_eq!(&text[lexical_error.span.range()], "@");
    assert!(diagnostics.iter().any(|error| matches!(
        error.kind,
        DiagnosticKind::UnexpectedClosingDelimiter { .. }
    )));
    assert!(diagnostics.iter().any(|error| {
        error.kind
            == DiagnosticKind::ExpectedSyntax {
                expected: ExpectedSyntax::Item("expression"),
            }
    }));
}

#[test]
fn both_edit_kinds_reparse_the_source_and_replace_its_diagnostics() {
    let mut compiler = Compiler::new();
    let key = SourceKey::new("example.phay");
    let base = compiler.add_source(key.clone(), "let x = @").unwrap();
    let source = compiler.source(&key).unwrap();
    assert!(!source.cst().diagnostics().is_empty());

    let valid = compiler
        .update_source(&key, base, SourceEdit::ReplaceAll("let x = 1".into()))
        .unwrap();
    let source = compiler.source(&key).unwrap();
    assert_eq!(source.revision(), valid);
    assert_eq!(source.cst().source().text(), "let x = 1");
    assert!(source.cst().diagnostics().is_empty());

    let incomplete = compiler
        .update_source(
            &key,
            valid,
            SourceEdit::ReplaceRange {
                range: 7..9,
                text: String::new(),
            },
        )
        .unwrap();
    let source = compiler.source(&key).unwrap();
    assert_eq!(source.revision(), incomplete);
    assert_eq!(source.cst().source().text(), "let x =");
    let [error] = source.cst().diagnostics() else {
        panic!("expected one diagnostic for the missing initializer");
    };
    assert_eq!(error.span.range(), 7..7);
    assert_eq!(
        error.kind,
        DiagnosticKind::ExpectedSyntax {
            expected: ExpectedSyntax::Item("expression"),
        }
    );
}

#[test]
fn replaces_whole_text_and_keeps_existing_snapshots() {
    let mut compiler = Compiler::new();
    let key = SourceKey::new("untitled:1");
    let base = compiler.add_source(key.clone(), "let x = 1\r\n").unwrap();
    let snapshot = compiler.source(&key).unwrap().text_snapshot();

    let updated = compiler
        .update_source(&key, base, SourceEdit::ReplaceAll("let x = 2\n".into()))
        .unwrap();
    let source = compiler.source(&key).unwrap();
    assert_ne!(base, updated);
    assert_eq!(source.revision(), updated);
    assert_eq!(source.text_snapshot(), "let x = 2\n");
    assert_eq!(snapshot, "let x = 1\r\n");

    let same_text = compiler
        .update_source(
            &key,
            updated,
            SourceEdit::ReplaceAll(source.text_snapshot()),
        )
        .unwrap();
    assert_ne!(updated, same_text);
}

#[test]
fn replaces_inserts_and_deletes_by_utf8_byte_range() {
    let mut compiler = Compiler::new();
    let key = SourceKey::new("example.phay");
    let mut revision = compiler.add_source(key.clone(), "a😀b").unwrap();

    for (range, text, expected) in [(1..5, "é", "aéb"), (4..4, "!", "aéb!"), (1..3, "", "ab!")] {
        let next = compiler
            .update_source(
                &key,
                revision,
                SourceEdit::ReplaceRange {
                    range,
                    text: text.into(),
                },
            )
            .unwrap();
        let source = compiler.source(&key).unwrap();
        assert_ne!(revision, next);
        assert_eq!(source.revision(), next);
        assert_eq!(source.text_snapshot(), expected);
        revision = next;
    }
}

#[test]
fn rejects_invalid_ranges_without_changing_text_or_revision() {
    let mut compiler = Compiler::new();
    let key = SourceKey::new("example.phay");
    let revision = compiler.add_source(key.clone(), "a😀b").unwrap();
    let diagnostics = compiler.source(&key).unwrap().cst().diagnostics().to_vec();
    assert!(!diagnostics.is_empty());

    for range in [2..5, 1..2, 6..7, Range { start: 5, end: 1 }] {
        let result = compiler.update_source(
            &key,
            revision,
            SourceEdit::ReplaceRange {
                range: range.clone(),
                text: "replacement".into(),
            },
        );
        assert_eq!(result, Err(SourceError::InvalidRange { range }));
        let source = compiler.source(&key).unwrap();
        assert_eq!(source.revision(), revision);
        assert_eq!(source.text_snapshot(), "a😀b");
        assert_eq!(source.cst().diagnostics(), diagnostics);
    }
}

#[test]
fn rejects_duplicate_keys_unknown_keys_and_stale_edits() {
    let mut compiler = Compiler::new();
    let key = SourceKey::new("a");
    let other = SourceKey::new("b");
    let missing = SourceKey::new("c");
    let initial = compiler.add_source(key.clone(), "original").unwrap();
    let other_revision = compiler.add_source(other.clone(), "").unwrap();
    assert_ne!(initial, other_revision);
    assert_eq!(
        compiler.add_source(key.clone(), "duplicate"),
        Err(SourceError::DuplicateSource)
    );
    assert_eq!(compiler.source(&key).unwrap().text_snapshot(), "original");
    assert!(compiler.source(&missing).is_none());
    assert_eq!(
        compiler.update_source(&missing, initial, SourceEdit::ReplaceAll("missing".into())),
        Err(SourceError::UnknownSource)
    );

    let current = compiler
        .update_source(&key, initial, SourceEdit::ReplaceAll("let x =".into()))
        .unwrap();
    let diagnostics = compiler.source(&key).unwrap().cst().diagnostics().to_vec();
    assert!(!diagnostics.is_empty());
    for base in [initial, other_revision] {
        assert_eq!(
            compiler.update_source(&key, base, SourceEdit::ReplaceAll("stale".into())),
            Err(SourceError::StaleRevision { base, current })
        );
    }
    let source = compiler.source(&key).unwrap();
    assert_eq!(source.revision(), current);
    assert_eq!(source.text_snapshot(), "let x =");
    assert_eq!(source.cst().diagnostics(), diagnostics);
    let other_source = compiler.source(&other).unwrap();
    assert_eq!(other_source.revision(), other_revision);
    assert_eq!(other_source.text_snapshot(), "");
}

#[test]
fn old_revision_is_rejected_after_adding_source_again() {
    let mut compiler = Compiler::new();
    let key = SourceKey::new("a");
    let other = SourceKey::new("b");
    let base = compiler.add_source(key.clone(), "original").unwrap();
    let other_revision = compiler.add_source(other.clone(), "unchanged").unwrap();

    let removed = compiler.remove_source(&key).unwrap();
    assert_eq!(removed.revision(), base);
    assert_eq!(removed.text_snapshot(), "original");
    assert!(compiler.source(&key).is_none());
    assert!(compiler.remove_source(&key).is_none());
    assert_eq!(
        compiler.update_source(&key, base, SourceEdit::ReplaceAll("edit".into())),
        Err(SourceError::UnknownSource)
    );

    let current = compiler.add_source(key.clone(), "new").unwrap();
    assert_ne!(current, base);
    assert_eq!(
        compiler.update_source(&key, base, SourceEdit::ReplaceAll("stale".into())),
        Err(SourceError::StaleRevision { base, current })
    );
    assert_eq!(compiler.source(&key).unwrap().text_snapshot(), "new");

    let other_source = compiler.source(&other).unwrap();
    assert_eq!(other_source.revision(), other_revision);
    assert_eq!(other_source.text_snapshot(), "unchanged");
}

#[test]
fn exhausted_revisions_do_not_commit_changes() {
    let mut compiler = Compiler::new();
    let key = SourceKey::new("a");
    let other = SourceKey::new("b");
    let base = compiler.add_source(key.clone(), "original").unwrap();
    compiler.last_revision = u64::MAX;
    assert_eq!(
        compiler.add_source(other.clone(), "another source"),
        Err(SourceError::RevisionExhausted)
    );
    assert!(compiler.source(&other).is_none());
    assert_eq!(
        compiler.update_source(&key, base, SourceEdit::ReplaceAll("updated".into())),
        Err(SourceError::RevisionExhausted)
    );
    let source = compiler.source(&key).unwrap();
    assert_eq!(source.revision(), base);
    assert_eq!(source.text_snapshot(), "original");
}
