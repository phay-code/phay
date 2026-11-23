//! Maps compiler syntax diagnostics onto LSP publish notifications.

use lsp_server::Notification;
use phay_compiler::Source;
use serde_json::{Value, json};

use crate::positions::{TextRange, byte_positions};

const METHOD: &str = "textDocument/publishDiagnostics";

pub(super) fn publish(uri: String, version: i32, source: &Source) -> Notification {
    let cst = source.cst();
    let diagnostics = cst.diagnostics();
    let positions = byte_positions(
        cst.source().text(),
        diagnostics
            .iter()
            .flat_map(|error| [error.span.start, error.span.end]),
    );
    let diagnostics: Vec<Value> = diagnostics
        .iter()
        .zip(positions.as_chunks::<2>().0)
        .map(|(error, &[start, end])| {
            json!({
                "range": TextRange { start, end },
                "severity": 1, // DiagnosticSeverity.Error
                "source": "phay",
                "message": error.to_string(),
            })
        })
        .collect();

    Notification::new(
        METHOD.into(),
        json!({ "uri": uri, "version": version, "diagnostics": diagnostics }),
    )
}

pub(super) fn clear(uri: String) -> Notification {
    // Closing has no document version.
    Notification::new(METHOD.into(), json!({ "uri": uri, "diagnostics": [] }))
}
