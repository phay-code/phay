//! Maps compiler syntax diagnostics onto LSP publish notifications.

use lsp_server::Notification;
use phay_compiler::Source;
use serde_json::{Value, json};

use super::{Position, TextRange};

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

/// Maps byte boundaries from the CST to UTF-16 positions in the input order.
/// Sort the offsets so even overlapping spans share one scan of the text.
fn byte_positions(text: &str, offsets: impl Iterator<Item = usize>) -> Vec<Position> {
    let mut offsets: Vec<_> = offsets
        .enumerate()
        .map(|(index, offset)| (offset, index))
        .collect();
    offsets.sort_unstable();

    let mut positions = vec![Position::default(); offsets.len()];
    let mut position = Position::default();
    let mut chars = text.char_indices().peekable();
    for (offset, index) in offsets {
        debug_assert!(text.is_char_boundary(offset));
        while let Some((_, ch)) = chars.next_if(|&(start, _)| start < offset) {
            match ch {
                // The boundary between CR and LF still maps to the end of the line.
                '\r' if chars.peek().is_some_and(|&(_, next)| next == '\n') => {}
                '\r' | '\n' => {
                    position.line += 1;
                    position.character = 0;
                }
                _ => position.character += ch.len_utf16() as u32,
            }
        }
        positions[index] = position;
    }
    positions
}

#[cfg(test)]
mod tests;
