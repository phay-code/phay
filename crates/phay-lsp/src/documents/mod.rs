//! Translates LSP document notifications into compiler source operations.

use std::collections::HashMap;
use std::error::Error;
use std::ops::Range;

use lsp_server::Notification;
use phay_compiler::{Compiler, Source, SourceEdit, SourceKey};
use serde::{Deserialize, Serialize};
use serde_json::Value;

mod diagnostics;

/// One connection's open documents. Only the compiler owns their text.
#[derive(Default)]
pub(super) struct DocumentSync {
    compiler: Compiler,
    open: HashMap<SourceKey, DocumentState>,
}

struct DocumentState {
    /// Latest client version seen for this URI, distinct from compiler revisions.
    version: i32,
    /// False after a newer change fails; future ranges may refer to unseen text.
    synchronized: bool,
}

impl DocumentSync {
    /// Applies recognized notifications in connection order and returns any diagnostic publication.
    pub(super) fn handle(
        &mut self,
        method: &str,
        params: Value,
    ) -> Result<Option<Notification>, Box<dyn Error>> {
        let publication = match method {
            "textDocument/didOpen" => {
                let params: DocumentParams<OpenedDocument> = serde_json::from_value(params)?;
                let OpenedDocument { uri, version, text } = params.text_document;
                let key = SourceKey::new(uri.as_str());
                self.compiler.add_source(key.clone(), text)?;
                let publication = self.publish(&key, uri, version);
                self.open.insert(
                    key,
                    DocumentState {
                        version,
                        synchronized: true,
                    },
                );
                Some(publication)
            }
            "textDocument/didChange" => return self.change(serde_json::from_value(params)?),
            "textDocument/didClose" => {
                let params: DocumentParams<DocumentIdentifier> = serde_json::from_value(params)?;
                let uri = params.text_document.uri;
                let key = SourceKey::new(uri.as_str());
                self.compiler.remove_source(&key);
                self.open.remove(&key).map(|_| diagnostics::clear(uri))
            }
            _ => None,
        };
        Ok(publication)
    }

    /// Commits the entire batch or leaves the last accepted source unchanged.
    fn change(&mut self, params: ChangeParams) -> Result<Option<Notification>, Box<dyn Error>> {
        let VersionedDocument { uri, version } = params.text_document;
        let key = SourceKey::new(uri.as_str());
        let state = self.open.get_mut(&key).ok_or("document is not open")?;
        if version <= state.version {
            return Err("document version did not increase".into());
        }
        state.version = version;

        // Decode edits only after identifying the document. Even a malformed
        // edit batch can leave subsequent ranges based on text we never saw.
        let mut changes = match serde_json::from_value::<Vec<ContentChange>>(params.content_changes)
        {
            Ok(changes) => changes.into_iter(),
            Err(error) => {
                state.synchronized = false;
                return Err(error.into());
            }
        };
        let Some(first) = changes.next() else {
            return Ok(None);
        };
        if !state.synchronized && first.range.is_some() {
            return Err("document needs a full-text replacement or reopen".into());
        }

        state.synchronized = false;
        let source = self
            .compiler
            .source(&key)
            .expect("open document has a source");
        let revision = source.revision();
        let edit = prepare_edit(source, first, changes)?;
        self.compiler.update_source(&key, revision, edit)?;
        state.synchronized = true;
        Ok(Some(self.publish(&key, uri, version)))
    }

    /// Reads the CST immediately after accepting this document version.
    fn publish(&self, key: &SourceKey, uri: String, version: i32) -> Notification {
        let source = self.compiler.source(key).expect("accepted source exists");
        diagnostics::publish(uri, version, source)
    }
}

/// Maps a single edit directly to the compiler API. For a batch, apply each
/// range to the text produced by the preceding changes in a temporary buffer.
fn prepare_edit(
    source: &Source,
    first: ContentChange,
    changes: impl ExactSizeIterator<Item = ContentChange>,
) -> Result<SourceEdit, Box<dyn Error>> {
    if changes.len() == 0 {
        return match first.range {
            None => Ok(SourceEdit::ReplaceAll(first.text)),
            Some(range) => Ok(SourceEdit::ReplaceRange {
                range: range.byte_range(&source.text_snapshot())?,
                text: first.text,
            }),
        };
    }

    let mut text = match first.range {
        None => first.text,
        Some(range) => {
            let mut text = source.text_snapshot();
            let bytes = range.byte_range(&text)?;
            text.replace_range(bytes, &first.text);
            text
        }
    };
    for change in changes {
        match change.range {
            None => text = change.text,
            Some(range) => {
                let bytes = range.byte_range(&text)?;
                text.replace_range(bytes, &change.text);
            }
        }
    }
    Ok(SourceEdit::ReplaceAll(text))
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct DocumentParams<T> {
    text_document: T,
}

#[derive(Deserialize)]
struct DocumentIdentifier {
    uri: String,
}

#[derive(Deserialize)]
struct OpenedDocument {
    uri: String,
    version: i32,
    text: String,
}

#[derive(Deserialize)]
struct VersionedDocument {
    uri: String,
    version: i32,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct ChangeParams {
    text_document: VersionedDocument,
    #[serde(default)]
    content_changes: Value,
}

#[derive(Deserialize)]
struct ContentChange {
    range: Option<TextRange>,
    text: String,
}

#[derive(Deserialize, Serialize)]
struct TextRange {
    start: Position,
    end: Position,
}

impl TextRange {
    fn byte_range(&self, text: &str) -> Result<Range<usize>, &'static str> {
        if self.start > self.end {
            return Err("reversed change range");
        }
        Ok(self.start.byte_offset(text)?..self.end.byte_offset(text)?)
    }
}

#[derive(Clone, Copy, Default, Deserialize, Serialize, PartialEq, Eq, PartialOrd, Ord)]
struct Position {
    line: u32,
    character: u32,
}

impl Position {
    /// Converts a zero-based UTF-16 position, excluding CR, LF, or CRLF from
    /// the line's columns. LSP clamps long columns to the end of the line.
    fn byte_offset(&self, text: &str) -> Result<usize, &'static str> {
        let mut start = 0;
        for _ in 0..self.line {
            let line_break = text[start..]
                .find(['\r', '\n'])
                .ok_or("line out of bounds")?;
            let end = start + line_break;
            start = end
                + if text[end..].starts_with("\r\n") {
                    2
                } else {
                    1
                };
        }
        let rest = &text[start..];
        let line = &rest[..rest.find(['\r', '\n']).unwrap_or(rest.len())];
        let mut column = self.character as usize;
        for (offset, ch) in line.char_indices() {
            if column == 0 {
                return Ok(start + offset);
            }
            column = column
                .checked_sub(ch.len_utf16())
                .ok_or("column splits a UTF-16 surrogate pair")?;
        }
        Ok(start + line.len())
    }
}

#[cfg(test)]
mod tests;
