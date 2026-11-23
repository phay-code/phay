//! In-memory source inputs and revision checks for a compiler session.

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::error::Error;
use std::fmt;
use std::ops::Range;

/// An opaque source identifier chosen by the caller.
///
/// A key can be a path, URI, or name for an unsaved buffer. Keys compare
/// by exact spelling. The compiler does not interpret or open them.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SourceKey(String);

impl SourceKey {
    /// Creates a key from a caller-supplied identifier.
    pub fn new(key: impl Into<String>) -> Self {
        Self(key.into())
    }
}

/// Identifies a version of one source within its compiler session.
///
/// Use the revision from the text an edit was based on. Revisions from
/// different compiler sessions are not comparable as source identities.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Revision(u64);

/// The current text and revision of a source.
pub struct Source {
    text: String,
    revision: Revision,
}

impl Source {
    /// Returns the revision of the current text.
    pub fn revision(&self) -> Revision {
        self.revision
    }

    /// Copies the current text into an owned, contiguous UTF-8 string.
    ///
    /// Later edits do not affect this snapshot.
    pub fn text_snapshot(&self) -> String {
        self.text.clone()
    }
}

/// A change to the text of a source.
#[derive(Debug)]
pub enum SourceEdit {
    /// Replaces the entire source, with no byte offsets required.
    ReplaceAll(String),
    /// Replaces a half-open UTF-8 byte range in the base revision.
    ReplaceRange {
        /// Both endpoints must be character boundaries. An empty range inserts text.
        range: Range<usize>,
        /// Text to insert. An empty string deletes the range.
        text: String,
    },
}

/// A rejected source operation. The source and its revision are unchanged.
#[derive(Debug, PartialEq, Eq)]
pub enum SourceError {
    /// A source with this key already exists in the session.
    DuplicateSource,
    /// The key does not identify a source in the session.
    UnknownSource,
    /// The edit was not based on the current revision of this source.
    StaleRevision {
        /// The revision passed with the edit.
        base: Revision,
        /// The current revision of the source.
        current: Revision,
    },
    /// The range is reversed, out of bounds, or splits a UTF-8 character.
    InvalidRange {
        /// The rejected byte range.
        range: Range<usize>,
    },
    /// The session cannot issue another unique revision.
    RevisionExhausted,
}

impl fmt::Display for SourceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicateSource => f.write_str("source already exists"),
            Self::UnknownSource => f.write_str("unknown source"),
            Self::StaleRevision { base, current } => {
                write!(
                    f,
                    "stale source revision {} (current: {})",
                    base.0, current.0
                )
            }
            Self::InvalidRange { range } => write!(f, "invalid UTF-8 byte range {range:?}"),
            Self::RevisionExhausted => f.write_str("source revisions exhausted"),
        }
    }
}

impl Error for SourceError {}

/// A compiler session holding caller-supplied sources in memory.
///
/// ```
/// use phay_compiler::{Compiler, SourceEdit, SourceKey};
///
/// let key = SourceKey::new("untitled:example");
/// let mut compiler = Compiler::new();
/// let base = compiler.add_source(key.clone(), "let x = 1")?;
/// let revision = compiler.update_source(&key, base, SourceEdit::ReplaceRange {
///     range: 8..9,
///     text: "42".into(),
/// })?;
/// let source = compiler.source(&key).unwrap();
/// assert_eq!(source.revision(), revision);
/// assert_eq!(source.text_snapshot(), "let x = 42");
/// # Ok::<(), phay_compiler::SourceError>(())
/// ```
#[derive(Default)]
pub struct Compiler {
    sources: HashMap<SourceKey, Source>,
    /// Shared by all sources so an edit cannot use another source's revision.
    last_revision: u64,
}

impl Compiler {
    /// Creates a session with no sources.
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds a source and returns its initial revision.
    ///
    /// Returns [`SourceError::DuplicateSource`] if the key is already present.
    /// Returns [`SourceError::RevisionExhausted`] if no new revision is available.
    pub fn add_source(
        &mut self,
        key: SourceKey,
        text: impl Into<String>,
    ) -> Result<Revision, SourceError> {
        let Entry::Vacant(entry) = self.sources.entry(key) else {
            return Err(SourceError::DuplicateSource);
        };
        let text = text.into();
        let revision = issue_revision(&mut self.last_revision)?;
        entry.insert(Source { text, revision });
        Ok(revision)
    }

    /// Returns the current source, or `None` if the key is unknown.
    pub fn source(&self, key: &SourceKey) -> Option<&Source> {
        self.sources.get(key)
    }

    /// Removes and returns the source, or returns `None` if the key is unknown.
    ///
    /// Re-adding the same key gets a fresh revision. Previously captured
    /// text snapshots remain valid.
    pub fn remove_source(&mut self, key: &SourceKey) -> Option<Source> {
        self.sources.remove(key)
    }

    /// Applies an edit to the current revision and returns a new revision.
    ///
    /// Unknown keys, stale revisions, and invalid ranges are rejected without
    /// changing the source. If no revision is available, returns
    /// [`SourceError::RevisionExhausted`]. A successful edit gets a new revision
    /// even if the text is identical.
    pub fn update_source(
        &mut self,
        key: &SourceKey,
        base: Revision,
        edit: SourceEdit,
    ) -> Result<Revision, SourceError> {
        let source = self
            .sources
            .get_mut(key)
            .ok_or(SourceError::UnknownSource)?;
        if base != source.revision {
            return Err(SourceError::StaleRevision {
                base,
                current: source.revision,
            });
        }
        if let SourceEdit::ReplaceRange { range, .. } = &edit
            && source.text.get(range.clone()).is_none()
        {
            return Err(SourceError::InvalidRange {
                range: range.clone(),
            });
        }

        let revision = issue_revision(&mut self.last_revision)?;
        match edit {
            SourceEdit::ReplaceAll(text) => source.text = text,
            SourceEdit::ReplaceRange { range, text } => source.text.replace_range(range, &text),
        }
        source.revision = revision;
        Ok(revision)
    }
}

/// Advances the session counter without wrapping or reusing a revision.
fn issue_revision(last_revision: &mut u64) -> Result<Revision, SourceError> {
    let next = last_revision
        .checked_add(1)
        .ok_or(SourceError::RevisionExhausted)?;
    *last_revision = next;
    Ok(Revision(next))
}

#[cfg(test)]
mod tests;
