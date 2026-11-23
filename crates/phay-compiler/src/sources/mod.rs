//! In-memory source inputs, revision checks, and syntax trees for a compiler session.

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::error::Error;
use std::fmt;
use std::ops::Range;

use phay_syntax::{Cst, lex, parse_source_file};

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

/// The current revision of a source and its concrete syntax tree.
pub struct Source {
    cst: Cst,
    revision: Revision,
}

impl Source {
    /// Parses the text for a newly accepted revision.
    fn parse(text: impl Into<String>, revision: Revision) -> Self {
        Self {
            cst: parse_source_file(lex(text)),
            revision,
        }
    }

    /// Returns the revision of the current text.
    pub fn revision(&self) -> Revision {
        self.revision
    }

    /// Copies the current text into an owned, contiguous UTF-8 string.
    ///
    /// Later edits do not affect this snapshot.
    pub fn text_snapshot(&self) -> String {
        self.cst.source().text().to_owned()
    }

    /// Borrows the lossless concrete syntax tree for the current revision.
    ///
    /// The tree is available even for malformed text. See [`Cst::diagnostics`]
    /// for lexical, delimiter grouping, and grammar errors.
    pub fn cst(&self) -> &Cst {
        &self.cst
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
/// let base = compiler.add_source(key.clone(), "let x =")?;
/// assert!(!compiler.source(&key).unwrap().cst().diagnostics().is_empty());
/// let revision = compiler.update_source(&key, base, SourceEdit::ReplaceRange {
///     range: 7..7,
///     text: " 42".into(),
/// })?;
/// let source = compiler.source(&key).unwrap();
/// assert_eq!(source.revision(), revision);
/// assert_eq!(source.text_snapshot(), "let x = 42");
/// assert!(source.cst().diagnostics().is_empty());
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

    /// Adds a source, parses it synchronously, and returns its initial revision.
    ///
    /// Malformed text is accepted; syntax diagnostics are available through
    /// [`Source::cst`].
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
        let revision = issue_revision(&mut self.last_revision)?;
        entry.insert(Source::parse(text, revision));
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

    /// Applies an edit, reparses only that source synchronously, and returns a new revision.
    ///
    /// Unknown keys, stale revisions, and invalid ranges are rejected without
    /// changing the source. If no revision is available, returns
    /// [`SourceError::RevisionExhausted`]. A successful edit gets a new revision
    /// even if the text is identical or contains syntax errors.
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
            && source.cst.source().text().get(range.clone()).is_none()
        {
            return Err(SourceError::InvalidRange {
                range: range.clone(),
            });
        }

        let revision = issue_revision(&mut self.last_revision)?;
        let text = match edit {
            SourceEdit::ReplaceAll(text) => text,
            SourceEdit::ReplaceRange { range, text } => {
                let mut updated = source.text_snapshot();
                updated.replace_range(range, &text);
                updated
            }
        };
        *source = Source::parse(text, revision);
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
