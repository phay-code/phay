//! Source text and UTF-8 byte locations for tokens and tree nodes.
//!
//! Use [`Source::span`] and [`Source::slice`] with a [`CstId`] to look up a token
//! or node's location and original text. [`crate::Lexed::source`] and
//! [`crate::Cst::source`] provide the owning source after tokenization or parsing.
//! [`Span`] explains byte ranges; [`CstId`] explains source-local identity.

use std::ops::Range;

/// A half-open UTF-8 byte range in a source buffer.
///
/// The range includes `start` but excludes `end`. Equal endpoints describe an
/// insertion position, including EOF. Construction does not validate the range;
/// [`Source::alloc_span`] checks ordering, bounds, and UTF-8 boundaries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    /// The first included byte offset.
    pub start: usize,
    /// The byte offset immediately after the span.
    pub end: usize,
}

impl Span {
    /// Returns the byte range for indexing the original source text.
    ///
    /// This does not validate the span. Use [`str::get`] to access text through
    /// an unchecked range without panicking on invalid offsets.
    pub fn range(self) -> Range<usize> {
        self.start..self.end
    }
}

/// The identity of a token occurrence or a concrete syntax tree (CST)
/// node within one source.
///
/// IDs are allocated monotonically by [`Source::alloc_span`]. Distinct
/// allocations get distinct IDs even when their spans are equal. IDs remain
/// valid when more spans are allocated, but are not stable across reparses.
///
/// Keep each ID with the source that allocated it. IDs contain no source
/// identity: equal indices from different sources compare equal. Lookups cannot
/// detect a foreign ID with a valid index and may return unrelated text or spans.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CstId(usize);

impl CstId {
    /// Returns this ID's zero-based index in its source's span table.
    pub fn index(self) -> usize {
        self.0
    }
}

/// An immutable source buffer with an append-only span table.
///
/// Spans may overlap, be empty, or repeat. This supports both token locations
/// and enclosing node locations without changing previously allocated IDs.
/// Text and existing spans cannot be edited through this API.
///
/// ```
/// use phay_syntax::source::{Source, Span};
///
/// let mut source = Source::new("café");
/// let name = source.alloc_span(Span { start: 0, end: 5 }).unwrap();
/// assert_eq!(source.slice(name), Some("café"));
/// assert_eq!(source.span(name), Some(Span { start: 0, end: 5 }));
///
/// // Byte 4 is inside the UTF-8 encoding of 'é'. Rejection allocates no ID.
/// assert_eq!(source.alloc_span(Span { start: 4, end: 5 }), None);
/// assert_eq!(source.span_count(), 1);
/// ```
#[derive(Debug)]
pub struct Source {
    /// Original text; never changed after construction.
    text: String,
    /// Valid byte ranges, indexed by their monotonically allocated IDs.
    spans: Vec<Span>,
}

impl Source {
    /// Takes ownership of source text, initially with no allocated spans.
    ///
    /// A supplied `String` is moved without cloning; an `&str` is copied.
    pub fn new(text: impl Into<String>) -> Self {
        Self {
            text: text.into(),
            spans: Vec::new(),
        }
    }

    /// Returns the original source text, unchanged.
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Allocates the next ID for a valid UTF-8 byte range.
    ///
    /// Returns `None` without changing the table if `start > end`, either
    /// endpoint exceeds the source length, or either endpoint splits a UTF-8
    /// character. Zero-width spans are allowed at any character boundary,
    /// including EOF.
    pub fn alloc_span(&mut self, span: Span) -> Option<CstId> {
        self.text.get(span.range())?;
        let id = CstId(self.spans.len());
        self.spans.push(span);
        Some(id)
    }

    /// Returns the number of allocated spans, including repeated and empty ones.
    pub fn span_count(&self) -> usize {
        self.spans.len()
    }

    /// Returns the existing ID at `index`, or `None` if it is not allocated.
    ///
    /// This does not allocate a new identity. In a tokenization result, initial
    /// span-table indices correspond to token positions.
    pub fn id(&self, index: usize) -> Option<CstId> {
        self.spans.get(index).map(|_| CstId(index))
    }

    /// Returns an ID's span, or `None` if its index is not allocated here.
    ///
    /// The caller must supply an ID from this source. A foreign ID with an
    /// allocated index is not detected.
    pub fn span(&self, id: CstId) -> Option<Span> {
        self.spans.get(id.index()).copied()
    }

    /// Returns the original text covered by an ID's span.
    ///
    /// Returns `None` if the ID's index is not allocated here. As with
    /// [`Self::span`], foreign IDs are not detected. Empty spans return `Some("")`.
    pub fn slice(&self, id: CstId) -> Option<&str> {
        self.text.get(self.span(id)?.range())
    }
}

#[cfg(test)]
mod tests;
