//! Converts between LSP UTF-16 positions and absolute UTF-8 byte offsets.
//!
//! Use the text snapshot that the positions or offsets refer to.

use std::ops::Range;

use serde::{Deserialize, Serialize};

/// An LSP range with an exclusive end.
#[derive(Deserialize, Serialize)]
pub(super) struct TextRange {
    pub(super) start: Position,
    pub(super) end: Position,
}

impl TextRange {
    /// Converts an LSP range to a half-open UTF-8 byte range, rejecting reversed ranges.
    pub(super) fn byte_range(&self, text: &str) -> Result<Range<usize>, &'static str> {
        if self.start > self.end {
            return Err("reversed change range");
        }
        Ok(self.start.byte_offset(text)?..self.end.byte_offset(text)?)
    }
}

/// A zero-based line and UTF-16 column.
#[derive(Clone, Copy, Default, Deserialize, Serialize, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Position {
    pub(super) line: u32,
    pub(super) character: u32,
}

impl Position {
    /// Converts a position to a byte offset, excluding CR, LF, and CRLF from columns.
    ///
    /// Clamps long columns to the end of the line. Rejects nonexistent lines
    /// and positions inside a UTF-16 surrogate pair.
    pub(super) fn byte_offset(&self, text: &str) -> Result<usize, &'static str> {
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

/// Converts UTF-8 byte offsets (which must be character boundaries) to LSP
/// positions in input order. An offset between CR and LF maps to the end of
/// the preceding line.
pub(super) fn byte_positions(text: &str, offsets: impl Iterator<Item = usize>) -> Vec<Position> {
    let mut offsets: Vec<_> = offsets
        .enumerate()
        .map(|(index, offset)| (offset, index))
        .collect();
    // Sort the offsets so even overlapping ranges share one scan of the text.
    offsets.sort_unstable();

    let mut positions = vec![Position::default(); offsets.len()];
    let mut position = Position::default();
    let mut chars = text.char_indices().peekable();
    for (offset, index) in offsets {
        debug_assert!(text.is_char_boundary(offset));
        while let Some((_, ch)) = chars.next_if(|&(start, _)| start < offset) {
            match ch {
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
