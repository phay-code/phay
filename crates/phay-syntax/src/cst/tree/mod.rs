//! Streaming, indented inspection of CST nodes and their original token text.
//!
//! Formatting uses borrowed child iterators rather than recursive calls or a
//! stack of all pending siblings. Token labels are separate from spelling:
//! source slices supply exact text, including malformed literals and trivia.

use std::{fmt, slice};

use super::{Cst, CstKind};
use crate::source::CstId;
use crate::token::{NumericLiteral, Token};

/// A borrowed tree view, returned by [`Cst::tree`].
///
/// Format with `{}` to inspect nodes and escaped token text in source order, or
/// use `.to_string()` for owned output. The view can start at the root, any
/// subtree, or a single token. See [`Cst::tree`] for the layout and
/// missing-closer annotations.
///
/// Formatting traverses iteratively and does not change the tree or allocate
/// syntax IDs. Its `Debug` implementation remains a compact description of the
/// view, without expanding the tree or exposing source text.
pub struct RenderedTree<'a> {
    /// Owns all IDs, child slices, and source text used during formatting.
    cst: &'a Cst,
    /// A validated node or token ID; descendants rely on the CST's invariants.
    start: CstId,
}

impl<'a> RenderedTree<'a> {
    /// Validates only the starting index; construction does not walk descendants
    /// or allocate traversal state. Valid foreign indices cannot be detected.
    pub(super) fn new(cst: &'a Cst, start: CstId) -> Option<Self> {
        if cst.node(start).is_none() && cst.token(start).is_none() {
            return None;
        }
        Some(Self { cst, start })
    }
}

impl fmt::Display for RenderedTree<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // The first iterator yields the starting ID at depth zero. Each later
        // iterator remembers one node's remaining children, not all descendants.
        let mut pending = vec![slice::from_ref(&self.start).iter()];
        let mut first = true;
        while let Some(children) = pending.last_mut() {
            let Some(&id) = children.next() else {
                pending.pop();
                continue;
            };
            if !first {
                f.write_str("\n")?;
            }
            first = false;
            for _ in 1..pending.len() {
                f.write_str("  ")?;
            }
            if let Some(node) = self.cst.node(id) {
                write!(f, "{:?}", node.kind())?;
                if matches!(
                    node.kind(),
                    CstKind::Group(_) | CstKind::GenericArguments | CstKind::TypeParameters
                ) && node.closing_delimiter().is_none()
                {
                    f.write_str(" (missing closer)")?;
                }
                pending.push(node.children().iter());
            } else {
                let token = self.cst.token(id).unwrap();
                let text = self.cst.source().slice(id).unwrap();
                write!(f, "{} {text:?}", token_name(token))?;
            }
        }
        Ok(())
    }
}

impl fmt::Debug for RenderedTree<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RenderedTree")
            .field("start", &self.start)
            .finish_non_exhaustive()
    }
}

/// Names a token's lexical category without formatting its spelling. Numeric
/// labels identify the inner variant. Keep both levels exhaustive so vocabulary
/// changes require choosing a corresponding label.
fn token_name(token: &Token) -> &'static str {
    match token {
        Token::ColonColon => "ColonColon",
        Token::Colon => "Colon",
        Token::DotDot => "DotDot",
        Token::Dot => "Dot",
        Token::Arrow => "Arrow",
        Token::Plus => "Plus",
        Token::Minus => "Minus",
        Token::Star => "Star",
        Token::Percent => "Percent",
        Token::Caret => "Caret",
        Token::AmpersandAmpersand => "AmpersandAmpersand",
        Token::PipePipe => "PipePipe",
        Token::EqualsEquals => "EqualsEquals",
        Token::BangEquals => "BangEquals",
        Token::LessThanEquals => "LessThanEquals",
        Token::GreaterThanEquals => "GreaterThanEquals",
        Token::Slash => "Slash",
        Token::Bang => "Bang",
        Token::Ampersand => "Ampersand",
        Token::Pipe => "Pipe",
        Token::Comma => "Comma",
        Token::Semicolon => "Semicolon",
        Token::OpenParen => "OpenParen",
        Token::CloseParen => "CloseParen",
        Token::OpenBrace => "OpenBrace",
        Token::CloseBrace => "CloseBrace",
        Token::OpenBracket => "OpenBracket",
        Token::CloseBracket => "CloseBracket",
        Token::Equals => "Equals",
        Token::LessThan => "LessThan",
        Token::GreaterThan => "GreaterThan",
        Token::Def => "Def",
        Token::Let => "Let",
        Token::Mod => "Mod",
        Token::Type => "Type",
        Token::Identifier(_) => "Identifier",
        Token::StringLiteral(_) => "StringLiteral",
        Token::NumericLiteral(NumericLiteral::Integer(_)) => "Integer",
        Token::NumericLiteral(NumericLiteral::Decimal(_)) => "Decimal",
        Token::Trivia(_) => "Trivia",
        Token::Invalid(_) => "Invalid",
    }
}

#[cfg(test)]
mod tests;
