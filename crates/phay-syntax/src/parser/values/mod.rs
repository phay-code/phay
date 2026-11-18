//! Value expressions and `def`/`let` declarations.
//!
//! Expressions include records and blocks. Blocks reuse declaration and
//! expression recognition; declaration annotations delegate to `super::types`.

mod blocks;
mod declarations;
mod expressions;
mod records;

pub(super) use declarations::parse_declaration;
pub(super) use expressions::{parse_expression, starts_expression};
