//! Value expressions and `def`/`let` declarations.
//!
//! Brace expressions select records here or delegate to the shared block
//! parser. Declarations and function parameters delegate binding patterns to
//! `super::patterns` and annotations to `super::types`.

mod declarations;
mod expressions;
mod records;

pub(super) use declarations::{parse_declaration, parse_list_declaration};
pub(super) use expressions::{parse_expression, parse_expression_until, starts_expression};
