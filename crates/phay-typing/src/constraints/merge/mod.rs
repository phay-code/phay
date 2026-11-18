//! Combine one conjunction of normalized bounds into per-variable intervals.
//!
//! Multiple lower requirements become their union; multiple upper requirements
//! become their intersection. Missing sides default to bottom and top. These
//! operations preserve the solution set and well-ordering of the input bounds,
//! but do not establish that an interval's lower bound fits inside its upper
//! bound. That check belongs to [`saturate`](super::saturate).
//!
//! Keep merging independent of reference unfolding, semantic subtyping, and
//! BDD normalization. Bounds describe full types, not separate assignments for
//! each kind. This is the merge stage of [Polymorphic Functions, Part 2],
//! Appendix C.1.2, Figure 8.
//!
//! [Polymorphic Functions, Part 2]: https://www.irif.fr/~gc/papers/polydeuces-part2.pdf

use super::{Bound, BoundsRow, VariableRegistry, VariableRole};
use crate::types::{TypeConfig, TypeContext};

/// Stores one interval per encountered substitutable variable, sorted by query ID.
///
/// A missing row imposes no requirements. A present row may still be inconsistent;
/// only saturation can establish solvability. Derived equality compares stored
/// IDs and handles, not semantic equivalence or equality of solution families.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct MergedConstraintSet {
    /// Unique variable IDs in increasing order; all types share the query context.
    rows: Vec<BoundsRow>,
}

impl MergedConstraintSet {
    /// Borrows intervals in increasing query-ID order, including inconsistent ones.
    pub(crate) fn rows(&self) -> &[BoundsRow] {
        &self.rows
    }

    /// Adds a conjunction by unioning lowers and intersecting uppers.
    ///
    /// Existing rows and incoming bounds must use this context and registry.
    /// Bounds must be well-ordered, as produced by the normalizer: top-level
    /// variables in each bound type follow its isolated variable. Boolean merging
    /// preserves that invariant without examining nested components.
    ///
    /// Insert new rows at their sorted position with bottom/top defaults. Skip
    /// exact duplicate handles, but do not call semantic equality or reject an
    /// inconsistent interval here; saturation still needs all accumulated bounds.
    ///
    /// # Panics
    ///
    /// Panics for an out-of-range or protected isolated variable. Context mixing
    /// and in-range IDs from another registry are not detected.
    pub(crate) fn extend<T: TypeConfig>(
        &mut self,
        context: &mut TypeContext<T>,
        registry: &VariableRegistry<T::Var>,
        bounds: &[Bound],
    ) {
        for &bound in bounds {
            let (variable, ty) = match bound {
                Bound::Lower { variable, ty } | Bound::Upper { variable, ty } => (variable, ty),
            };
            assert_eq!(
                registry.role(variable),
                VariableRole::Substitutable,
                "cannot merge a bound on a protected variable"
            );
            let index = match self
                .rows
                .binary_search_by_key(&variable, |row| row.variable)
            {
                Ok(index) => index,
                Err(index) => {
                    self.rows.insert(index, BoundsRow::new(variable, context));
                    index
                }
            };
            let row = &mut self.rows[index];
            match bound {
                Bound::Lower { .. } if row.lower != ty => {
                    row.lower = context.union(&row.lower, &ty);
                }
                Bound::Upper { .. } if row.upper != ty => {
                    row.upper = context.intersect(&row.upper, &ty);
                }
                _ => {}
            }
        }
    }
}

#[cfg(test)]
mod tests;
