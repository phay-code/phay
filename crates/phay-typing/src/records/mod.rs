//! Symbolic field operations and the finite label view of a record clause.
//!
//! This module does not decide emptiness, unfold references, or enumerate
//! partitions. The subtype checker, independent normalizer, and record operations
//! schedule those separately. All stored value handles and label IDs belong to
//! one context.

use crate::types::{FieldType, LabelId, Record, RecordOpenness, TypeConfig, TypeContext};

/// Intersects presence permissions independently of the full value types.
fn intersect<T: TypeConfig>(
    context: &mut TypeContext<T>,
    left: FieldType,
    right: FieldType,
) -> FieldType {
    FieldType {
        value_type: context.intersect(&left.value_type, &right.value_type),
        allows_absence: left.allows_absence && right.allows_absence,
    }
}

/// Removes both the excluded present values and its permission for absence.
fn difference<T: TypeConfig>(
    context: &mut TypeContext<T>,
    left: FieldType,
    right: FieldType,
) -> FieldType {
    FieldType {
        value_type: context.diff(&left.value_type, &right.value_type),
        allows_absence: left.allows_absence && !right.allows_absence,
    }
}

/// Resolves an explicit override or the constructor's open/closed default.
/// Stored fields must be sorted by internal label identity.
pub(crate) fn field<T: TypeConfig>(
    context: &TypeContext<T>,
    record: &Record,
    label: LabelId,
) -> FieldType {
    match record.fields.binary_search_by_key(&label, |(id, _)| *id) {
        Ok(index) => record.fields[index].1,
        Err(_) if record.openness == RecordOpenness::Open => FieldType::optional(context.top()),
        Err(_) => context.absent_field(),
    }
}

/// A clause's positive field intersection and excluded record constructors.
///
/// Labels include every explicit label in either polarity and any requested
/// operation labels, not the context's entire registry. Each negative constructor
/// must be violated at one of these labels or outside this set (Proposition 3.6
/// of the 2026 row paper). The latter
/// case permits a fresh present field precisely when all positives are open
/// and the assigned negative is closed. Several such negatives can share that
/// witness. No temporary existence approximation is used for checking.
pub(crate) struct RecordComponents {
    /// Ordered finite set used to align all explicit overrides and defaults.
    labels: Vec<LabelId>,
    /// Positive intersection; an empty positive list starts at optional top.
    pub(crate) fields: Vec<FieldType>,
    /// Negative constructors in clause encounter order, not alternative clauses.
    pub(crate) negative: Vec<Record>,
    /// Whether the positive intersection permits fields outside `labels`.
    open: bool,
}

impl RecordComponents {
    /// Builds only the finite field intersection, leaving partitions deferred.
    /// Field values retain variables, nested constructors, and references.
    pub(crate) fn new<T: TypeConfig>(
        context: &mut TypeContext<T>,
        positive: &[Record],
        negative: Vec<Record>,
    ) -> Self {
        Self::with_labels(context, positive, negative, &[])
    }

    /// Includes operated-on labels before positive operation forms are derived.
    /// They receive the positive constructors' defaults, not optional top unless
    /// every positive permits it. Checking uses `new` with no extra labels.
    pub(crate) fn with_labels<T: TypeConfig>(
        context: &mut TypeContext<T>,
        positive: &[Record],
        negative: Vec<Record>,
        additional: &[LabelId],
    ) -> Self {
        let mut labels: Vec<_> = positive
            .iter()
            .chain(&negative)
            .flat_map(|record| record.fields.iter().map(|(label, _)| *label))
            .chain(additional.iter().copied())
            .collect();
        labels.sort_unstable();
        labels.dedup();
        let fields = labels
            .iter()
            .map(|&label| {
                positive
                    .iter()
                    .fold(FieldType::optional(context.top()), |accumulator, record| {
                        let next = field(context, record, label);
                        intersect(context, accumulator, next)
                    })
            })
            .collect();
        Self {
            labels,
            fields,
            negative,
            open: positive
                .iter()
                .all(|record| record.openness == RecordOpenness::Open),
        }
    }

    /// Builds the constructor part of one positive operation form. `fields`
    /// must have the same alignment as this clause's fields; existence outside
    /// these labels is represented separately by the operation cursor.
    pub(crate) fn record(&self, fields: &[FieldType]) -> Record {
        debug_assert_eq!(fields.len(), self.labels.len());
        Record {
            fields: self
                .labels
                .iter()
                .copied()
                .zip(fields.iter().copied())
                .collect(),
            openness: if self.open {
                RecordOpenness::Open
            } else {
                RecordOpenness::Closed
            },
        }
    }

    /// Refines just one field for a violation of negative `index` at `label`.
    /// The caller streams assignments, never materializing their Cartesian product.
    pub(crate) fn exclude<T: TypeConfig>(
        &self,
        context: &mut TypeContext<T>,
        fields: &[FieldType],
        index: usize,
        label: usize,
    ) -> Vec<FieldType> {
        let mut next = fields.to_vec();
        let excluded = field(context, &self.negative[index], self.labels[label]);
        next[label] = difference(context, next[label], excluded);
        next
    }

    /// Whether a named-field violation leaves its accumulator exactly unchanged.
    /// Such an assignment imposes no extra restriction; all other assignments
    /// for this negative only narrow the fields. Handle equality is a sufficient
    /// identity test, not a complete semantic disjointness check.
    pub(crate) fn has_unchanged_exclusion<T: TypeConfig>(
        &self,
        context: &mut TypeContext<T>,
        fields: &[FieldType],
        index: usize,
    ) -> bool {
        fields.iter().enumerate().any(|(label, &current)| {
            let excluded = field(context, &self.negative[index], self.labels[label]);
            difference(context, current, excluded) == current
        })
    }

    /// Whether assigning this negative to an additional-field violation is
    /// impossible. Closed positives forbid that witness; open negatives accept
    /// every additional field. Either condition discharges this assignment and
    /// all its extensions without looking inside any field values.
    pub(crate) fn extra_is_covered(&self, index: usize) -> bool {
        !self.open || self.negative[index].openness == RecordOpenness::Open
    }
}

#[cfg(test)]
mod tests;
