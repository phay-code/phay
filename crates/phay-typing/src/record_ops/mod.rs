//! Known-label record operations via streamed temporary positive forms.
//!
//! Operational widening stays separate from exact checking, normalization, and
//! simplification. [`crate::records`] supplies field algebra and label alignment;
//! this module schedules decomposition and applies the transformations.

use crate::bdd::{BddPath, BddPaths};
use crate::records::{RecordComponents, field};
use crate::types::{
    Dnfs, FieldType, LabelId, Record, RecordAtom, RecordOpenness, RecordOperationError, TypeConfig,
    TypeContext,
};
use std::rc::Rc;

/// One positive temporary operation form (2023 record paper, Section 4.1).
/// Fields and openness constrain the constructor; `extra` additionally requires
/// a present field outside its explicit labels. It is never stored as a BDD atom.
struct PositiveRecord {
    /// Canonical explicit fields and the positive open/closed default.
    record: Record,
    /// Some field outside `record.fields` must be present.
    extra: bool,
}

/// One deferred partition step. All choices are alternatives for operation
/// forms, unlike the conjunctive assignments in an emptiness proof. Each frame
/// keeps an immutable field snapshot; no exponential family is built up front.
struct Partition {
    /// Immutable field intersection after the exclusions assigned so far.
    fields: Rc<[FieldType]>,
    /// Next negative constructor to assign.
    index: usize,
    /// Next explicit field; `fields.len()` is the additional-fields choice.
    choice: usize,
    /// Whether a previous negative was assigned outside the explicit labels.
    extra: bool,
}

/// Streams positive forms over unfolded outer record paths. Nested references
/// and variables are preserved. The cursor borrows no context and is local to
/// one operation with fixed definitions; it never normalizes BDDs.
struct PositiveRecords {
    /// Remaining clauses in one unfolded record-kind BDD.
    paths: BddPaths,
    /// Operated-on labels to include before decomposing each clause.
    additional: Vec<LabelId>,
    /// Label alignment and constructors of the current path only.
    components: Option<RecordComponents>,
    /// Depth-first unvisited assignments for that path; no forms are cached.
    pending: Vec<Partition>,
    /// Deterministic test guard, not an operational search allowance.
    #[cfg(test)]
    remaining_steps: Option<usize>,
}

impl PositiveRecords {
    /// Starts without processing any paths. `unfolded` must be record-only,
    /// reference-free at the outer level, and owned by `context`.
    fn new<T: TypeConfig>(
        context: &TypeContext<T>,
        unfolded: Dnfs,
        additional: &[LabelId],
    ) -> Self {
        Self {
            paths: context.records.paths(unfolded.records),
            additional: additional.to_vec(),
            components: None,
            pending: Vec::new(),
            #[cfg(test)]
            remaining_steps: None,
        }
    }

    /// Splits only outer constructors. Discarding variable literals is a sound
    /// operational widening, not the emptiness equivalence used by the checker.
    fn constructors<V, D>(atoms: Vec<RecordAtom<V, D>>) -> Vec<Record> {
        atoms
            .into_iter()
            .filter_map(|atom| match atom {
                RecordAtom::Record(record) => Some(record),
                RecordAtom::Var(_) => None,
                RecordAtom::Ref(_, _) => unreachable!("operation input has been unfolded"),
            })
            .collect()
    }

    /// Expands exclusions one violating field/default at a time (equation 13).
    /// Reject empty required fields before an update/deletion can overwrite the
    /// contradiction. An additional-field branch is possible precisely when
    /// `extra_is_covered` is false; it retains `extra` until the operation acts.
    fn next<T: TypeConfig>(&mut self, context: &mut TypeContext<T>) -> Option<PositiveRecord> {
        loop {
            #[cfg(test)]
            if let Some(steps) = &mut self.remaining_steps {
                assert!(*steps > 0, "positive record form step limit reached");
                *steps -= 1;
            }
            if let Some(Partition {
                fields,
                index,
                choice,
                extra,
            }) = self.pending.pop()
            {
                let components = self.components.as_ref().unwrap();
                if fields.iter().any(|field| {
                    !field.allows_absence
                        && context.is_subtype(&field.value_type, &context.bottom())
                }) {
                    continue;
                }
                if index == components.negative.len() {
                    return Some(PositiveRecord {
                        record: components.record(&fields),
                        extra,
                    });
                }
                if choice < fields.len() {
                    let next = components.exclude(context, &fields, index, choice).into();
                    self.pending.push(Partition {
                        fields,
                        index,
                        choice: choice + 1,
                        extra,
                    });
                    self.pending.push(Partition {
                        fields: next,
                        index: index + 1,
                        choice: 0,
                        extra,
                    });
                } else if !components.extra_is_covered(index) {
                    self.pending.push(Partition {
                        fields,
                        index: index + 1,
                        choice: 0,
                        extra: true,
                    });
                }
                continue;
            }
            let BddPath { positive, negative } = context.records.next_path(&mut self.paths)?;
            let positive = Self::constructors(positive);
            let negative = Self::constructors(negative);
            let components =
                RecordComponents::with_labels(context, &positive, negative, &self.additional);
            self.pending.push(Partition {
                fields: components.fields.clone().into(),
                index: 0,
                choice: 0,
                extra: false,
            });
            self.components = Some(components);
        }
    }
}

impl<T: TypeConfig> TypeContext<T> {
    /// Looks up field `label` in a record type.
    ///
    /// Returns a [`FieldType`] with the field's possible values in `value_type`.
    /// `allows_absence` says whether a missing field is allowed. For a field
    /// that must be missing, these are bottom and `true`. For bottom input, they are
    /// bottom and `false`: there are no input records to read from.
    /// Missing fields do not produce a nil value or an error; your language
    /// decides how to handle them.
    ///
    /// Without type variables, the result is exact. With variables, it can
    /// include extra values or allow absence, even when a choice of variable
    /// types leaves no input records. Variables inside field types are kept;
    /// restrictions expressed with variables on the whole input record are
    /// not carried over.
    ///
    /// Input types must belong to this context. Recursive definitions must meet
    /// [`Self::is_subtype`]'s input requirements and stay fixed during the call.
    /// This method does not create or change definitions. It can allocate
    /// substantial storage and internal variables, with no work or time limit.
    ///
    /// # Errors
    ///
    /// Returns [`RecordOperationError::NotRecord`] if `record` can contain
    /// non-record values. Bottom is accepted.
    ///
    /// # Panics
    ///
    /// Panics if a reached reference is undefined or has the wrong arity.
    pub fn record_project(
        &mut self,
        record: &Dnfs,
        label: &T::Label,
    ) -> Result<FieldType, RecordOperationError> {
        let record = self.operation_record(record)?;
        let label = self.intern_label(label.clone());
        let mut forms = PositiveRecords::new(self, record, &[label]);
        let mut result = FieldType::required(self.bottom());
        while let Some(form) = forms.next(self) {
            debug_assert!(!form.extra || form.record.openness == RecordOpenness::Open);
            let next = field(self, &form.record, label);
            result.value_type = self.union(&result.value_type, &next.value_type);
            result.allows_absence |= next.allows_absence;
        }
        Ok(result)
    }

    /// Inserts or replaces field `label` in a record type.
    ///
    /// Returns a new type with `label` required and its values restricted to
    /// `value`. The input type is unchanged. If `record` or `value` is bottom,
    /// the result is bottom: no updated record can be produced.
    ///
    /// The result includes every possible updated record, but can also include
    /// extra records. For example, a requirement that at least one unspecified
    /// field must exist can be lost. Variables and constraints inside unchanged
    /// field types are preserved, but restrictions expressed with variables on
    /// the whole input record are not carried over.
    ///
    /// Context and recursive-input requirements, errors, and panics are the
    /// same as for [`Self::record_project`].
    ///
    /// Insert a required field, then remove it:
    ///
    /// ```
    /// use phay_typing::types::{RecordOperationError, RecordOpenness, TypeConfig, TypeContext};
    ///
    /// fn set_and_remove<T: TypeConfig>(
    ///     ctx: &mut TypeContext<T>, label: T::Label,
    /// ) -> Result<(), RecordOperationError> {
    ///     let empty = ctx.record([], RecordOpenness::Closed);
    ///     let updated = ctx.record_update(&empty, label.clone(), &ctx.top())?;
    ///     assert!(!ctx.record_project(&updated, &label)?.allows_absence);
    ///     let deleted = ctx.record_delete(&updated, &label)?;
    ///     assert!(ctx.record_project(&deleted, &label)?.allows_absence);
    ///     Ok(())
    /// }
    /// ```
    pub fn record_update(
        &mut self,
        record: &Dnfs,
        label: T::Label,
        value: &Dnfs,
    ) -> Result<Dnfs, RecordOperationError> {
        let record = self.operation_record(record)?;
        if record.records == self.records.bottom() || *value == self.bottom() {
            return Ok(self.bottom());
        }
        let label = self.intern_label(label);
        let mut forms = PositiveRecords::new(self, record, &[label]);
        let mut result = self.bottom();
        while let Some(mut form) = forms.next(self) {
            let index = form
                .record
                .fields
                .binary_search_by_key(&label, |(id, _)| *id)
                .unwrap();
            form.record.fields[index].1 = FieldType::required(*value);
            // Drop only the positive form's outer existence constraint.
            let next = self.intern_record(form.record);
            result = self.union(&result, &next);
        }
        Ok(result)
    }

    /// Removes field `label` from a record type.
    ///
    /// Returns a new type that forbids `label`, even if the input allows
    /// additional fields. The input type is unchanged. Removing a field that
    /// is already missing is allowed. Bottom input returns bottom.
    ///
    /// The result includes every possible record after deletion, but can also
    /// include extra records, with the same precision limits as
    /// [`Self::record_update`]. Context and recursive-input requirements, errors,
    /// and panics are the same as for [`Self::record_project`].
    pub fn record_delete(
        &mut self,
        record: &Dnfs,
        label: &T::Label,
    ) -> Result<Dnfs, RecordOperationError> {
        let record = self.operation_record(record)?;
        let label = self.intern_label(label.clone());
        let mut forms = PositiveRecords::new(self, record, &[label]);
        let mut result = self.bottom();
        while let Some(mut form) = forms.next(self) {
            let index = form
                .record
                .fields
                .binary_search_by_key(&label, |(id, _)| *id)
                .unwrap();
            form.record.fields[index].1 = self.absent_field();
            let next = self.intern_record(form.record);
            result = self.union(&result, &next);
        }
        Ok(result)
    }

    /// Combines two record types, giving fields from `right` priority.
    ///
    /// Returns a new type; neither input is changed. A field present on the
    /// right replaces the same field on the left. If a right-hand field is
    /// optional and missing, the left-hand field is kept, not deleted. For
    /// example, combining `{ x: Int }` with `{ x: Str }` gives `{ x: Str }`.
    /// The result allows additional fields when either input does.
    ///
    /// The result includes every possible combined record, but can also include
    /// extra records, with the same precision limits as [`Self::record_update`].
    /// Bottom on either side returns bottom, but both inputs must still contain
    /// only records. Context and recursive-input requirements, errors, and panics
    /// are the same as for [`Self::record_project`].
    pub fn record_concat(
        &mut self,
        left: &Dnfs,
        right: &Dnfs,
    ) -> Result<Dnfs, RecordOperationError> {
        let left = self.operation_record(left)?;
        let right = self.operation_record(right)?;
        if left.records == self.records.bottom() || right.records == self.records.bottom() {
            return Ok(self.bottom());
        }
        let mut left_forms = PositiveRecords::new(self, left, &[]);
        let mut result = self.bottom();
        while let Some(left) = left_forms.next(self) {
            let mut right_forms = PositiveRecords::new(self, right, &[]);
            while let Some(right) = right_forms.next(self) {
                let next = self.merge_records(&left.record, &right.record);
                result = self.union(&result, &next);
            }
        }
        Ok(result)
    }

    /// Validates the whole operand, then unfolds only its record-kind outer
    /// references. Non-record portions must be semantically empty, not merely
    /// stored as bottom. Do not unfold nested field references here.
    fn operation_record(&mut self, record: &Dnfs) -> Result<Dnfs, RecordOperationError> {
        let universe = Dnfs {
            records: self.records.top(),
            ..self.bottom()
        };
        if !self.is_subtype(record, &universe) {
            return Err(RecordOperationError::NotRecord);
        }
        let mut unfolded = Dnfs {
            records: record.records,
            ..self.bottom()
        };
        while self.has_top_level_references(&unfolded) {
            unfolded = self.unfold_references(&unfolded);
        }
        Ok(unfolded)
    }

    /// Merges two positive constructor parts after their outer existence flags
    /// have been discarded (2023 record paper, equations 15--16). Resolve both
    /// defaults at every explicit label; a missing right field falls back left.
    fn merge_records(&mut self, left: &Record, right: &Record) -> Dnfs {
        let mut labels: Vec<_> = left
            .fields
            .iter()
            .chain(&right.fields)
            .map(|(label, _)| *label)
            .collect();
        labels.sort_unstable();
        labels.dedup();
        let fields = labels
            .into_iter()
            .map(|label| {
                let first = field(self, left, label);
                let second = field(self, right, label);
                let value_type = if second.allows_absence {
                    self.union(&first.value_type, &second.value_type)
                } else {
                    second.value_type
                };
                (
                    label,
                    FieldType {
                        value_type,
                        allows_absence: first.allows_absence && second.allows_absence,
                    },
                )
            })
            .collect();
        let openness =
            if left.openness == RecordOpenness::Open || right.openness == RecordOpenness::Open {
                RecordOpenness::Open
            } else {
                RecordOpenness::Closed
            };
        self.intern_record(Record { fields, openness })
    }
}

#[cfg(test)]
mod tests;
