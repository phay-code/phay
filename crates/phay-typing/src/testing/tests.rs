use super::records::{Field, Type, Value, ValueKind, record_values, subtyping_cases};

/// All root tag sets for two ordinary variables, at both basic and record levels.
fn values() -> Vec<Value> {
    let basics: Vec<_> = (0..2)
        .flat_map(|id| {
            (0..4).map(move |tags| Value {
                tags,
                kind: ValueKind::Basic(id),
            })
        })
        .collect();
    let mut values = basics.clone();
    values.extend(record_values(&["x", "y", "fresh"], &basics, &[0, 1, 2, 3]));
    values
}

#[test]
fn record_semantic_fixtures_have_the_expected_witnesses() {
    let values = values();
    for case in subtyping_cases() {
        assert_eq!(
            case.subtype.is_subtype_on(&case.supertype, &values),
            case.expected,
            "{}",
            case.name
        );
    }
}

#[test]
fn record_field_absence_is_not_an_empty_value_type() {
    let present = Value {
        tags: 0,
        kind: ValueKind::Basic(0),
    };
    assert!(!Field::required(Type::Bottom).contains(None));
    assert!(!Field::required(Type::Bottom).contains(Some(&present)));
    assert!(Field::absent().contains(None));
    assert!(!Field::absent().contains(Some(&present)));
    assert!(Field::optional(Type::Top).contains(None));
    assert!(Field::optional(Type::Top).contains(Some(&present)));
}

#[test]
fn record_outer_variable_erasure_preserves_emptiness_not_membership() {
    let values = values();
    for nested in [
        Type::Var(0),
        Type::Var(0).complement(),
        Type::Var(0).and(Type::Var(1)),
        Type::Bottom,
    ] {
        let constructors = Type::record(vec![("x", Field::required(nested))], true);
        for positive in 0u8..4 {
            for negative in 0u8..4 {
                let mut clause = constructors.clone();
                for id in 0..2 {
                    if positive & (1 << id) != 0 {
                        clause = clause.and(Type::Var(id));
                    }
                    if negative & (1 << id) != 0 {
                        clause = clause.and(Type::Var(id).complement());
                    }
                }
                let expected_empty =
                    positive & negative != 0 || constructors.is_subtype_on(&Type::Bottom, &values);
                assert_eq!(clause.is_subtype_on(&Type::Bottom, &values), expected_empty);
            }
        }
    }
    let record = Type::record(
        vec![("x", Field::required(Type::Var(0).complement()))],
        true,
    );
    let clause = Type::Var(0).and(record.clone());
    assert!(!record.is_subtype_on(&clause, &values));
    // A global A := top would also change x: ~A to required bottom.
    assert!(!clause.is_subtype_on(&Type::Bottom, &values));
    assert!(
        clause
            .substitute(&[(0, Type::Top)])
            .is_subtype_on(&Type::Bottom, &values)
    );
}

#[test]
fn record_tallying_fixtures_require_shared_bounds_and_presence() {
    let values = values();
    let one = |field| Type::record(vec![("x", field)], false);
    let candidates = [Type::Bottom, Type::Basic(0), Type::Basic(1), Type::Top];
    let two = Type::record(
        vec![
            ("x", Field::required(Type::Var(0))),
            ("y", Field::required(Type::Var(1))),
        ],
        false,
    );
    let both_optional = Type::record(
        vec![
            ("x", Field::optional(Type::Var(0))),
            ("y", Field::optional(Type::Var(1))),
        ],
        false,
    );
    for alpha in &candidates {
        let replacements = [(0, alpha.clone())];
        let required = one(Field::required(Type::Var(0))).substitute(&replacements);
        assert_eq!(
            required.is_subtype_on(&one(Field::required(Type::Basic(0))), &values),
            alpha.is_subtype_on(&Type::Basic(0), &values)
        );
        // Even alpha := bottom cannot make an optional field mandatory.
        assert!(
            !one(Field::optional(Type::Var(0)))
                .substitute(&replacements)
                .is_subtype_on(&one(Field::required(Type::Top)), &values)
        );
        for beta in &candidates {
            let replacements = [(0, alpha.clone()), (1, beta.clone())];
            assert_eq!(
                two.substitute(&replacements)
                    .is_subtype_on(&Type::Bottom, &values),
                alpha.is_subtype_on(&Type::Bottom, &values)
                    || beta.is_subtype_on(&Type::Bottom, &values)
            );
            assert!(
                !both_optional
                    .substitute(&replacements)
                    .is_subtype_on(&Type::Bottom, &values)
            );
        }
    }
    let required = one(Field::required(Type::Var(0)));
    // One replacement must satisfy both field constraints. Separate choices
    // of Int and Str are not a solution; the empty replacement is.
    for alpha in &candidates {
        let substituted = required.substitute(&[(0, alpha.clone())]);
        let accepts_both = [0, 1]
            .into_iter()
            .all(|id| substituted.is_subtype_on(&one(Field::required(Type::Basic(id))), &values));
        assert_eq!(accepts_both, alpha.is_subtype_on(&Type::Bottom, &values));
    }
}

#[test]
fn record_isolation_bounds_keep_full_complements_and_correct_polarity() {
    let values = values();
    let record = Type::record(vec![("x", Field::required(Type::Basic(0)))], true);
    for candidate in [
        Type::Bottom,
        Type::Basic(0),
        record.clone(),
        record.clone().complement(),
        Type::Top,
    ] {
        let positive = candidate.clone().and(record.clone());
        assert_eq!(
            positive.is_subtype_on(&Type::Bottom, &values),
            candidate.is_subtype_on(&record.clone().complement(), &values)
        );
        let negative = candidate.clone().complement().and(record.clone());
        assert_eq!(
            negative.is_subtype_on(&Type::Bottom, &values),
            record.is_subtype_on(&candidate, &values)
        );
    }
    assert!(Type::Basic(0).is_subtype_on(&record.complement(), &values));
}

#[test]
fn record_protected_variables_remain_shared_after_candidate_substitution() {
    let values = values();
    let one = |ty| Type::record(vec![("x", Field::required(ty))], false);
    let subject = one(Type::Var(0));
    let target = one(Type::Var(1));
    for (replacement, expected) in [
        (Type::Bottom, true),
        (Type::Basic(0), false),
        (Type::Var(1), true),
        (Type::Top, false),
    ] {
        // Only A is substituted; B remains universally interpreted by tags.
        assert_eq!(
            subject
                .substitute(&[(0, replacement)])
                .is_subtype_on(&target, &values),
            expected
        );
    }
}

#[test]
fn record_substitution_is_simultaneous_and_preserves_nested_tags() {
    let original = Type::Var(0).and(Type::record(
        vec![("x", Field::required(Type::Var(1)))],
        false,
    ));
    let swapped = original.substitute(&[(0, Type::Var(1)), (1, Type::Var(0))]);
    let expected = Type::Var(1).and(Type::record(
        vec![("x", Field::required(Type::Var(0)))],
        false,
    ));
    assert_eq!(swapped, expected);
    let leaf = Value {
        tags: 1,
        kind: ValueKind::Basic(0),
    };
    let inner = Value {
        tags: 2,
        kind: ValueKind::Record(vec![("x", leaf)]),
    };
    assert!(swapped.contains(&inner));
    assert!(!original.contains(&inner));
    let outer = Type::record(vec![("y", Field::required(swapped))], false);
    for tags in 0..4 {
        assert!(outer.contains(&Value {
            tags,
            kind: ValueKind::Record(vec![("y", inner.clone())])
        }));
    }
}
