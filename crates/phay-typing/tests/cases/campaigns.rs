//! Seed-corpus replay and deterministic byte smoke tests run without libFuzzer
//! or nightly. libFuzzer uses these exact same entry points and assertions.

#[test]
fn retained_fuzz_corpus_replays_through_public_checks() {
    let finite: &[&[u8]] = &[
        include_bytes!("../../fuzz/seeds/finite/data"),
        include_bytes!("../../fuzz/seeds/finite/arrows"),
        include_bytes!("../../fuzz/seeds/finite/bdd"),
    ];
    for (mode, input) in finite.iter().enumerate() {
        assert_eq!(input[0] as usize % 3, mode, "seed mode/label mismatch");
        crate::fuzz_finite(input);
    }
    crate::fuzz_solver(include_bytes!("../../fuzz/seeds/solver/bounds"));
    crate::fuzz_recursive(include_bytes!("../../fuzz/seeds/recursive/guards"));
}

#[test]
fn byte_campaigns_handle_empty_truncated_and_varied_inputs() {
    for input in [&[][..], &[0], &[1], &[2]] {
        crate::fuzz_finite(input);
        crate::fuzz_solver(input);
        crate::fuzz_recursive(input);
    }
    // Fixed portable byte streams, not a replacement for coverage-guided fuzzing.
    let mut state = 0x2c59_4b17_680a_3de1u64;
    for length in 0..64 {
        let input: Vec<_> = (0..length)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
            .collect();
        crate::fuzz_finite(&input);
        crate::fuzz_solver(&input);
        crate::fuzz_recursive(&input);
    }
}
