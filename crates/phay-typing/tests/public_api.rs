//! Consumer-side conformance tests. This target compiles separately from the
//! library: helpers and tests can use only its public API.

#[cfg(test)]
mod cases;
#[cfg_attr(not(test), allow(dead_code))]
mod support;

/// Runs the bounded ground-model/BDD byte campaign. Also used by libFuzzer;
/// this function belongs to the test harness, not `phay_typing`'s public API.
pub fn fuzz_finite(input: &[u8]) {
    support::campaigns::finite(input);
}

/// Checks finite solver families against independent bounded expectations.
pub fn fuzz_solver(input: &[u8]) {
    support::campaigns::solver(input);
}

/// Checks laws on valid guarded recursive inputs decoded from arbitrary bytes.
pub fn fuzz_recursive(input: &[u8]) {
    support::campaigns::recursive(input);
}
