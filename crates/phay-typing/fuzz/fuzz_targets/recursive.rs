#![no_main]
libfuzzer_sys::fuzz_target!(|input: &[u8]| phay_typing_fuzz_harness::fuzz_recursive(input));
