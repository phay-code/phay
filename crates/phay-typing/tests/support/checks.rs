//! Public comparison assertions and runner settings. Equivalence checks use the
//! library itself, not an independent semantic oracle; failures retain the
//! generated syntax through proptest's normal reporting and persistence.

use super::config::{Basic, Context};
use phay_typing::types::Dnfs;
use proptest::test_runner::{Config, FileFailurePersistence};

/// Preserves environment-controlled case counts and seeds. Each group supplies
/// a package-relative persistence path so integration tests save regressions.
pub fn config(path: &'static str) -> Config {
    Config {
        failure_persistence: Some(Box::new(FileFailurePersistence::Direct(path))),
        ..Config::default()
    }
}

pub fn assert_equivalent(ctx: &mut Context<Basic>, left: &Dnfs, right: &Dnfs) {
    assert!(
        ctx.is_equivalent(left, right),
        "not equivalent:\nleft: {}\nright: {}",
        ctx.display(left),
        ctx.display(right),
    );
}
