//! Public cursor traversal with explicit test search budgets. Limits count
//! continuations and returned families, not semantic domains or elapsed time.

use super::config::{Basic, Config, Context};
use phay_typing::tally::{Tally, TallySolution};
use std::task::Poll;

type Solution = TallySolution<Config<Basic>>;
type Cursor = Tally<Config<Basic>>;

/// Reaching either limit panics rather than returning None. Count even zero-cost
/// ready results. Individual operations and solution extraction are unpreempted.
pub struct Budget {
    steps: usize,
    families: usize,
}

impl Budget {
    pub fn new() -> Self {
        Self {
            steps: 65_536,
            families: 256,
        }
    }

    pub fn pull(&mut self, ctx: &mut Context, cursor: &mut Cursor) -> Option<Solution> {
        loop {
            assert!(self.steps > 0, "solver continuation budget exhausted");
            let allowance = self.steps.min(64);
            let mut fuel = allowance;
            let result = cursor.poll_next(ctx, &mut fuel);
            assert!(fuel <= allowance, "polling increased fuel");
            self.steps -= allowance - fuel;
            match result {
                Poll::Pending => assert!(fuel < allowance, "pending search made no progress"),
                Poll::Ready(solution) => {
                    if solution.is_some() {
                        assert!(self.families > 0, "solver family budget exhausted");
                        self.families -= 1;
                    }
                    return solution;
                }
            }
        }
    }
}

pub fn drain(ctx: &mut Context, cursor: &mut Cursor) -> Vec<Solution> {
    let mut budget = Budget::new();
    let mut solutions = Vec::new();
    while let Some(solution) = budget.pull(ctx, cursor) {
        solutions.push(solution);
    }
    assert!(cursor.next(ctx).is_none());
    assert!(matches!(cursor.poll_next(ctx, &mut 0), Poll::Ready(None)));
    solutions
}
