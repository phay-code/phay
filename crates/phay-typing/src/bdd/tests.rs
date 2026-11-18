use super::*;
use proptest::prelude::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Atom {
    Int,
    Str,
    Bool,
}

impl fmt::Display for Atom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Atom::Int => "Int",
            Atom::Str => "Str",
            Atom::Bool => "Bool",
        })
    }
}

fn assert_structurally_equal(ctx: &mut BddContext<Atom>, u: Bdd, v: Bdd) {
    let nu = ctx.normalize(u);
    let nv = ctx.normalize(v);
    assert_eq!(nu, nv);
}

fn paired_union(size: usize, blocked: bool) -> (BddContext<usize>, Bdd) {
    let mut ctx = BddContext::new();
    if blocked {
        for atom in 0..2 * size {
            ctx.atom(atom);
        }
    } else {
        for i in 0..size {
            ctx.atom(i);
            ctx.atom(size + i);
        }
    }
    let mut root = ctx.bottom();
    for i in (0..size).rev() {
        let a = ctx.atom(i);
        let b = ctx.atom(size + i);
        let pair = ctx.intersect(a, b);
        root = ctx.union(pair, root);
    }
    (ctx, root)
}

fn reachable_nodes<A>(ctx: &BddContext<A>, root: Bdd) -> usize {
    let mut seen = std::collections::HashSet::new();
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        if node.is_terminal() || !seen.insert(node) {
            continue;
        }
        let node = &ctx.nodes[index(node)];
        pending.extend([node.high, node.lazy, node.low]);
    }
    seen.len()
}

#[test]
fn adversarial_paired_unions_stay_linear_under_blocked_and_interleaved_orders() {
    // OR_i (a_i & b_i). Blocked ordering makes the ordinary reduced BDD
    // exponential, but the lazy representation and its n paths stay small.
    for size in [32, 128, 512] {
        for blocked in [false, true] {
            let (ctx, root) = paired_union(size, blocked);
            assert!(ctx.node_count() <= 4 * size);
            let before = ctx.node_count();
            let mut paths = ctx.paths(root);
            for i in 0..size {
                assert_eq!(
                    ctx.next_path(&mut paths),
                    Some(BddPath {
                        positive: vec![i, size + i],
                        negative: vec![],
                    })
                );
                assert!(paths.pending.len() <= 4 * size);
            }
            assert_eq!(ctx.next_path(&mut paths), None);
            assert_eq!(ctx.node_count(), before);
        }
    }
}

#[test]
fn adversarial_small_normalization_controls_demonstrate_exponential_growth() {
    // Deliberately normalize only small controls, never the large fixtures.
    for size in [4, 8, 12] {
        for blocked in [false, true] {
            let (mut ctx, root) = paired_union(size, blocked);
            let normalized = ctx.normalize(root);
            let expected = if blocked {
                (1 << (size + 1)) - 2
            } else {
                2 * size
            };
            assert_eq!(reachable_nodes(&ctx, normalized), expected);
            if !blocked {
                let mut paths = ctx.paths(normalized);
                let mut count = 0;
                while ctx.next_path(&mut paths).is_some() {
                    count += 1;
                }
                // A small ordinary BDD can still have exponentially many
                // disjoint paths; the unnormalized fixture has only size.
                assert_eq!(count, (1 << size) - 1);
            }
        }
    }
}

#[test]
fn adversarial_shared_prefixes_do_not_eagerly_enumerate_exponential_paths() {
    for depth in [32, 128, 512] {
        let mut ctx = BddContext::new();
        for atom in 0..=depth {
            ctx.atom(atom);
        }
        let mut root = ctx.atom(depth);
        // Each level offers high/lazy paths to the same tail: 2^depth paths
        // in a linear DAG. Pulling/cloning a prefix must not collect them all.
        for atom in (0..depth).rev() {
            root = ctx.mk_node(atom, root, root, ctx.bottom());
        }
        assert!(ctx.node_count() <= 2 * depth + 1);
        let before = ctx.node_count();
        let mut paths = ctx.paths(root);
        let first = ctx.next_path(&mut paths).unwrap();
        assert_eq!(first.positive, (0..=depth).collect::<Vec<_>>());
        let mut clone = paths.clone();
        let second = ctx.next_path(&mut paths).unwrap();
        assert_eq!(
            second.positive,
            (0..depth - 1).chain([depth]).collect::<Vec<_>>()
        );
        assert_eq!(ctx.next_path(&mut clone), Some(second));
        assert!(paths.pending.len() <= 2 * (depth + 1));
        assert_eq!(ctx.node_count(), before);
    }
}

#[test]
fn terminals_are_distinct_and_stable() {
    let ctx: BddContext<Atom> = BddContext::new();
    assert_ne!(ctx.top(), ctx.bottom());
    assert_eq!(ctx.top(), ctx.top());
    assert_eq!(ctx.bottom(), ctx.bottom());
}

#[test]
fn terminals_do_not_allocate_nodes() {
    let ctx: BddContext<Atom> = BddContext::new();
    let _ = (ctx.top(), ctx.bottom());
    assert!(ctx.nodes.is_empty());
    assert!(ctx.atoms.is_empty());
}

#[test]
fn atom_node_branches_to_both_terminals() {
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    assert_ne!(int, ctx.top());
    assert_ne!(int, ctx.bottom());
    assert_eq!(ctx.node_atom(int), &Atom::Int);
    assert_eq!(ctx.high(int), ctx.top());
    assert_eq!(ctx.lazy(int), ctx.bottom());
    assert_eq!(ctx.low(int), ctx.bottom());
}

#[test]
fn distinct_atoms_get_distinct_handles() {
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    let string = ctx.atom(Atom::Str);
    let boolean = ctx.atom(Atom::Bool);
    assert_ne!(int, string);
    assert_ne!(string, boolean);
    assert_ne!(int, boolean);
    assert_eq!(ctx.atoms.len(), 3);
    assert_eq!(ctx.nodes.len(), 3);
}

#[test]
fn repeated_atoms_deduplicate_to_a_single_handle() {
    let mut ctx = BddContext::new();
    let first = ctx.atom(Atom::Int);
    let second = ctx.atom(Atom::Int);
    assert_eq!(first, second);
    assert_eq!(ctx.atoms.len(), 1);
    assert_eq!(ctx.nodes.len(), 1);
}

#[test]
fn identical_internal_nodes_deduplicate() {
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    let string = ctx.atom(Atom::Str);
    let first = ctx.mk_node(Atom::Int, ctx.top(), string, ctx.bottom());
    let second = ctx.mk_node(Atom::Int, ctx.top(), string, ctx.bottom());
    assert_ne!(int, first);
    assert_eq!(first, second);
    assert_eq!(ctx.nodes.len(), 3);
}

#[test]
fn redundant_node_collapses_to_its_branches() {
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    let nodes_before = ctx.nodes.len();
    let collapsed = ctx.mk_node(Atom::Str, int, ctx.bottom(), int);
    assert_eq!(collapsed, int);
    assert_eq!(ctx.nodes.len(), nodes_before);
    assert!(!ctx.atoms.contains(&Atom::Str));
}

#[test]
fn equal_branches_collapse_to_their_union_with_the_pending_part() {
    // (atom ∧ x) ∪ lazy ∪ (¬atom ∧ x) = x ∪ lazy.
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    let string = ctx.atom(Atom::Str);
    let either = ctx.union(int, string);
    let collapsed = ctx.mk_node(Atom::Int, int, string, int);
    assert_eq!(collapsed, either);
}

#[test]
fn top_pending_part_collapses_the_whole_node() {
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    let string = ctx.atom(Atom::Str);
    let node = ctx.mk_node(Atom::Int, int, ctx.top(), string);
    assert_eq!(node, ctx.top());
}

#[test]
fn atoms_intern_in_first_use_order() {
    let mut ctx = BddContext::new();
    let _ = ctx.atom(Atom::Int);
    let _ = ctx.atom(Atom::Str);
    let _ = ctx.atom(Atom::Int);
    assert_eq!(ctx.atoms, vec![Atom::Int, Atom::Str]);
}

#[cfg(debug_assertions)]
#[should_panic]
#[test]
fn out_of_order_nodes_are_rejected() {
    let mut ctx = BddContext::new();
    let string = ctx.atom(Atom::Str);
    let _ = ctx.mk_node(Atom::Int, ctx.top(), string, ctx.bottom());
}

fn three_atoms(ctx: &mut BddContext<Atom>) -> (Bdd, Bdd, Bdd) {
    (
        ctx.atom(Atom::Int),
        ctx.atom(Atom::Str),
        ctx.atom(Atom::Bool),
    )
}

fn all_paths<A: Clone>(ctx: &BddContext<A>, root: Bdd) -> Vec<BddPath<A>> {
    let mut cursor = ctx.paths(root);
    let mut result = Vec::new();
    while let Some(path) = ctx.next_path(&mut cursor) {
        result.push(path);
    }
    result
}

#[test]
fn paths_of_terminals() {
    let ctx: BddContext<Atom> = BddContext::new();
    assert!(all_paths(&ctx, ctx.bottom()).is_empty());
    assert_eq!(
        all_paths(&ctx, ctx.top()),
        vec![BddPath {
            positive: vec![],
            negative: vec![],
        }]
    );
}

#[test]
fn paths_record_literal_polarity() {
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    let not_int = ctx.not(int);
    assert_eq!(
        all_paths(&ctx, int),
        vec![BddPath {
            positive: vec![Atom::Int],
            negative: vec![],
        }]
    );
    assert_eq!(
        all_paths(&ctx, not_int),
        vec![BddPath {
            positive: vec![],
            negative: vec![Atom::Int],
        }]
    );
}

#[test]
fn lazy_paths_do_not_add_the_current_atom() {
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    let string = ctx.atom(Atom::Str);
    let either = ctx.union(int, string);
    assert_eq!(
        all_paths(&ctx, either),
        vec![
            BddPath {
                positive: vec![Atom::Int],
                negative: vec![],
            },
            BddPath {
                positive: vec![Atom::Str],
                negative: vec![],
            },
        ]
    );
}

#[test]
fn paths_cover_all_three_branches() {
    let mut ctx = BddContext::new();
    let (_, string, boolean) = three_atoms(&mut ctx);
    let root = ctx.mk_node(Atom::Int, string, boolean, ctx.top());
    assert_eq!(
        all_paths(&ctx, root),
        vec![
            BddPath {
                positive: vec![Atom::Int, Atom::Str],
                negative: vec![],
            },
            BddPath {
                positive: vec![Atom::Bool],
                negative: vec![],
            },
            BddPath {
                positive: vec![],
                negative: vec![Atom::Int],
            },
        ]
    );
}

#[test]
fn nested_lazy_paths_keep_ancestor_literals() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let either = ctx.union(string, boolean);
    let both = ctx.intersect(int, either);
    assert_eq!(
        all_paths(&ctx, both),
        vec![
            BddPath {
                positive: vec![Atom::Int, Atom::Str],
                negative: vec![],
            },
            BddPath {
                positive: vec![Atom::Int, Atom::Bool],
                negative: vec![],
            },
        ]
    );
}

#[test]
fn shared_subdiagrams_are_visited_under_each_prefix() {
    let mut ctx = BddContext::new();
    let _ = ctx.atom(Atom::Int);
    let string = ctx.atom(Atom::Str);
    let root = ctx.mk_node(Atom::Int, string, string, ctx.bottom());
    assert_eq!(
        all_paths(&ctx, root),
        vec![
            BddPath {
                positive: vec![Atom::Int, Atom::Str],
                negative: vec![],
            },
            BddPath {
                positive: vec![Atom::Str],
                negative: vec![],
            },
        ]
    );
}

#[test]
fn path_traversal_does_not_allocate_nodes() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let either = ctx.union(int, string);
    let root = ctx.union(either, boolean);
    let before = ctx.node_count();
    let _ = all_paths(&ctx, root);
    assert_eq!(ctx.node_count(), before);
}

#[test]
fn paths_can_resume_after_context_mutation() {
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    let string = ctx.atom(Atom::Str);
    let either = ctx.union(int, string);
    let mut cursor = ctx.paths(either);
    assert_eq!(
        ctx.next_path(&mut cursor),
        Some(BddPath {
            positive: vec![Atom::Int],
            negative: vec![],
        })
    );
    let boolean = ctx.atom(Atom::Bool);
    let _ = ctx.intersect(either, boolean);
    assert_eq!(
        ctx.next_path(&mut cursor),
        Some(BddPath {
            positive: vec![Atom::Str],
            negative: vec![],
        })
    );
    assert_eq!(ctx.next_path(&mut cursor), None);
}

#[test]
fn cloned_paths_resume_independently() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let tail = ctx.union(string, boolean);
    let root = ctx.intersect(int, tail);
    let before = ctx.node_count();
    let mut first = ctx.paths(root);
    assert_eq!(
        ctx.next_path(&mut first),
        Some(BddPath {
            positive: vec![Atom::Int, Atom::Str],
            negative: vec![]
        })
    );
    let mut second = first.clone();
    let expected = Some(BddPath {
        positive: vec![Atom::Int, Atom::Bool],
        negative: vec![],
    });
    assert_eq!(ctx.next_path(&mut first), expected);
    assert_eq!(ctx.next_path(&mut first), None);
    assert_eq!(ctx.next_path(&mut second), expected);
    assert_eq!(ctx.next_path(&mut second), None);
    assert_eq!(ctx.node_count(), before);
}

#[test]
fn union_with_top_and_bottom() {
    let mut ctx = BddContext::new();
    let (int, _, _) = three_atoms(&mut ctx);
    assert_eq!(ctx.union(int, ctx.bottom()), int);
    assert_eq!(ctx.union(ctx.bottom(), int), int);
    assert_eq!(ctx.union(int, ctx.top()), ctx.top());
    assert_eq!(ctx.union(ctx.top(), int), ctx.top());
    assert_eq!(ctx.union(ctx.top(), ctx.bottom()), ctx.top());
}

#[test]
fn intersect_with_top_and_bottom() {
    let mut ctx = BddContext::new();
    let (int, _, _) = three_atoms(&mut ctx);
    assert_eq!(ctx.intersect(int, ctx.top()), int);
    assert_eq!(ctx.intersect(ctx.top(), int), int);
    assert_eq!(ctx.intersect(int, ctx.bottom()), ctx.bottom());
    assert_eq!(ctx.intersect(ctx.bottom(), int), ctx.bottom());
    assert_eq!(ctx.intersect(ctx.top(), ctx.bottom()), ctx.bottom());
}

#[test]
fn union_parks_on_mismatched_heads() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let string_or_bool = ctx.union(string, boolean);
    let before = ctx.nodes.len();
    let either = ctx.union(int, string_or_bool);
    assert_eq!(ctx.nodes.len(), before + 1);
    assert_eq!(ctx.node_atom(either), &Atom::Int);
    assert_eq!(ctx.high(either), ctx.top());
    assert_eq!(ctx.lazy(either), string_or_bool);
    assert_eq!(ctx.low(either), ctx.bottom());
}

#[test]
fn union_of_atoms_is_the_worked_example() {
    // The unequal-root rule yields (Int, Top, Str, Bottom).
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    let string = ctx.atom(Atom::Str);
    let union = ctx.union(int, string);
    assert_eq!(
        union,
        ctx.mk_node(Atom::Int, ctx.top(), string, ctx.bottom())
    );
    assert_eq!(ctx.nodes.len(), 3);
}

#[test]
fn idempotence() {
    let mut ctx = BddContext::new();
    let (int, string, _) = three_atoms(&mut ctx);
    let either = ctx.union(int, string);
    assert_eq!(ctx.union(int, int), int);
    assert_eq!(ctx.intersect(int, int), int);
    // This simple union retains its lazy shape under self-intersection.
    let union = ctx.union(either, either);
    let intersect = ctx.intersect(either, either);
    assert_structurally_equal(&mut ctx, union, either);
    assert_structurally_equal(&mut ctx, intersect, either);
}

#[test]
fn commutativity() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let both = ctx.intersect(int, string);
    assert_eq!(ctx.union(int, string), ctx.union(string, int));
    assert_eq!(ctx.intersect(int, string), ctx.intersect(string, int));
    assert_eq!(ctx.union(both, boolean), ctx.union(boolean, both));
}

#[test]
fn associativity() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let int_or_string = ctx.union(int, string);
    let string_or_boolean = ctx.union(string, boolean);
    assert_eq!(
        ctx.union(int_or_string, boolean),
        ctx.union(int, string_or_boolean),
    );
    let int_and_string = ctx.intersect(int, string);
    let string_and_boolean = ctx.intersect(string, boolean);
    assert_eq!(
        ctx.intersect(int_and_string, boolean),
        ctx.intersect(int, string_and_boolean),
    );
}

#[test]
fn absorption_laws() {
    let mut ctx = BddContext::new();
    let (int, string, _) = three_atoms(&mut ctx);
    let both = ctx.intersect(int, string);
    let either = ctx.union(int, string);
    assert_eq!(ctx.union(int, both), int);
    assert_eq!(ctx.intersect(int, either), int);
}

#[test]
fn distributivity() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let string_or_boolean = ctx.union(string, boolean);
    let int_and_string = ctx.intersect(int, string);
    let int_and_boolean = ctx.intersect(int, boolean);
    assert_eq!(
        ctx.intersect(int, string_or_boolean),
        ctx.union(int_and_string, int_and_boolean),
    );
}

#[test]
fn shortcuts_decide_without_allocating() {
    let mut ctx = BddContext::new();
    let (int, _, _) = three_atoms(&mut ctx);
    let nodes_before = ctx.nodes.len();
    assert_eq!(ctx.union(int, ctx.top()), ctx.top());
    assert_eq!(ctx.union(ctx.bottom(), int), int);
    assert_eq!(ctx.intersect(int, ctx.bottom()), ctx.bottom());
    assert_eq!(ctx.intersect(ctx.top(), int), int);
    assert_eq!(ctx.diff(int, ctx.top()), ctx.bottom());
    assert_eq!(ctx.diff(int, ctx.bottom()), int);
    assert_eq!(ctx.nodes.len(), nodes_before);
}

#[test]
fn distinct_constructions_of_the_same_type_agree() {
    let mut ctx = BddContext::new();
    let (int, string, _) = three_atoms(&mut ctx);
    let union = ctx.union(int, string);
    assert_eq!(ctx.intersect(union, int), int);
}

#[test]
fn atoms_stay_independent_variables() {
    // This layer treats Int and Str as independent propositions.
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    let string = ctx.atom(Atom::Str);
    let both = ctx.intersect(int, string);
    assert_ne!(both, ctx.bottom());
    assert_ne!(both, int);
    assert_ne!(both, string);
    assert_ne!(both, ctx.top());
    assert_eq!(ctx.node_atom(both), &Atom::Int);
    assert_eq!(ctx.high(both), string);
    assert_eq!(ctx.lazy(both), ctx.bottom());
    assert_eq!(ctx.low(both), ctx.bottom());
}

#[test]
fn intersection_preserves_shared_pending_parts_on_equal_heads() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let either = ctx.union(int, string);
    let int_or_bool = ctx.union(int, boolean);
    let both = ctx.intersect(either, int_or_bool);
    assert_eq!(ctx.lazy(both), ctx.intersect(string, boolean));
    // (Int ∪ Str) ∩ (Int ∪ Bool) = Int ∪ (Str ∩ Bool).
    assert_eq!(show(&ctx, both), "Int | Str & Bool");
}

#[test]
fn intersection_keeps_pending_parts_when_heads_differ() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let either = ctx.union(int, string);
    let both = ctx.intersect(either, boolean);
    assert_eq!(ctx.lazy(both), ctx.intersect(string, boolean));
}

#[test]
fn difference_preserves_lazy_unions_when_the_left_head_comes_first() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let either = ctx.union(int, string);
    let without = ctx.diff(either, boolean);
    assert_eq!(ctx.lazy(without), ctx.diff(string, boolean));
    let not_boolean = ctx.not(boolean);
    let intersect = ctx.intersect(either, not_boolean);
    assert_structurally_equal(&mut ctx, without, intersect);
}

fn evaluate(ctx: &BddContext<u8>, root: Bdd, assignment: u8) -> bool {
    if root.is_terminal() {
        return root == ctx.top();
    }
    let node = ctx.nodes[index(root)];
    let positive = assignment & (1 << ctx.atoms[node.atom.0 as usize]) != 0;
    evaluate(ctx, if positive { node.high } else { node.low }, assignment)
        || evaluate(ctx, node.lazy, assignment)
}

#[test]
fn rebuilding_nodes_preserves_lazy_sharing_and_restores_changed_atom_order() {
    let mut ctx = BddContext::new();
    let a = ctx.atom(0u8);
    let b = ctx.atom(1);
    let c = ctx.atom(2);
    let pending = ctx.union(b, c);
    let original = ctx.mk_node(0, b, pending, c);
    let before = ctx.node_count();
    assert_eq!(ctx.rebuild_node(a, b, pending, c), original);
    assert_eq!(ctx.node_count(), before);
    let compound = ctx.union(a, c);
    let choices = [ctx.bottom(), ctx.top(), a, b, c, pending, compound];
    for condition in choices {
        for high in choices {
            for lazy in [ctx.bottom(), pending] {
                for low in choices {
                    let result = ctx.rebuild_node(condition, high, lazy, low);
                    for assignment in 0..8 {
                        let test = evaluate(&ctx, condition, assignment);
                        let expected = (test && evaluate(&ctx, high, assignment))
                            || evaluate(&ctx, lazy, assignment)
                            || (!test && evaluate(&ctx, low, assignment));
                        assert_eq!(evaluate(&ctx, result, assignment), expected);
                    }
                }
            }
        }
    }
}

#[test]
fn equal_root_intersection_preserves_lazy_and_cross_terms_and_memoizes_them() {
    let mut ctx = BddContext::new();
    let atoms: Vec<_> = (0u8..7).map(|atom| ctx.atom(atom)).collect();
    let left = ctx.mk_node(0, atoms[1], atoms[2], atoms[3]);
    let right = ctx.mk_node(0, atoms[4], atoms[5], atoms[6]);
    let result = ctx.intersect(left, right);
    assert_eq!(ctx.node_atom(result), &0);
    assert_eq!(ctx.lazy(result), ctx.intersect(atoms[2], atoms[5]));
    assert_ne!(ctx.high(result), ctx.bottom());
    assert_ne!(ctx.low(result), ctx.bottom());
    for assignment in 0..128 {
        assert_eq!(
            evaluate(&ctx, result, assignment),
            evaluate(&ctx, left, assignment) && evaluate(&ctx, right, assignment)
        );
    }
    let before = ctx.node_count();
    assert_eq!(ctx.intersect(left, right), result);
    assert_eq!(ctx.node_count(), before);
}

#[test]
fn intersection_truth_tables_cover_both_lazy_operands_root_orders_and_terminals() {
    let mut ctx = BddContext::new();
    let a = ctx.atom(0u8);
    let b = ctx.atom(1u8);
    let c = ctx.atom(2u8);
    let not_b = ctx.not(b);
    let either = ctx.union(b, c);
    let both = ctx.intersect(b, c);
    let children = [ctx.bottom(), ctx.top(), b, c, not_b, either, both];
    let mut operands = vec![ctx.bottom(), ctx.top(), a, b, c, not_b, either];
    for high in children {
        for lazy in children {
            for low in children {
                operands.push(ctx.mk_node(0, high, lazy, low));
            }
        }
    }
    for &left in &operands {
        for &right in &operands {
            let result = ctx.intersect(left, right);
            for assignment in 0..8 {
                assert_eq!(
                    evaluate(&ctx, result, assignment),
                    evaluate(&ctx, left, assignment) && evaluate(&ctx, right, assignment)
                );
            }
        }
    }
}

#[test]
fn adversarial_intersection_preserves_large_shared_lazy_unions() {
    // Distinct operands exercise common lazy alternatives without relying
    // on an identical-handle shortcut. Fail at a small size under the old
    // materializing rule before attempting the larger cases.
    for size in [8, 32, 128, 512] {
        let mut ctx = BddContext::new();
        let atoms: Vec<_> = (0..size + 2).map(|atom| ctx.atom(atom)).collect();
        let shared = atoms[..size]
            .iter()
            .rev()
            .fold(ctx.bottom(), |ty, atom| ctx.union(*atom, ty));
        let left = ctx.union(shared, atoms[size]);
        let right = ctx.union(shared, atoms[size + 1]);
        assert_ne!(left, right);
        let before = ctx.node_count();
        let result = ctx.intersect(left, right);
        let tail = ctx.intersect(atoms[size], atoms[size + 1]);
        let expected = ctx.union(shared, tail);
        assert_eq!(result, expected);
        assert!(ctx.node_count() <= before + 4 * size + 4);
        let after = ctx.node_count();
        let mut paths = ctx.paths(result);
        for i in 0..size {
            assert_eq!(
                ctx.next_path(&mut paths),
                Some(BddPath {
                    positive: vec![i],
                    negative: vec![],
                })
            );
        }
        assert_eq!(
            ctx.next_path(&mut paths),
            Some(BddPath {
                positive: vec![size, size + 1],
                negative: vec![],
            })
        );
        assert_eq!(ctx.next_path(&mut paths), None);
        assert_eq!(ctx.intersect(left, right), result);
        assert_eq!(ctx.intersect(left, left), left);
        assert_eq!(ctx.node_count(), after);
    }
}

#[test]
fn adversarial_self_intersection_of_paired_unions_avoids_exponential_expansion() {
    for size in [4, 8, 32, 128] {
        for blocked in [false, true] {
            let (mut ctx, root) = paired_union(size, blocked);
            let before = ctx.node_count();
            let result = ctx.intersect(root, root);
            // Cross terms remain: interleaving keeps the original clauses,
            // while blocked order currently retains quadratic redundant
            // positive clauses. Neither should become disjoint exclusions.
            let node_allowance = if blocked { 2 * size * size } else { 2 * size };
            assert!(ctx.node_count() <= before + node_allowance);
            let after = ctx.node_count();
            let path_allowance = if blocked { size * (size + 1) / 2 } else { size };
            let mut found = vec![false; size];
            let mut paths = ctx.paths(result);
            for _ in 0..path_allowance {
                let Some(path) = ctx.next_path(&mut paths) else {
                    break;
                };
                assert!(path.negative.is_empty());
                // Each emitted clause implies an original pair; every
                // original pair must also survive as its own clause.
                let pair = path
                    .positive
                    .iter()
                    .copied()
                    .find(|i| *i < size && path.positive.contains(&(size + i)))
                    .expect("intersection clause must imply an original pair");
                if path.positive.len() == 2 {
                    found[pair] = true;
                }
            }
            assert_eq!(ctx.next_path(&mut paths), None);
            assert!(found.into_iter().all(|found| found));
            assert_eq!(ctx.intersect(root, root), result);
            assert_eq!(ctx.node_count(), after);
        }
    }
}

#[test]
fn earlier_left_difference_preserves_all_three_branches_and_memoizes_them() {
    let mut ctx = BddContext::new();
    let atoms: Vec<_> = (0u8..5).map(|atom| ctx.atom(atom)).collect();
    let left = ctx.mk_node(0, atoms[1], atoms[2], atoms[3]);
    let right = atoms[4];
    let result = ctx.diff(left, right);
    assert_eq!(ctx.node_atom(result), &0);
    assert_eq!(ctx.high(result), ctx.diff(atoms[1], right));
    assert_eq!(ctx.lazy(result), ctx.diff(atoms[2], right));
    assert_eq!(ctx.low(result), ctx.diff(atoms[3], right));
    for assignment in 0..32 {
        assert_eq!(
            evaluate(&ctx, result, assignment),
            evaluate(&ctx, left, assignment) && !evaluate(&ctx, right, assignment)
        );
    }
    let before = ctx.node_count();
    assert_eq!(ctx.diff(left, right), result);
    assert_eq!(ctx.node_count(), before);
}

#[test]
fn difference_truth_tables_cover_lazy_branches_root_orders_and_terminals() {
    let mut ctx = BddContext::new();
    let a = ctx.atom(0u8);
    let b = ctx.atom(1u8);
    let c = ctx.atom(2u8);
    let not_b = ctx.not(b);
    let either = ctx.union(b, c);
    let both = ctx.intersect(b, c);
    let children = [ctx.bottom(), ctx.top(), b, c, not_b, either, both];
    let rights = [ctx.bottom(), ctx.top(), a, b, c, either, not_b];
    for high in children {
        for lazy in children {
            for low in children {
                let left = ctx.mk_node(0, high, lazy, low);
                for right in rights {
                    for (left, right) in [(left, right), (right, left)] {
                        let result = ctx.diff(left, right);
                        for assignment in 0..8 {
                            assert_eq!(
                                evaluate(&ctx, result, assignment),
                                evaluate(&ctx, left, assignment)
                                    && !evaluate(&ctx, right, assignment)
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn adversarial_difference_keeps_large_left_unions_compact_and_paths_unpartitioned() {
    // The small first case fails promptly under the old eager rule, before
    // reaching sizes where materializing the blocked order is exponential.
    for size in [8, 32, 128, 512] {
        for blocked in [false, true] {
            let (mut ctx, root) = paired_union(size, blocked);
            let guard = ctx.atom(2 * size);
            let before = ctx.node_count();
            let result = ctx.diff(root, guard);
            assert!(ctx.node_count() <= before + 2 * size + 1);
            let after = ctx.node_count();
            let mut paths = ctx.paths(result);
            for i in 0..size {
                assert_eq!(
                    ctx.next_path(&mut paths),
                    Some(BddPath {
                        positive: vec![i, size + i],
                        negative: vec![2 * size],
                    })
                );
            }
            assert_eq!(ctx.next_path(&mut paths), None);
            assert_eq!(ctx.node_count(), after);
            assert_eq!(ctx.diff(root, guard), result);
            assert_eq!(ctx.node_count(), after);
        }
    }
}

#[test]
fn complement_of_terminals() {
    let mut ctx: BddContext<Atom> = BddContext::new();
    assert_eq!(ctx.not(ctx.top()), ctx.bottom());
    assert_eq!(ctx.not(ctx.bottom()), ctx.top());
}

#[test]
fn complement_of_an_atom_swaps_its_branches() {
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    let not_int = ctx.not(int);
    assert_eq!(ctx.node_atom(not_int), &Atom::Int);
    assert_eq!(ctx.high(not_int), ctx.bottom());
    assert_eq!(ctx.lazy(not_int), ctx.bottom());
    assert_eq!(ctx.low(not_int), ctx.top());
}

#[test]
fn double_negation_is_identity() {
    let mut ctx = BddContext::new();
    let (int, string, _) = three_atoms(&mut ctx);
    let both = ctx.intersect(int, string);
    let not_int = ctx.not(int);
    let not_both = ctx.not(both);
    assert_eq!(ctx.not(not_int), int);
    assert_eq!(ctx.not(not_both), both);
}

#[test]
fn excluded_middle_and_contradiction() {
    let mut ctx = BddContext::new();
    let (int, string, _) = three_atoms(&mut ctx);
    let both = ctx.intersect(int, string);
    let not_int = ctx.not(int);
    let not_both = ctx.not(both);
    assert_eq!(ctx.union(int, not_int), ctx.top());
    assert_eq!(ctx.intersect(int, not_int), ctx.bottom());
    assert_eq!(ctx.union(both, not_both), ctx.top());
    assert_eq!(ctx.intersect(both, not_both), ctx.bottom());
}

#[test]
fn de_morgan() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let either = ctx.union(int, string);
    let both = ctx.intersect(int, string);
    let not_int = ctx.not(int);
    let not_string = ctx.not(string);
    let not_either = ctx.not(either);
    let not_both = ctx.not(both);
    let intersection_of_negations = ctx.intersect(not_int, not_string);
    let union_of_negations = ctx.union(not_int, not_string);
    assert_eq!(not_either, intersection_of_negations);
    // Complement and union can produce different structures for the same
    // Boolean function.
    assert_structurally_equal(&mut ctx, not_both, union_of_negations);
    let all_three = ctx.intersect(both, boolean);
    let not_all = ctx.not(all_three);
    let not_boolean = ctx.not(boolean);
    let union_of_three_negations = ctx.union(union_of_negations, not_boolean);
    assert_structurally_equal(&mut ctx, not_all, union_of_three_negations);
}

#[test]
fn difference_laws() {
    let mut ctx = BddContext::new();
    let (int, _, boolean) = three_atoms(&mut ctx);
    assert_eq!(ctx.diff(int, int), ctx.bottom());
    assert_eq!(ctx.diff(int, ctx.bottom()), int);
    assert_eq!(ctx.diff(int, ctx.top()), ctx.bottom());
    let not_boolean = ctx.not(boolean);
    assert_eq!(ctx.diff(ctx.top(), boolean), not_boolean);
}

#[test]
fn difference_of_a_union_needs_disjointness_knowledge() {
    // Treating atoms as independent gives
    // (Int ∪ Str) \ Str = Int ∩ ¬Str, not Int.
    let mut ctx = BddContext::new();
    let (int, string, _) = three_atoms(&mut ctx);
    let either = ctx.union(int, string);
    let not_string = ctx.not(string);
    let actual = ctx.diff(either, string);
    let expected = ctx.intersect(int, not_string);
    assert_eq!(actual, expected);
    assert_ne!(actual, int);
}

#[test]
fn complement_of_the_worked_example() {
    // Complement materializes Str on both branches, giving
    // (Int, Bottom, Bottom, ¬Str).
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    let string = ctx.atom(Atom::Str);
    let either = ctx.union(int, string);
    let neither = ctx.not(either);
    let not_string = ctx.not(string);
    let expected = ctx.mk_node(Atom::Int, ctx.bottom(), ctx.bottom(), not_string);
    assert_eq!(neither, expected);
}

#[test]
fn normalize_fully_distributes_pending_parts() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let int_or_string = ctx.union(int, string);
    let left = ctx.union(int_or_string, boolean);
    let string_or_boolean = ctx.union(string, boolean);
    let right = ctx.union(int, string_or_boolean);
    let normalized = ctx.normalize(left);
    assert_eq!(normalized, ctx.normalize(right));
    let mut stack = vec![normalized];
    while let Some(u) = stack.pop() {
        if u.is_terminal() {
            continue;
        }
        assert_eq!(ctx.lazy(u), ctx.bottom());
        stack.push(ctx.high(u));
        stack.push(ctx.low(u));
    }
    assert_eq!(ctx.normalize(normalized), normalized);
}

#[test]
fn normalize_recovers_skeleton_equality() {
    // Complement materializes the lazy branch, so double complement can
    // produce a different handle for the same Boolean function.
    let mut ctx = BddContext::new();
    let (int, string, _) = three_atoms(&mut ctx);
    let either = ctx.union(int, string);
    let neither = ctx.not(either);
    let both_ways = ctx.not(neither);
    assert_ne!(both_ways, either);
    assert_structurally_equal(&mut ctx, both_ways, either);
}

fn show(ctx: &BddContext<Atom>, bdd: Bdd) -> String {
    ctx.display(bdd).to_string()
}

fn show_tree(ctx: &BddContext<Atom>, bdd: Bdd) -> String {
    ctx.tree(bdd).to_string()
}

#[test]
fn tree_of_terminals() {
    let ctx: BddContext<Atom> = BddContext::new();
    assert_eq!(show_tree(&ctx, ctx.top()), "⊤");
    assert_eq!(show_tree(&ctx, ctx.bottom()), "⊥");
}

#[test]
fn tree_of_an_atom_marks_only_its_top_branch() {
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    assert_eq!(show_tree(&ctx, int), "Int\n  1 ⊤");
}

#[test]
fn tree_marks_the_low_branch_of_a_complement() {
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    let not_int = ctx.not(int);
    assert_eq!(show_tree(&ctx, not_int), "Int\n  0 ⊤");
}

#[test]
fn tree_marks_the_lazy_branch() {
    let mut ctx = BddContext::new();
    let int = ctx.atom(Atom::Int);
    let string = ctx.atom(Atom::Str);
    let either = ctx.union(int, string);
    assert_eq!(show_tree(&ctx, either), "Int\n  1 ⊤\n  ? Str\n    1 ⊤");
}

#[test]
fn tree_visits_high_lazy_then_low() {
    let mut ctx = BddContext::new();
    let (_, string, boolean) = three_atoms(&mut ctx);
    let root = ctx.mk_node(Atom::Int, string, boolean, ctx.top());
    assert_eq!(
        show_tree(&ctx, root),
        "Int\n  1 Str\n    1 ⊤\n  ? Bool\n    1 ⊤\n  0 ⊤"
    );
}

#[test]
fn tree_expands_shared_subdiagrams_at_each_occurrence() {
    let mut ctx = BddContext::new();
    let _ = ctx.atom(Atom::Int);
    let string = ctx.atom(Atom::Str);
    let root = ctx.mk_node(Atom::Int, string, string, ctx.bottom());
    assert_eq!(
        show_tree(&ctx, root),
        "Int\n  1 Str\n    1 ⊤\n  ? Str\n    1 ⊤"
    );
}

#[test]
fn display_terminals_and_atoms() {
    let mut ctx = BddContext::new();
    assert_eq!(show(&ctx, ctx.top()), "⊤");
    assert_eq!(show(&ctx, ctx.bottom()), "⊥");
    let int = ctx.atom(Atom::Int);
    assert_eq!(show(&ctx, int), "Int");
}

#[test]
fn display_unions_and_intersections() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let either = ctx.union(int, string);
    assert_eq!(show(&ctx, either), "Int | Str");
    let both = ctx.intersect(int, string);
    assert_eq!(show(&ctx, both), "Int & Str");
    let all = ctx.union(either, boolean);
    assert_eq!(show(&ctx, all), "Int | Str | Bool");
}

#[test]
fn display_complements() {
    let mut ctx = BddContext::new();
    let (int, string, _) = three_atoms(&mut ctx);
    let not_int = ctx.not(int);
    assert_eq!(show(&ctx, not_int), "~Int");
    let either = ctx.union(int, string);
    let neither = ctx.not(either);
    assert_eq!(show(&ctx, neither), "~Int & ~Str");
    let without = ctx.diff(either, string);
    assert_eq!(show(&ctx, without), "Int & ~Str");
}

#[test]
fn display_mixed_precedence() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let either = ctx.union(int, string);
    let both = ctx.intersect(either, boolean);
    // Str remains in the lazy branch and therefore has no ~Int prefix.
    assert_eq!(show(&ctx, both), "Int & Bool | Str & Bool");
    // Factoring: (Int ∪ Str) ∩ (Int ∪ Bool) = Int ∪ (Str ∩ Bool).
    let int_or_bool = ctx.union(int, boolean);
    let factored = ctx.intersect(either, int_or_bool);
    assert_eq!(show(&ctx, factored), "Int | Str & Bool");
}

#[test]
fn display_parenthesizes_nested_unions() {
    let mut ctx = BddContext::new();
    let (int, string, boolean) = three_atoms(&mut ctx);
    let not_int = ctx.not(int);
    let string_or_bool = ctx.union(string, boolean);
    let both = ctx.intersect(not_int, string_or_bool);
    assert_eq!(show(&ctx, both), "~Int & (Str | Bool)");
}

#[test]
fn display_spells_out_the_general_case() {
    let mut ctx = BddContext::new();
    let (_, string, boolean) = three_atoms(&mut ctx);
    let general = ctx.mk_node(Atom::Int, string, ctx.bottom(), boolean);
    assert_eq!(show(&ctx, general), "Int & Str | ~Int & Bool");
}

#[derive(Clone, Debug)]
enum Expr {
    Top,
    Bottom,
    Atom(u8),
    Union(Box<Expr>, Box<Expr>),
    Intersect(Box<Expr>, Box<Expr>),
    Not(Box<Expr>),
}

impl Expr {
    fn eval(&self, ctx: &mut BddContext<u8>) -> Bdd {
        match self {
            Expr::Top => ctx.top(),
            Expr::Bottom => ctx.bottom(),
            Expr::Atom(a) => ctx.atom(*a),
            Expr::Union(a, b) => {
                let x = a.eval(ctx);
                let y = b.eval(ctx);
                ctx.union(x, y)
            }
            Expr::Intersect(a, b) => {
                let x = a.eval(ctx);
                let y = b.eval(ctx);
                ctx.intersect(x, y)
            }
            Expr::Not(a) => {
                let x = a.eval(ctx);
                ctx.not(x)
            }
        }
    }
}

fn arb_expr(depth: u8) -> BoxedStrategy<Expr> {
    if depth == 0 {
        prop_oneof![
            1 => Just(Expr::Top),
            1 => Just(Expr::Bottom),
            3 => (0u8..4).prop_map(Expr::Atom),
        ]
        .boxed()
    } else {
        prop_oneof![
            1 => Just(Expr::Top),
            1 => Just(Expr::Bottom),
            3 => (0u8..4).prop_map(Expr::Atom),
            3 => (arb_expr(depth - 1), arb_expr(depth - 1))
                .prop_map(|(a, b)| Expr::Union(Box::new(a), Box::new(b))),
            3 => (arb_expr(depth - 1), arb_expr(depth - 1))
                .prop_map(|(a, b)| Expr::Intersect(Box::new(a), Box::new(b))),
            2 => arb_expr(depth - 1).prop_map(|a| Expr::Not(Box::new(a))),
        ]
        .boxed()
    }
}

fn rebuild_paths(ctx: &mut BddContext<u8>, root: Bdd) -> Bdd {
    let paths = all_paths(ctx, root);
    let mut result = ctx.bottom();
    for path in paths {
        let mut conjunction = ctx.top();
        for atom in path.positive {
            let atom = ctx.atom(atom);
            conjunction = ctx.intersect(conjunction, atom);
        }
        for atom in path.negative {
            let atom = ctx.atom(atom);
            let not_atom = ctx.not(atom);
            conjunction = ctx.intersect(conjunction, not_atom);
        }
        result = ctx.union(result, conjunction);
    }
    result
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    #[test]
    fn prop_unary_laws(e in arb_expr(3)) {
        let mut ctx = BddContext::new();
        let x = e.eval(&mut ctx);
        let not_x = ctx.not(x);
        let nx = ctx.normalize(x);
        let double = ctx.not(not_x);
        let x_or_x = ctx.union(x, x);
        let x_and_x = ctx.intersect(x, x);
        let x_or_bottom = ctx.union(x, ctx.bottom());
        let x_and_top = ctx.intersect(x, ctx.top());
        let x_or_not_x = ctx.union(x, not_x);
        let x_and_not_x = ctx.intersect(x, not_x);
        let x_minus_x = ctx.diff(x, x);
        let x_minus_bottom = ctx.diff(x, ctx.bottom());
        prop_assert_eq!(ctx.union(x, ctx.top()), ctx.top());
        prop_assert_eq!(ctx.intersect(x, ctx.bottom()), ctx.bottom());
        prop_assert_eq!(ctx.diff(x, ctx.top()), ctx.bottom());
        prop_assert_eq!(ctx.normalize(double), nx);
        prop_assert_eq!(ctx.normalize(x_or_x), nx);
        prop_assert_eq!(ctx.normalize(x_and_x), nx);
        prop_assert_eq!(ctx.normalize(x_or_bottom), nx);
        prop_assert_eq!(ctx.normalize(x_and_top), nx);
        prop_assert_eq!(ctx.normalize(x_or_not_x), ctx.top());
        prop_assert_eq!(ctx.normalize(x_and_not_x), ctx.bottom());
        prop_assert_eq!(ctx.normalize(x_minus_x), ctx.bottom());
        prop_assert_eq!(ctx.normalize(x_minus_bottom), nx);
        prop_assert_eq!(ctx.normalize(nx), nx);
    }

    #[test]
    fn prop_binary_laws(e1 in arb_expr(3), e2 in arb_expr(3)) {
        let mut ctx = BddContext::new();
        let x = e1.eval(&mut ctx);
        let y = e2.eval(&mut ctx);
        let not_x = ctx.not(x);
        let not_y = ctx.not(y);
        let x_or_y = ctx.union(x, y);
        let y_or_x = ctx.union(y, x);
        let x_and_y = ctx.intersect(x, y);
        let y_and_x = ctx.intersect(y, x);
        let not_x_or_y = ctx.not(x_or_y);
        let negations_and = ctx.intersect(not_x, not_y);
        let not_x_and_y = ctx.not(x_and_y);
        let negations_or = ctx.union(not_x, not_y);
        let x_or_both = ctx.union(x, x_and_y);
        let x_and_either = ctx.intersect(x, x_or_y);
        let x_minus_y = ctx.diff(x, y);
        let x_and_not_y = ctx.intersect(x, not_y);
        let nx = ctx.normalize(x);
        prop_assert_eq!(ctx.normalize(x_or_y), ctx.normalize(y_or_x));
        prop_assert_eq!(ctx.normalize(x_and_y), ctx.normalize(y_and_x));
        prop_assert_eq!(ctx.normalize(not_x_or_y), ctx.normalize(negations_and));
        prop_assert_eq!(ctx.normalize(not_x_and_y), ctx.normalize(negations_or));
        prop_assert_eq!(ctx.normalize(x_or_both), nx);
        prop_assert_eq!(ctx.normalize(x_and_either), nx);
        prop_assert_eq!(ctx.normalize(x_minus_y), ctx.normalize(x_and_not_y));
    }

    #[test]
    fn prop_ternary_laws(
        e1 in arb_expr(3),
        e2 in arb_expr(3),
        e3 in arb_expr(3),
    ) {
        let mut ctx = BddContext::new();
        let x = e1.eval(&mut ctx);
        let y = e2.eval(&mut ctx);
        let z = e3.eval(&mut ctx);
        let x_or_y = ctx.union(x, y);
        let y_or_z = ctx.union(y, z);
        let left = ctx.union(x_or_y, z);
        let right = ctx.union(x, y_or_z);
        let x_and_y = ctx.intersect(x, y);
        let y_and_z = ctx.intersect(y, z);
        let left_and = ctx.intersect(x_and_y, z);
        let right_and = ctx.intersect(x, y_and_z);
        let x_and_z = ctx.intersect(x, z);
        let x_or_z = ctx.union(x, z);
        let distributed = ctx.union(x_and_y, x_and_z);
        let factored = ctx.intersect(x, y_or_z);
        let co_distributed = ctx.intersect(x_or_y, x_or_z);
        let co_factored = ctx.union(x, y_and_z);
        prop_assert_eq!(ctx.normalize(left), ctx.normalize(right));
        prop_assert_eq!(ctx.normalize(left_and), ctx.normalize(right_and));
        prop_assert_eq!(ctx.normalize(factored), ctx.normalize(distributed));
        prop_assert_eq!(ctx.normalize(co_factored), ctx.normalize(co_distributed));
    }

    #[test]
    fn prop_repeated_evaluation_is_stable(e in arb_expr(4)) {
        let mut ctx = BddContext::new();
        let first = e.eval(&mut ctx);
        let second = e.eval(&mut ctx);
        prop_assert_eq!(first, second);
    }

    #[test]
    fn prop_paths_preserve_boolean_semantics(e in arb_expr(3)) {
        let mut ctx = BddContext::new();
        let root = e.eval(&mut ctx);
        let rebuilt = rebuild_paths(&mut ctx, root);
        prop_assert_eq!(ctx.normalize(rebuilt), ctx.normalize(root));
    }

    #[test]
    fn prop_fresh_contexts_agree_on_rendering(e in arb_expr(4)) {
        let mut ctx1 = BddContext::new();
        let mut ctx2 = BddContext::new();
        let t1 = e.eval(&mut ctx1);
        let t2 = e.eval(&mut ctx2);
        prop_assert_eq!(
            ctx1.display(t1).to_string(),
            ctx2.display(t2).to_string()
        );
    }
}
