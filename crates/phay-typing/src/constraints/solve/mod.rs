//! Resolve an equation system into a simultaneous substitution, preserving recursion.
//!
//! The dependency graph groups mutually dependent equations and orders groups
//! before their users. Acyclic equations become direct bindings. Cyclic groups
//! become anonymous definitions, one per equation, whose parameters expose every
//! remaining outside variable. Replacing group variables with references closes
//! the bodies without capturing consumer variables or fresh solution parameters.
//!
//! This stage assumes well-ordered equations; it does not check satisfiability,
//! validate contractivity, or explore other constraint alternatives. It creates
//! definition identifiers only for cyclic groups and no new type variables.
//! Existing definitions are neither unfolded nor replaced. Do not introduce
//! calls to semantic subtyping, BDD normalization, or the outer query's memo.
//!
//! This implements the role of Appendix C.1.3's `Unify` in
//! [Polymorphic Functions, Part 2] using named recursive groups rather than
//! nested mu binders. Unfolding a generated group gives the original equations
//! under the final substitution. Well-ordering makes each dependency cycle pass
//! through a constructor (Lemma C.44), so the group has the same meaning as
//! `Unify`'s recursive types; alias chains are allowed but alias-only cycles are not.
//!
//! [Polymorphic Functions, Part 2]: https://www.irif.fr/~gc/papers/polydeuces-part2.pdf

use super::equations::Equation;
use crate::poly::Substitution;
use crate::types::{Dnfs, TypeConfig, TypeContext};

/// Solves one well-ordered conjunction and returns bindings for its exact domain.
///
/// All types must belong to `context`. Left-hand sides must be distinct and
/// equations well-ordered as in Definition C.35: an unguarded right-hand-side
/// equation variable follows the left-hand side. This permits alias chains but
/// rules out alias-only cycles such as `alpha = beta, beta = alpha`. The caller
/// establishes well-ordering; that property is not validated here. Duplicate
/// left-hand sides are rejected explicitly.
/// Existing definitions retain the usual regularity, contractivity, and finite
/// reachable-component requirements when used.
///
/// Solve external dependencies before each group, then eliminate all occurrences
/// of its equation variables using direct bindings or recursive references.
/// Neither returned replacements nor generated bodies may retain unresolved
/// equation-domain variables. Outside variables remain unchanged and become
/// explicit parameters of generated definitions, regardless of `TypeVar::is_free`.
/// Parameter collection uses updated bodies, including imported reference args,
/// not the original syntax or an unrelated solution-metadata list.
///
/// Only recursive groups call `DefSource`. Obtain every identifier in a group
/// before building its bodies so forward and mutual references remain possible.
/// Existing definitions are not replaced, no fresh variables are generated,
/// and no semantic checking or BDD normalization occurs. Consumer variables need
/// only equality and cloning; graph ordering uses integer equation indexes.
///
/// # Panics
///
/// Panics for duplicate left-hand sides or if `DefSource` violates its freshness
/// contract, or if an outside-group equation variable remains after dependency
/// substitution. Malformed systems and context mixing are unsupported.
pub(super) fn solve<T: TypeConfig>(
    context: &mut TypeContext<T>,
    equations: &[Equation<T::Var>],
) -> Substitution<T> {
    let domain: Vec<_> = equations
        .iter()
        .map(|equation| equation.variable.clone())
        .collect();
    for (i, variable) in domain.iter().enumerate() {
        assert!(
            !domain[..i].contains(variable),
            "duplicate equation variable"
        );
    }
    let dependencies: Vec<Vec<usize>> = equations
        .iter()
        .map(|equation| {
            context
                .all_vars(&equation.ty)
                .iter()
                .filter_map(|variable| domain.iter().position(|known| known == variable))
                .collect()
        })
        .collect();
    let mut solution = Substitution::new();
    for group in dependency_groups(&dependencies) {
        // External dependencies are solved already. Rebuild only bodies that
        // mention them; a needless substitution can expand a large lazy diagram
        // even when it has no applicable bindings.
        let bodies: Vec<_> = group
            .iter()
            .map(|&i| {
                if dependencies[i]
                    .iter()
                    .any(|dependency| !group.contains(dependency))
                {
                    context.substitute(&solution, &equations[i].ty)
                } else {
                    equations[i].ty
                }
            })
            .collect();
        if group.len() == 1 && !dependencies[group[0]].contains(&group[0]) {
            solution.bind(domain[group[0]].clone(), bodies[0]);
            continue;
        }

        // Scan updated bodies: solved references can import outside variables
        // through their arguments. Include non-free variables too, and give all
        // members the same parameter list so none captures an undeclared name.
        let mut parameters = Vec::new();
        for body in &bodies {
            for variable in context.all_vars(body) {
                if let Some(i) = domain.iter().position(|known| known == &variable) {
                    assert!(
                        group.contains(&i),
                        "unsolved equation dependency outside recursive group"
                    );
                } else if !parameters.contains(&variable) {
                    parameters.push(variable);
                }
            }
        }
        // Reserve the whole group before constructing any forward references.
        let definitions: Vec<_> = group.iter().map(|_| context.fresh_def_id()).collect();
        let arguments: Vec<_> = parameters
            .iter()
            .map(|variable| context.var(variable.clone()))
            .collect();
        let mut recursive = Substitution::new();
        let references: Vec<_> = group
            .iter()
            .zip(&definitions)
            .map(|(&i, definition)| {
                let reference = context.reference(definition.clone(), arguments.clone());
                recursive.bind(domain[i].clone(), reference);
                reference
            })
            .collect();
        let closed_bodies: Vec<Dnfs> = bodies
            .iter()
            .map(|body| context.substitute(&recursive, body))
            .collect();
        for (definition, body) in definitions.into_iter().zip(closed_bodies) {
            context.define(definition, parameters.clone(), body);
        }
        for (&i, reference) in group.iter().zip(references) {
            solution.bind(domain[i].clone(), reference);
        }
    }
    solution
}

/// Groups mutually dependent equations and returns dependencies before dependents.
///
/// `dependencies[i]` contains valid equation indexes referenced by equation i.
/// Iterative Kosaraju traversal avoids a Rust call-stack frame per graph node.
/// Sort members by input index for deterministic parameter and definition order;
/// consumer variables themselves need no ordering. A singleton still needs a
/// recursive definition if its dependency list contains itself.
fn dependency_groups(dependencies: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut visited = vec![false; dependencies.len()];
    let mut finished = Vec::with_capacity(dependencies.len());
    for root in 0..dependencies.len() {
        if visited[root] {
            continue;
        }
        visited[root] = true;
        // Retain the next edge so completion order matches recursive DFS.
        let mut pending = vec![(root, 0)];
        while let Some((node, next)) = pending.last_mut() {
            if let Some(&child) = dependencies[*node].get(*next) {
                *next += 1;
                if !visited[child] {
                    visited[child] = true;
                    pending.push((child, 0));
                }
            } else {
                finished.push(*node);
                pending.pop();
            }
        }
    }
    let mut reverse = vec![Vec::new(); dependencies.len()];
    for (node, children) in dependencies.iter().enumerate() {
        for &child in children {
            reverse[child].push(node);
        }
    }
    visited.fill(false);
    let mut groups = Vec::new();
    for root in finished.into_iter().rev() {
        if visited[root] {
            continue;
        }
        visited[root] = true;
        let mut group = Vec::new();
        let mut pending = vec![root];
        while let Some(node) = pending.pop() {
            group.push(node);
            for &child in &reverse[node] {
                if !visited[child] {
                    visited[child] = true;
                    pending.push(child);
                }
            }
        }
        group.sort_unstable();
        groups.push(group);
    }
    // Edges point from a user to its dependency; reverse the component order
    // before substitution so every outside dependency is solved first.
    groups.reverse();
    groups
}

#[cfg(test)]
mod tests;
