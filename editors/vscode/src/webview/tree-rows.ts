import type { SyntaxEntry, SyntaxTree } from "../syntax-tree-protocol";

export interface TreeRow {
    id: number;
    depth: number;
    entry: SyntaxEntry;
    expanded: boolean;
    canToggle: boolean;
}

/**
 * CST IDs are local to one snapshot. Match node children by kind and order
 * within matched parents, skipping kinds whose sibling counts changed.
 */
export function carryExpansion(
    previous: SyntaxTree,
    next: SyntaxTree,
    expansion: ReadonlyMap<number, boolean>,
): Map<number, boolean> {
    const carried = new Map<number, boolean>();
    if (previous.uri !== next.uri || expansion.size === 0) {
        return carried;
    }
    const pending = [[previous.root, next.root]];
    while (pending.length > 0) {
        const [beforeId, afterId] = pending.pop()!;
        const before = previous.entries[beforeId];
        const after = next.entries[afterId];
        if (before.entryType !== "node" || after.entryType !== "node" || before.kind !== after.kind) {
            continue;
        }
        const expanded = expansion.get(beforeId);
        if (expanded !== undefined) {
            carried.set(afterId, expanded);
            if (carried.size === expansion.size) {
                break;
            }
        }
        const beforeGroups = nodeChildrenByKind(previous, before.children);
        const afterGroups = nodeChildrenByKind(next, after.children);
        for (const [kind, beforeIds] of beforeGroups) {
            const afterIds = afterGroups.get(kind);
            if (afterIds?.length === beforeIds.length) {
                for (let index = 0; index < beforeIds.length; index++) {
                    pending.push([beforeIds[index], afterIds[index]]);
                }
            }
        }
    }
    return carried;
}

function nodeChildrenByKind(tree: SyntaxTree, children: number[]): Map<string, number[]> {
    const groups = new Map<string, number[]>();
    for (const id of children) {
        const entry = tree.entries[id];
        if (entry.entryType === "node") {
            const ids = groups.get(entry.kind);
            if (ids) {
                ids.push(id);
            } else {
                groups.set(entry.kind, [id]);
            }
        }
    }
    return groups;
}

function isVisible(entry: SyntaxEntry, showTrivia: boolean): boolean {
    return showTrivia || entry.entryType !== "token" || entry.kind !== "Trivia";
}

/** Keep matches and their ancestors, even in branches the user hasn't expanded. */
function searchPaths(tree: SyntaxTree, query: string, showTrivia: boolean): Uint8Array {
    const visible = new Uint8Array(tree.entries.length);
    const order = [tree.root];
    for (let index = 0; index < order.length; index++) {
        const entry = tree.entries[order[index]];
        if (entry.entryType === "node") {
            for (const child of entry.children) {
                order.push(child);
            }
        }
    }
    for (let index = order.length - 1; index >= 0; index--) {
        const id = order[index];
        const entry = tree.entries[id];
        if (isVisible(entry, showTrivia) && (entry.kind.toLowerCase().includes(query)
            || (entry.entryType === "token" && entry.text.toLowerCase().includes(query))
            || (entry.entryType === "node" && entry.children.some((child) => visible[child])))) {
            visible[id] = 1;
        }
    }
    return visible;
}

/** Flatten only the displayed branches, in child order and without recursion. */
export function treeRows(
    tree: SyntaxTree,
    search: string,
    showTrivia: boolean,
    expansion: ReadonlyMap<number, boolean>,
    temporarilyExpanded: ReadonlySet<number>,
): TreeRow[] {
    const query = search.trim().toLowerCase();
    const matches = query ? searchPaths(tree, query, showTrivia) : undefined;
    const visible = (id: number) => isVisible(tree.entries[id], showTrivia)
        && (!matches || matches[id] !== 0);
    const rows: TreeRow[] = [];
    const pending = [{ id: tree.root, depth: 0 }];
    while (pending.length > 0) {
        const { id, depth } = pending.pop()!;
        if (!visible(id)) {
            continue;
        }
        const entry = tree.entries[id];
        const children = entry.entryType === "node" ? entry.children : [];
        const hasChildren = children.some(visible);
        const expanded = hasChildren && (matches !== undefined || temporarilyExpanded.has(id)
            || (expansion.get(id) ?? depth < 2));
        rows.push({ id, depth, entry, expanded, canToggle: hasChildren && !matches });
        if (expanded) {
            for (let index = children.length - 1; index >= 0; index--) {
                pending.push({ id: children[index], depth: depth + 1 });
            }
        }
    }
    return rows;
}
