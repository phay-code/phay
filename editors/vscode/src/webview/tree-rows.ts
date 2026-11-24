import type { SyntaxEntry, SyntaxTree } from "../syntax-tree-protocol";

export interface TreeRow {
    id: number;
    depth: number;
    entry: SyntaxEntry;
    expanded: boolean;
    canToggle: boolean;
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
        const expanded = hasChildren && (matches !== undefined || (expansion.get(id) ?? depth < 2));
        rows.push({ id, depth, entry, expanded, canToggle: hasChildren && !matches });
        if (expanded) {
            for (let index = children.length - 1; index >= 0; index--) {
                pending.push({ id: children[index], depth: depth + 1 });
            }
        }
    }
    return rows;
}
