import type { SyntaxTree, TextRange } from "../syntax-tree-protocol";

function compare(a: TextRange["start"], b: TextRange["start"]): number {
    return a.line - b.line || a.character - b.character;
}

/** Return the path to the smallest entry containing the entire primary selection. */
export function selectionPath(tree: SyntaxTree, selection: TextRange): number[] {
    const root = tree.entries[tree.root];
    const caret = compare(selection.start, selection.end) === 0;
    const atEof = caret && compare(selection.start, root.range.end) === 0;
    const contains = (range: TextRange) =>
        compare(range.start, selection.start) <= 0
        && (caret && !atEof
            ? compare(selection.start, range.end) < 0
            : compare(selection.end, range.end) <= 0);
    if (!contains(root.range)) {
        return [];
    }

    const path = [tree.root];
    let entry = root;
    while (entry.entryType === "node" && entry.children.length > 0) {
        // Siblings partition the parent's range. At a token boundary, use the
        // child on the right, except at EOF where only the left child exists.
        let low = 0;
        let high = entry.children.length;
        while (low < high) {
            const mid = Math.floor((low + high) / 2);
            if (compare(tree.entries[entry.children[mid]].range.start, selection.start) <= 0) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        if (low === 0) {
            break;
        }
        const id = entry.children[low - 1];
        const child = tree.entries[id];
        if (!contains(child.range)) {
            break;
        }
        path.push(id);
        entry = child;
    }
    return path;
}
