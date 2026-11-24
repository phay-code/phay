import assert from "node:assert/strict";
import { test } from "node:test";

import { selectionPath } from "../src/webview/source-selection.ts";
import { treeRows } from "../src/webview/tree-rows.ts";

const point = (line, character) => ({ line, character });
const range = (start, end = start) => ({ start, end });
const token = (kind, text, start, end) => ({ entryType: "token", kind, text, range: range(start, end) });
const node = (kind, start, end, children) => ({ entryType: "node", kind, range: range(start, end), children });

const start = point(0, 0);
const end = point(1, 3);
const tree = {
    root: 5,
    entries: [
        token("StringLiteral", "\"😀\"", start, point(0, 4)),
        token("Trivia", "\r\n", point(0, 4), point(1, 0)),
        token("Identifier", "foo", point(1, 0), end),
        node("Expression", start, point(0, 4), [0]),
        node("Expression", point(1, 0), end, [2]),
        node("Root", start, end, [6]),
        node("StatementList", start, end, [3, 1, 4]),
    ],
};

test("finds the deepest entry at a caret using UTF-16 positions", () => {
    assert.deepEqual(selectionPath(tree, range(point(0, 2))), [5, 6, 3, 0]);
    assert.deepEqual(selectionPath(tree, range(point(0, 4))), [5, 6, 1]);
    assert.deepEqual(selectionPath(tree, range(point(1, 0))), [5, 6, 4, 2]);
    assert.deepEqual(selectionPath(tree, range(end)), [5, 6, 4, 2]);
    assert.deepEqual(selectionPath(tree, range(point(1, 4))), []);
});

test("finds the smallest entry containing the whole selection", () => {
    assert.deepEqual(selectionPath(tree, range(start, point(0, 4))), [5, 6, 3, 0]);
    assert.deepEqual(selectionPath(tree, range(point(0, 2), point(1, 1))), [5, 6]);
    const empty = { root: 0, entries: [node("Root", start, start, [])] };
    assert.deepEqual(selectionPath(empty, range(start)), [0]);
});

test("a temporary path does not change the manual expansion map", () => {
    const manual = new Map([[3, false], [4, true]]);
    const visible = (temporary, search = "") =>
        treeRows(tree, search, false, manual, new Set(temporary)).map((row) => row.id);

    assert.deepEqual(visible([5, 6, 3]), [5, 6, 3, 0, 4, 2]);
    assert.deepEqual(visible([5, 6, 4]), [5, 6, 3, 4, 2]);
    assert.deepEqual(visible([], "StringLiteral"), [5, 6, 3, 0]);
    assert.deepEqual([...manual], [[3, false], [4, true]]);
});
