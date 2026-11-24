import type { InspectorAction, InspectorView, SyntaxEntry, SyntaxTree } from "../syntax-tree-protocol";

interface Preferences {
    query: string;
    showTrivia: boolean;
}

declare function acquireVsCodeApi(): {
    postMessage(message: InspectorAction): void;
    getState(): Preferences | undefined;
    setState(state: Preferences): void;
};

const vscode = acquireVsCodeApi();
const path = document.querySelector<HTMLSpanElement>("#path")!;
const status = document.querySelector<HTMLParagraphElement>("#status")!;
const pin = document.querySelector<HTMLButtonElement>("#pin")!;
const reveal = document.querySelector<HTMLButtonElement>("#reveal")!;
const refresh = document.querySelector<HTMLButtonElement>("#refresh")!;
const search = document.querySelector<HTMLInputElement>("#search")!;
const trivia = document.querySelector<HTMLInputElement>("#trivia")!;
const container = document.querySelector<HTMLElement>("#tree")!;

const preferences = vscode.getState();
search.value = preferences?.query ?? "";
trivia.checked = preferences?.showTrivia ?? false;

let snapshot: InspectorView["snapshot"];
let expansion = new Map<number, boolean>();

pin.addEventListener("click", () => vscode.postMessage({ type: "togglePin" }));
reveal.addEventListener("click", () => vscode.postMessage({ type: "revealSource" }));
refresh.addEventListener("click", () => vscode.postMessage({ type: "refresh" }));
search.addEventListener("input", updatePreferences);
trivia.addEventListener("change", updatePreferences);

window.addEventListener("message", ({ data }: MessageEvent<InspectorView>) => {
    path.textContent = data.path;
    status.textContent = data.status;
    pin.textContent = data.pinned ? "Pinned" : "Pin";
    pin.setAttribute("aria-pressed", String(data.pinned));
    reveal.disabled = refresh.disabled = !data.sourceOpen;
    if (snapshot?.id !== data.snapshot?.id) {
        snapshot = data.snapshot;
        expansion.clear();
        render();
    }
});

vscode.postMessage({ type: "ready" });

function updatePreferences(): void {
    vscode.setState({ query: search.value, showTrivia: trivia.checked });
    render();
}

function isVisible(entry: SyntaxEntry): boolean {
    return trivia.checked || entry.entryType !== "token" || entry.kind !== "Trivia";
}

/** Keep matches and their ancestors, even in branches the user hasn't expanded. */
function searchPaths(tree: SyntaxTree, query: string): Uint8Array {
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
        if (isVisible(entry) && (entry.kind.toLowerCase().includes(query)
            || (entry.entryType === "token" && entry.text.toLowerCase().includes(query))
            || (entry.entryType === "node" && entry.children.some((child) => visible[child])))) {
            visible[id] = 1;
        }
    }
    return visible;
}

function render(focusId?: number): void {
    const current = snapshot;
    if (!current) {
        container.replaceChildren();
        return;
    }
    const { tree } = current;
    const query = search.value.trim().toLowerCase();
    const matches = query ? searchPaths(tree, query) : undefined;
    const fragment = document.createDocumentFragment();
    const pending = [{ id: tree.root, depth: 0 }];
    let focus: HTMLButtonElement | undefined;
    while (pending.length > 0) {
        const { id, depth } = pending.pop()!;
        const entry = tree.entries[id];
        if (!isVisible(entry) || (matches && !matches[id])) {
            continue;
        }
        const children = entry.entryType === "node" ? entry.children : [];
        const hasChildren = children.some((child) => isVisible(tree.entries[child])
            && (!matches || matches[child]));
        const expanded = hasChildren && (query !== "" || (expansion.get(id) ?? depth < 2));
        const row = document.createElement("div");
        row.className = "entry";
        row.style.setProperty("--depth", String(depth));

        if (hasChildren && !query) {
            const toggle = document.createElement("button");
            toggle.className = "disclosure";
            toggle.type = "button";
            toggle.textContent = expanded ? "▾" : "▸";
            toggle.setAttribute("aria-label", `${expanded ? "Collapse" : "Expand"} ${entry.kind}`);
            toggle.setAttribute("aria-expanded", String(expanded));
            toggle.addEventListener("click", () => {
                expansion.set(id, !expanded);
                render(id);
            });
            row.append(toggle);
            if (id === focusId) {
                focus = toggle;
            }
        } else {
            const spacer = document.createElement("span");
            spacer.className = "disclosure";
            row.append(spacer);
        }

        const label = document.createElement("button");
        label.className = "entry-label";
        label.type = "button";
        label.textContent = entry.kind;
        if (entry.entryType === "token") {
            const text = document.createElement("span");
            text.className = "token";
            text.textContent = JSON.stringify(entry.text);
            label.append(" ", text);
        } else if (entry.delimiters?.closing === null) {
            const recovery = document.createElement("span");
            recovery.className = "recovery";
            recovery.textContent = " (missing closer)";
            label.append(recovery);
        }
        label.addEventListener("click", () => {
            vscode.postMessage({ type: "revealEntry", snapshotId: current.id, entryId: id });
        });
        row.append(label);
        fragment.append(row);

        if (expanded) {
            for (let index = children.length - 1; index >= 0; index--) {
                pending.push({ id: children[index], depth: depth + 1 });
            }
        }
    }
    if (!fragment.firstChild) {
        const empty = document.createElement("p");
        empty.textContent = "No matches.";
        fragment.append(empty);
    }
    container.replaceChildren(fragment);
    focus?.focus({ preventScroll: true });
}
