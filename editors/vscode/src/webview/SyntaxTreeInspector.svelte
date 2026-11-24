<script module lang="ts">
    export interface Preferences {
        query: string;
        showTrivia: boolean;
    }
</script>

<script lang="ts">
    import { onMount, untrack } from "svelte";

    import type { InspectorAction, InspectorMessage, InspectorView, TextRange } from "../syntax-tree-protocol";
    import SyntaxTreeRow from "./SyntaxTreeRow.svelte";
    import { selectionPath } from "./source-selection";
    import { carryExpansion, treeRows, type TreeRow } from "./tree-rows";

    interface Props {
        preferences?: Preferences;
        send: (action: InspectorAction) => void;
        savePreferences: (preferences: Preferences) => void;
    }

    const { preferences, send, savePreferences }: Props = $props();
    const initialPreferences = untrack(() => preferences);
    let view = $state.raw<InspectorView>({
        type: "view",
        path: "",
        pinned: false,
        sourceOpen: false,
        status: "Loading syntax tree…",
        refreshing: false,
    });
    let snapshot = $state.raw<InspectorView["snapshot"]>();
    let expansion = $state.raw(new Map<number, boolean>());
    let cursorPath = $state.raw<number[]>([]);
    let collapsedInPath = $state.raw(new Set<number>());
    let query = $state(initialPreferences?.query ?? "");
    let showTrivia = $state(initialPreferences?.showTrivia ?? false);
    const noTemporaryExpansion = new Set<number>();
    const revealPath = $derived.by(() => {
        const collapsed = cursorPath.findIndex((id) => collapsedInPath.has(id));
        const path = collapsed === -1 ? cursorPath : cursorPath.slice(0, collapsed + 1);
        const id = path.at(-1);
        const entry = id === undefined ? undefined : snapshot?.tree.entries[id];
        return !showTrivia && entry?.entryType === "token" && entry.kind === "Trivia"
            ? path.slice(0, -1)
            : path;
    });
    const temporarilyExpanded = $derived(query.trim()
        ? noTemporaryExpansion
        : new Set(revealPath.slice(0, -1)));
    const rows = $derived(snapshot
        ? treeRows(snapshot.tree, query, showTrivia, expansion, temporarilyExpanded)
        : []);
    const cursorEntry = $derived.by(() => {
        const id = view.refreshing ? undefined : revealPath.at(-1);
        return id !== undefined && rows.some((row) => row.id === id) ? id : undefined;
    });

    function updateView({ data }: MessageEvent<InspectorMessage>): void {
        if (data.type === "selection") {
            if (!view.refreshing && snapshot?.id === data.snapshotId) {
                updateSelection(data.selection);
            }
            return;
        }
        view = data;
        if (snapshot?.id !== data.snapshot?.id) {
            if (data.snapshot) {
                expansion = snapshot
                    ? carryExpansion(snapshot.tree, data.snapshot.tree, expansion)
                    : new Map();
                snapshot = data.snapshot;
                collapsedInPath = new Set();
            } else if (!data.refreshing) {
                snapshot = undefined;
                expansion = new Map();
            }
        }
        if (!data.refreshing) {
            updateSelection(data.selection);
        }
    }

    function updateSelection(selection: TextRange | undefined): void {
        const path = snapshot && selection ? selectionPath(snapshot.tree, selection) : [];
        if (path.length === cursorPath.length && path.every((id, index) => id === cursorPath[index])) {
            return;
        }
        cursorPath = path;
        if (collapsedInPath.size > 0) {
            collapsedInPath = new Set(path.filter((id) => collapsedInPath.has(id)));
        }
    }

    // Clicking a row commits the temporary branches needed to keep that row visible.
    function keepOpen(row: TreeRow, next: Map<number, boolean>): void {
        let depth = row.depth;
        for (let i = rows.indexOf(row); i >= 0 && depth >= 0; i--) {
            const ancestor = rows[i];
            if (ancestor.depth === depth) {
                if (temporarilyExpanded.has(ancestor.id)) {
                    next.set(ancestor.id, true);
                }
                depth--;
            }
        }
    }

    function toggle(row: TreeRow): void {
        const next = new Map(expansion);
        keepOpen(row, next);
        const expanded = !row.expanded;
        expansion = next.set(row.id, expanded);
        if (expanded && collapsedInPath.has(row.id)) {
            const collapsed = new Set(collapsedInPath);
            collapsed.delete(row.id);
            collapsedInPath = collapsed;
        } else if (!expanded && cursorPath.includes(row.id)) {
            collapsedInPath = new Set(collapsedInPath).add(row.id);
        }
    }

    function revealEntry(row: TreeRow, snapshotId: number): void {
        if (!view.refreshing && snapshot?.id === snapshotId) {
            if (temporarilyExpanded.size > 0) {
                const next = new Map(expansion);
                keepOpen(row, next);
                expansion = next;
            }
            send({ type: "revealEntry", snapshotId, entryId: row.id });
        }
    }

    $effect(() => savePreferences({ query, showTrivia }));
    $effect(() => {
        // Run after rendering the keyed rows. Scrolling does not focus the webview.
        if (snapshot && cursorEntry !== undefined) {
            document.getElementById(`cst-entry-${cursorEntry}`)
                ?.scrollIntoView({ block: "nearest", inline: "nearest" });
        }
    });
    onMount(() => send({ type: "ready" }));
</script>

<svelte:window onmessage={updateView} />

<header>
    <h1>Syntax Tree <span id="path">{view.path}</span></h1>
    <div class="controls">
        <button id="pin" type="button" aria-pressed={view.pinned} onclick={() => send({ type: "togglePin" })}>
            {view.pinned ? "Pinned" : "Pin"}
        </button>
        <button id="reveal" type="button" disabled={!view.sourceOpen} onclick={() => send({ type: "revealSource" })}>
            Reveal Source
        </button>
        <button id="refresh" type="button" disabled={!view.sourceOpen} onclick={() => send({ type: "refresh" })}>
            Refresh
        </button>
        <label>Search <input id="search" type="search" placeholder="Node kind or token text" bind:value={query}></label>
        <label><input id="trivia" type="checkbox" bind:checked={showTrivia}> Show Trivia</label>
    </div>
    <p id="status" role="status">{view.status}</p>
</header>

<main id="tree" aria-label="Concrete syntax tree">
    {#if snapshot}
        {@const snapshotId = snapshot.id}
        {#key snapshotId}
            {#each rows as row (row.id)}
                <SyntaxTreeRow
                    {row}
                    canReveal={!view.refreshing}
                    selected={cursorEntry === row.id}
                    onToggle={() => toggle(row)}
                    onReveal={() => revealEntry(row, snapshotId)}
                />
            {:else}
                <p>No matches.</p>
            {/each}
        {/key}
    {/if}
</main>
