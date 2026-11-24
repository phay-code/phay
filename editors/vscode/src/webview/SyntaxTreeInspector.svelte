<script module lang="ts">
    export interface Preferences {
        query: string;
        showTrivia: boolean;
    }
</script>

<script lang="ts">
    import { onMount, untrack } from "svelte";

    import type { InspectorAction, InspectorView } from "../syntax-tree-protocol";
    import SyntaxTreeRow from "./SyntaxTreeRow.svelte";
    import { carryExpansion, treeRows } from "./tree-rows";

    interface Props {
        preferences?: Preferences;
        send: (action: InspectorAction) => void;
        savePreferences: (preferences: Preferences) => void;
    }

    const { preferences, send, savePreferences }: Props = $props();
    const initialPreferences = untrack(() => preferences);
    let view = $state.raw<InspectorView>({
        path: "",
        pinned: false,
        sourceOpen: false,
        status: "Loading syntax tree…",
        refreshing: false,
    });
    let snapshot = $state.raw<InspectorView["snapshot"]>();
    let expansion = $state.raw(new Map<number, boolean>());
    let query = $state(initialPreferences?.query ?? "");
    let showTrivia = $state(initialPreferences?.showTrivia ?? false);
    const rows = $derived(snapshot ? treeRows(snapshot.tree, query, showTrivia, expansion) : []);

    function updateView({ data }: MessageEvent<InspectorView>): void {
        view = data;
        if (snapshot?.id !== data.snapshot?.id) {
            if (data.snapshot) {
                expansion = snapshot
                    ? carryExpansion(snapshot.tree, data.snapshot.tree, expansion)
                    : new Map();
                snapshot = data.snapshot;
            } else if (!data.refreshing) {
                snapshot = undefined;
                expansion = new Map();
            }
        }
    }

    function setExpanded(id: number, expanded: boolean): void {
        expansion = new Map(expansion).set(id, expanded);
    }

    $effect(() => savePreferences({ query, showTrivia }));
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
                    onToggle={() => setExpanded(row.id, !row.expanded)}
                    onReveal={() => send({ type: "revealEntry", snapshotId, entryId: row.id })}
                />
            {:else}
                <p>No matches.</p>
            {/each}
        {/key}
    {/if}
</main>
