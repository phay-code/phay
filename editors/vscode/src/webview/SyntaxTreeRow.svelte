<script lang="ts">
    import type { TreeRow } from "./tree-rows";

    interface Props {
        row: TreeRow;
        canReveal: boolean;
        selected: boolean;
        onToggle: () => void;
        onReveal: () => void;
    }

    const { row, canReveal, selected, onToggle, onReveal }: Props = $props();
    const entry = $derived(row.entry);
</script>

<div class="entry" class:current={selected} id={`cst-entry-${row.id}`} style:--depth={String(row.depth)}>
    {#if row.canToggle}
        <button
            class="disclosure"
            type="button"
            aria-label={`${row.expanded ? "Collapse" : "Expand"} ${entry.kind}`}
            aria-expanded={row.expanded}
            onclick={onToggle}
        >{row.expanded ? "▾" : "▸"}</button>
    {:else}
        <span class="disclosure"></span>
    {/if}
    <button class="entry-label" type="button" aria-current={selected ? "location" : undefined} disabled={!canReveal} onclick={onReveal}>
        {entry.kind}{#if entry.entryType === "token"}{" "}<span class="token">{JSON.stringify(entry.text)}</span>
        {:else if entry.delimiters?.closing === null}<span class="recovery"> (missing closer)</span>
        {/if}
    </button>
</div>
