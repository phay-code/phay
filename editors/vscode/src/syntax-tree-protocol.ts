// Wire data from phay/syntaxTree and messages between the extension and its webview.

interface Position {
    line: number;
    character: number;
}

export interface TextRange {
    start: Position;
    end: Position;
}

export type SyntaxEntry = { kind: string; range: TextRange } & (
    | {
        entryType: "node";
        children: number[];
        delimiters?: { opening: number; closing: number | null };
    }
    | { entryType: "token"; text: string }
);

export interface SyntaxTree {
    uri: string;
    version: number;
    root: number;
    entries: SyntaxEntry[];
}

export interface InspectorView {
    type: "view";
    path: string;
    pinned: boolean;
    sourceOpen: boolean;
    status: string;
    /** The webview may show its previous tree, but must not reveal its ranges. */
    refreshing: boolean;
    snapshot?: { id: number; tree: SyntaxTree };
    selection?: TextRange;
}

export type InspectorMessage = InspectorView
    | { type: "selection"; snapshotId: number; selection: TextRange };

export type InspectorAction =
    | { type: "ready" | "refresh" | "togglePin" | "revealSource" }
    | { type: "revealEntry"; snapshotId: number; entryId: number };
