import { randomBytes } from "node:crypto";
import * as vscode from "vscode";
import { LanguageClient, RequestType } from "vscode-languageclient/node";

import type { InspectorMessage, InspectorView, SyntaxTree, TextRange } from "./syntax-tree-protocol";

type ClientReady = Promise<LanguageClient | undefined>;

const editRefreshDelayMs = 150;
const syntaxTree = new RequestType<{ textDocument: { uri: string } }, SyntaxTree, void>(
    "phay/syntaxTree",
);

export function registerSyntaxTreeInspector(
    extensionUri: vscode.Uri,
    clientReady: ClientReady,
): vscode.Disposable {
    let inspector: SyntaxTreeInspector | undefined;
    const command = vscode.commands.registerCommand("phay.inspectSyntaxTree", () => {
        const editor = phayEditor(vscode.window.activeTextEditor);
        if (inspector) {
            inspector.reveal(editor);
        } else if (editor) {
            inspector = new SyntaxTreeInspector(extensionUri, clientReady, editor, () => {
                inspector = undefined;
            });
        } else {
            void vscode.window.showInformationMessage("Open a Phay document to inspect its syntax tree.");
        }
    });
    return vscode.Disposable.from(command, { dispose: () => inspector?.dispose() });
}

function phayEditor(editor: vscode.TextEditor | undefined): vscode.TextEditor | undefined {
    if (editor?.document.languageId === "phay" && !editor.document.isClosed) {
        return editor;
    }
}

function textRange({ start, end }: vscode.Range): TextRange {
    return {
        start: { line: start.line, character: start.character },
        end: { line: end.line, character: end.character },
    };
}

class SyntaxTreeInspector {
    private readonly panel: vscode.WebviewPanel;
    private readonly subscriptions: vscode.Disposable[];
    private target: vscode.TextEditor;
    private lastPhayEditor: vscode.TextEditor;
    private pinned = false;
    private epoch = 0;
    private disposed = false;
    private status = "";
    private refreshing = false;
    private refreshTimer: ReturnType<typeof setTimeout> | undefined;
    private snapshot: InspectorView["snapshot"];

    constructor(
        extensionUri: vscode.Uri,
        private readonly clientReady: ClientReady,
        editor: vscode.TextEditor,
        onClose: () => void,
    ) {
        this.target = this.lastPhayEditor = editor;
        const scripts = vscode.Uri.joinPath(extensionUri, "out", "webview");
        const media = vscode.Uri.joinPath(extensionUri, "media");
        this.panel = vscode.window.createWebviewPanel(
            "phay.syntaxTree",
            "Phay CST",
            { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true },
            { enableScripts: true, localResourceRoots: [scripts, media] },
        );
        this.subscriptions = [
            this.panel.onDidDispose(() => {
                this.disposed = true;
                this.clearRefreshTimer();
                for (const subscription of this.subscriptions) {
                    subscription.dispose();
                }
                onClose();
            }),
            this.panel.webview.onDidReceiveMessage((message: unknown) => this.handleMessage(message)),
            vscode.window.onDidChangeActiveTextEditor((active) => {
                const next = phayEditor(active);
                if (next) {
                    this.follow(next);
                }
            }),
            vscode.window.onDidChangeTextEditorSelection(({ textEditor, selections }) => {
                if (textEditor === this.target && selections.length > 0) {
                    this.publishSelection(selections[0]);
                }
            }),
            vscode.workspace.onDidChangeTextDocument(({ document, contentChanges }) => {
                if (document === this.target.document && contentChanges.length > 0) {
                    this.scheduleRefresh();
                }
            }),
            vscode.workspace.onDidCloseTextDocument((document) => {
                if (document === this.target.document) {
                    this.clearRefreshTimer();
                    this.invalidate("Source closed.");
                }
            }),
        ];
        this.panel.webview.html = webviewHtml(this.panel.webview, scripts, media);
        void this.refresh(false);
    }

    dispose(): void {
        this.panel.dispose();
    }

    reveal(editor: vscode.TextEditor | undefined): void {
        const previous = this.target.document;
        if (editor) {
            this.follow(editor, false);
        }
        this.panel.reveal(this.panel.viewColumn, true);
        void this.refresh(this.target.document === previous);
    }

    private follow(editor: vscode.TextEditor, refreshOnChange = true): void {
        this.lastPhayEditor = editor;
        const changed = editor.document !== this.target.document;
        if (this.target === editor || (this.pinned && changed)) {
            return;
        }
        this.target = editor;
        if (changed && refreshOnChange) {
            void this.refresh(false);
        } else if (!changed) {
            this.publishSelection(editor.selection);
        }
    }

    private handleMessage(message: unknown): void {
        if (this.disposed || typeof message !== "object" || message === null || !("type" in message)) {
            return;
        }
        switch (message.type) {
            case "ready":
                this.publish();
                break;
            case "refresh":
                void this.refresh();
                break;
            case "togglePin":
                this.pinned = !this.pinned;
                if (!this.pinned && !this.lastPhayEditor.document.isClosed) {
                    this.follow(this.lastPhayEditor);
                }
                this.publish();
                break;
            case "revealSource":
                void this.revealSource();
                break;
            case "revealEntry": {
                const snapshot = this.snapshot;
                if (snapshot && "snapshotId" in message && message.snapshotId === snapshot.id
                    && "entryId" in message && typeof message.entryId === "number"
                    && Number.isInteger(message.entryId) && message.entryId >= 0
                    && message.entryId < snapshot.tree.entries.length) {
                    const entry = snapshot.tree.entries[message.entryId];
                    void this.revealSource({ snapshot, range: entry.range });
                }
                break;
            }
        }
    }

    private clearRefreshTimer(): void {
        clearTimeout(this.refreshTimer);
        this.refreshTimer = undefined;
    }

    private scheduleRefresh(): void {
        this.clearRefreshTimer();
        this.invalidate("Updating syntax tree…", true);
        this.refreshTimer = setTimeout(() => void this.refresh(), editRefreshDelayMs);
    }

    private invalidate(status: string, refreshing = false): void {
        this.epoch++;
        this.snapshot = undefined;
        // Repeated edits invalidate in-flight requests but need not repaint the same status.
        if (refreshing && this.refreshing && status === this.status) {
            return;
        }
        this.status = status;
        this.refreshing = refreshing;
        this.publish();
    }

    private async refresh(keepPreviousTree = true): Promise<void> {
        this.clearRefreshTimer();
        const { document } = this.target;
        if (document.isClosed) {
            this.invalidate("Source closed.");
            return;
        }
        this.invalidate(
            keepPreviousTree ? "Updating syntax tree…" : "Loading syntax tree…",
            keepPreviousTree,
        );
        const epoch = this.epoch;
        const version = document.version;
        const uri = document.uri.toString();
        const isCurrent = () =>
            !this.disposed && this.epoch === epoch && this.target.document === document
            && !document.isClosed && document.version === version;
        try {
            const client = await this.clientReady;
            if (!isCurrent()) {
                return;
            }
            if (!client) {
                this.invalidate("The Phay language server is not running.");
                return;
            }
            const tree = await client.sendRequest(syntaxTree, { textDocument: { uri } });
            if (!isCurrent()) {
                return;
            }
            if (tree.uri !== uri || tree.version !== version) {
                this.invalidate("The server has not synchronized this version. Try refreshing.");
                return;
            }
            this.snapshot = { id: epoch, tree };
            this.status = `Document version ${version}`;
            this.refreshing = false;
            this.publish();
        } catch (error) {
            if (isCurrent()) {
                const message = error instanceof Error ? error.message : String(error);
                this.invalidate(`Could not load the syntax tree: ${message}`);
            }
        }
    }

    private publish(): void {
        if (this.disposed) {
            return;
        }
        const { document } = this.target;
        const path = document.isUntitled
            ? document.fileName
            : vscode.workspace.asRelativePath(document.uri, true);
        this.panel.title = `CST · ${document.fileName.split(/[/\\]/).at(-1)}`;
        const view: InspectorView = {
            type: "view",
            path,
            pinned: this.pinned,
            sourceOpen: !document.isClosed,
            status: this.status,
            refreshing: this.refreshing,
            snapshot: this.snapshot,
            selection: this.currentSnapshot() ? textRange(this.target.selection) : undefined,
        };
        this.post(view);
    }

    private currentSnapshot(): InspectorView["snapshot"] {
        const snapshot = this.snapshot;
        const { document } = this.target;
        if (snapshot && !document.isClosed && snapshot.tree.version === document.version
            && snapshot.tree.uri === document.uri.toString()) {
            return snapshot;
        }
    }

    private publishSelection(selection: vscode.Selection): void {
        const snapshot = this.currentSnapshot();
        if (snapshot) {
            this.post({ type: "selection", snapshotId: snapshot.id, selection: textRange(selection) });
        }
    }

    private post(message: InspectorMessage): void {
        void this.panel.webview.postMessage(message);
    }

    private async revealSource(selection?: {
        snapshot: NonNullable<InspectorView["snapshot"]>;
        range: TextRange;
    }): Promise<void> {
        const { document, viewColumn: column } = this.target;
        const isCurrent = () =>
            !this.disposed && this.target.document === document && !document.isClosed
            && (!selection || (this.snapshot === selection.snapshot
                && document.version === selection.snapshot.tree.version));
        if (!isCurrent()) {
            return;
        }
        const sourceEditor = vscode.window.visibleTextEditors.find((editor) =>
            editor.document === document && editor.viewColumn === column,
        ) ?? vscode.window.visibleTextEditors.find((editor) => editor.document === document);
        const panelColumn = this.panel.viewColumn;
        const fallbackColumn = panelColumn === vscode.ViewColumn.One
            ? vscode.ViewColumn.Beside : vscode.ViewColumn.One;
        try {
            const editor = selection && sourceEditor ? sourceEditor : await vscode.window.showTextDocument(
                document,
                {
                    viewColumn: sourceEditor?.viewColumn ?? (column !== panelColumn ? column : undefined)
                        ?? fallbackColumn,
                    preserveFocus: selection !== undefined,
                },
            );
            if (selection && isCurrent()) {
                const { start, end } = selection.range;
                const range = new vscode.Range(start.line, start.character, end.line, end.character);
                editor.selection = new vscode.Selection(range.start, range.end);
                editor.revealRange(range, vscode.TextEditorRevealType.InCenterIfOutsideViewport);
            }
        } catch (error) {
            if (isCurrent()) {
                const message = error instanceof Error ? error.message : String(error);
                void vscode.window.showErrorMessage(`Could not reveal the Phay source: ${message}`);
            }
        }
    }
}

function webviewHtml(webview: vscode.Webview, scripts: vscode.Uri, media: vscode.Uri): string {
    const script = webview.asWebviewUri(vscode.Uri.joinPath(scripts, "syntax-tree.js"));
    const style = webview.asWebviewUri(vscode.Uri.joinPath(media, "syntax-tree.css"));
    const nonce = randomBytes(16).toString("base64");
    return `<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1">
    <meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src ${webview.cspSource}; script-src 'nonce-${nonce}'">
    <title>Phay Syntax Tree</title>
    <link rel="stylesheet" href="${style}">
</head>
<body>
    <div id="inspector"></div>
    <script type="module" nonce="${nonce}" src="${script}"></script>
</body>
</html>`;
}
