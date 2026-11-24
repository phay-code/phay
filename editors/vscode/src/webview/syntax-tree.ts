import { mount } from "svelte";

import type { InspectorAction } from "../syntax-tree-protocol";
import SyntaxTreeInspector, { type Preferences } from "./SyntaxTreeInspector.svelte";

declare function acquireVsCodeApi(): {
    postMessage(message: InspectorAction): void;
    getState(): Preferences | undefined;
    setState(state: Preferences): void;
};

const vscode = acquireVsCodeApi();
mount(SyntaxTreeInspector, {
    target: document.getElementById("inspector")!,
    props: {
        preferences: vscode.getState(),
        send: (action) => vscode.postMessage(action),
        savePreferences: (preferences) => vscode.setState(preferences),
    },
});
