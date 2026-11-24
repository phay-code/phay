import { isAbsolute } from "node:path";
import * as vscode from "vscode";
import {
    LanguageClient,
    RequestType0,
    TransportKind,
} from "vscode-languageclient/node";

import { registerSyntaxTreeInspector } from "./syntax-tree-inspector";

interface CompilerInfo {
    version: string;
}

const compilerInfo = new RequestType0<CompilerInfo, void>("phay/compilerInfo");
let client: LanguageClient | undefined;

export function activate(context: vscode.ExtensionContext): void {
    const clientReady = startClient();
    context.subscriptions.push(
        vscode.commands.registerCommand("phay.showCompilerInfo", () => showCompilerInfo(clientReady)),
        registerSyntaxTreeInspector(context.extensionUri, clientReady),
    );
}

export async function deactivate(): Promise<void> {
    await client?.dispose();
}

async function startClient(): Promise<LanguageClient | undefined> {
    try {
        const server = createClient();
        client = server;
        await server.start();
        return server;
    } catch (error) {
        const message = error instanceof Error ? error.message : String(error);
        void vscode.window.showErrorMessage(`Could not start the Phay language server: ${message}`);
    }
}

async function showCompilerInfo(clientReady: Promise<LanguageClient | undefined>): Promise<string | undefined> {
    const server = await clientReady;
    if (!server) {
        return;
    }
    try {
        const info = await server.sendRequest(compilerInfo);
        void vscode.window.showInformationMessage(`Phay compiler ${info.version}`);
        return info.version;
    } catch (error) {
        const message = error instanceof Error ? error.message : String(error);
        void vscode.window.showErrorMessage(`Could not get Phay compiler info: ${message}`);
    }
}

function createClient(): LanguageClient {
    const command = vscode.workspace.getConfiguration("phay").get<string>("server.path", "");
    if (!isAbsolute(command)) {
        throw new Error("Set phay.server.path to the absolute path to phay-lsp.");
    }
    return new LanguageClient(
        "phay",
        "Phay",
        { command, transport: TransportKind.stdio },
        { documentSelector: [{ language: "phay" }] },
    );
}
