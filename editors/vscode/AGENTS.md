# Phay for VS Code

`src/extension.ts` is the desktop extension entry point. Keep compiler logic
behind `phay-lsp`. Use `vscode-languageclient` for the stdio session and keep
the executable path in user settings, not repository settings.

`syntaxes/phay.tmLanguage.json` provides lexical highlighting without the
server. Keep its token spellings and boundaries aligned with `phay-syntax`.

`src/syntax-tree-inspector.ts` manages the CST companion tab and its connection
to the extension's language client. `src/webview/` contains the Svelte
components and plain TypeScript tree traversal. Vite bundles the webview into
`out/webview/`; `media/` contains its styles. Render source text as text and
check the snapshot before revealing a source range. CST entry IDs are local
to a response; match branches across versions rather than reusing their IDs.
Keep cursor-driven expansion separate from manual expansion.

Run `npm ci`, `npm run build`, and `npm test` in this directory. The README
describes the Extension Development Host smoke test.

The `minimatch` override uses the patched version for GHSA-g3hv-75wg-m249.
Remove it once `vscode-languageclient` depends on a patched release.
