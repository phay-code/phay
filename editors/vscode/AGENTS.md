# Phay for VS Code

`src/extension.ts` is the desktop extension entry point. Keep compiler logic
behind `phay-lsp`. Use `vscode-languageclient` for the stdio session and keep
the executable path in user settings, not repository settings.

Run `npm ci` and `npm run build` in this directory. The README describes the
Extension Development Host smoke test.

The `minimatch` override uses the patched version for GHSA-g3hv-75wg-m249.
Remove it once `vscode-languageclient` depends on a patched release.
