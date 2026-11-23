# Phay for VS Code

This desktop extension registers `.phay` files as Phay and starts a locally
built `phay-lsp` over stdio when you run **Phay: Show Compiler Info**. The
command shows the compiler version. Once the server is running, the extension
synchronizes documents in Phay language mode and displays syntax diagnostics.
Opening a Phay file alone does not start the server.

## Run from source

Use VS Code 1.110 or later and Node.js 22 or later with npm. From the repository
root:

```sh
cargo build -p phay-lsp
npm --prefix editors/vscode ci
npm --prefix editors/vscode run build
code --extensionDevelopmentPath="$PWD/editors/vscode" "$PWD"
```

In the **Extension Development Host**, set `phay.server.path` in **User
Settings** to the absolute path to `target/debug/phay-lsp` (`phay-lsp.exe` on
Windows). The path must be valid on the machine running the extension. Reload
the window after changing the path. The extension requires a trusted workspace.

Run **Phay: Show Compiler Info** from the Command Palette. The notification
should say `Phay compiler <version>`. Open a `.phay` file and check that the
status bar shows **Phay** as its language mode. Type `let x = @` and check
for a syntax error. Replace `@` with `1` to clear it without saving. For a
protocol-only check without VS Code, run `cargo test -p phay-lsp`.
