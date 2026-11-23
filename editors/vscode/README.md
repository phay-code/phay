# Phay for VS Code

This desktop extension registers `.phay` files as Phay and starts a locally
built `phay-lsp` over stdio.
**Phay: Show Compiler Info** requests the compiler library's version from the
server. The extension does not bundle a server or provide language features
such as diagnostics or hover yet.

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
should say `Phay compiler <version>`. No Phay file needs to be open. To check
language registration, open a `.phay` file and look for **Phay** in the status
bar's language mode. For a protocol-only check without VS Code, run
`cargo test -p phay-lsp`.
