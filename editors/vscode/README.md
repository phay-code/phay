# Phay for VS Code

This desktop extension recognizes `.phay` files and highlights Phay syntax
using the active VS Code color theme. Highlighting does not need the server.
It treats names starting with a capital letter as types and other identifiers
as variables based on spelling alone.

The extension starts a locally built `phay-lsp` over stdio when you run
**Phay: Show Compiler Info**. The command shows the compiler version. Once
the server is running, the extension synchronizes documents in Phay language
mode and displays syntax diagnostics.
Opening a Phay file alone does not start the server.

## Run from source

Install [Just](https://just.systems/), and make sure Cargo, VS Code 1.110 or
later (`code`), and Node.js 22 or later with npm are on your `PATH`. From the
repository root:

```sh
just vscode
```

The recipe builds `phay-lsp`, installs the extension's npm dependencies, builds
the extension, and opens the repository in the Extension Development Host.

In the **Extension Development Host**, set `phay.server.path` in **User
Settings** to the absolute path to `target/debug/phay-lsp` (`phay-lsp.exe` on
Windows). The path must be valid on the machine running the extension. Reload
the window after changing the path. The extension requires a trusted workspace.

Open a `.phay` file and check that the status bar shows **Phay** as its language
mode. Type `let x = 1 // comment` to check highlighting.

Run **Phay: Show Compiler Info** from the Command Palette. The notification
should say `Phay compiler <version>`. Replace `1` with `@` to see a syntax
error, then restore `1` to clear it without saving. For a protocol-only check
without VS Code, run `cargo test -p phay-lsp`.
