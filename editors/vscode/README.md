# Phay for VS Code

This desktop extension recognizes `.phay` files and highlights Phay syntax
using the active VS Code color theme. Highlighting does not need the server.
It treats names starting with a capital letter as types and other identifiers
as variables based on spelling alone.

Opening a Phay document starts the configured `phay-lsp` over stdio for live
syntax diagnostics. **Phay: Show Compiler Info** uses the same server to
show the compiler version, even if no Phay document is open.

## Inspect a syntax tree

With a Phay document active, run **Phay: Inspect Syntax Tree** to open a
companion tab beside it. The inspector follows the active Phay editor.
**Pin** keeps it on the current document while you switch editors.

Expand or collapse branches, search by node kind or token text, and use
**Show Trivia** to include whitespace and comments. Select an entry to reveal
its range in the source, or use **Reveal Source** to focus the source editor.

Moving the primary cursor or changing its selection highlights the smallest
tree entry that contains it. The inspector opens only the branches needed to
show that entry. Those branches close when you move away unless you interact
with them or had already opened them. The inspector doesn't take focus or
change your search.

The tree updates after a short typing pause, even for unsaved or malformed
text. Search and trivia settings stay in place, and branches that still match
keep their expansion state. While the tree is updating, you can browse the
previous tree, but its entries cannot jump to source ranges. Use **Refresh**
to request the latest tree immediately.

## Run from source

Install [Just](https://just.systems/), and make sure Cargo, VS Code 1.110 or
later (`code`), and Node.js 22.12+ (22.x) or 24+ with npm are on your `PATH`.
From the repository root:

```sh
just vscode
```

The recipe builds `phay-lsp`, installs the extension's npm dependencies,
builds the extension and its Svelte webview bundle, and opens
[the syntax sampler](../syntax-sampler.phay) in the Extension Development Host
without opening the repository as a workspace.
If a Development Host already has the repository open, close that window
before running the recipe.

In the **Extension Development Host**, set `phay.server.path` in **User
Settings** to the absolute path to `target/debug/phay-lsp` (`phay-lsp.exe` on
Windows). The path must be valid on the machine running the extension. Reload
the window after changing the path. The extension requires a trusted workspace.

Check that the sampler uses **Phay** language mode in the status bar and that
its syntax is highlighted.

In `def scale = 2.5`, replace `2.5` with `@` to see a syntax error, then undo
the edit to clear it without saving. No command is needed. To check the server
version, run **Phay: Show Compiler Info** from the Command Palette. For a
protocol-only check without VS Code, run `cargo test -p phay-lsp`.
