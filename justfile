# Build the server and extension, then open the VS Code Extension Development Host.
vscode:
    cargo build --locked -p phay-lsp
    npm --prefix editors/vscode ci
    npm --prefix editors/vscode run build
    code --extensionDevelopmentPath="$PWD/editors/vscode"
