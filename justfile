# Build the server and extension, then open the Phay sampler in VS Code.
vscode:
    cargo build --locked -p phay-lsp
    npm --prefix editors/vscode ci
    npm --prefix editors/vscode run build
    code --extensionDevelopmentPath="$PWD/editors/vscode" "$PWD/editors/syntax-sampler.phay"
