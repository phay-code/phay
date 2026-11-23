# phay-compiler design

Each source stores its current revision and the CST produced from that
revision. The lossless CST owns the source text, so a separate text buffer
cannot drift out of sync with the tree or its diagnostics. A range edit
copies the current text into a temporary buffer only after validation.

Parsing runs synchronously on source creation and after each accepted edit.
The compiler reparses only the affected source in full. Even malformed text
produces a CST, so callers can inspect syntax and diagnostics for the current
revision without scheduling analysis or waiting for a second result.
