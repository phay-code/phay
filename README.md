# <img src="phay-logo-wide.svg" alt="Phay logo" height="50"> 

[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](#license)
[![CI](https://github.com/phay-code/phay/actions/workflows/ci.yml/badge.svg)](https://github.com/phay-code/phay/actions/workflows/ci.yml)
[![codecov](https://codecov.io/gh/phay-code/phay/graph/badge.svg?token=CZOVSVX2SI)](https://codecov.io/gh/phay-code/phay)

Phay is an experimental functional language with a set-theoretic structural
type system.

Geometry and CAD motivate the project, including a long-term goal of a
boundary representation (BREP) kernel, but the language is intended for
general-purpose use.

The workspace contains [phay-typing](crates/phay-typing/README.md), the generic
type-system library, and [phay-syntax](crates/phay-syntax/README.md), the language's
lossless syntax front end with tokenization, delimiter grouping, and parsing
for source files, types, annotations, expressions, and declarations. Source
files, blocks, and in-source modules share statement syntax.
[phay-compiler](crates/phay-compiler/src/lib.rs) is the compiler library
interface. It manages in-memory sources and provides a lossless syntax tree
and diagnostics for each source's current revision.
[phay-lsp](crates/phay-lsp/README.md) synchronizes open documents in memory and
publishes syntax diagnostics over the Language Server Protocol. The
[VS Code extension](editors/vscode/README.md) highlights Phay syntax and uses
the language server for diagnostics and syntax tree inspection. Run
`just vscode` to build it and launch the Extension Development Host. See the
[implementation notes](IMPLEMENTATION.md) for planned work and open investigations.

## License

Licensed under either the [MIT License](LICENSE-MIT) or the
[Apache License, Version 2.0](LICENSE-APACHE), at your option.
