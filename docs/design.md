# Design

## Principles

- **Lean first, Ruby-friendly.** RbLean reports what Lean reports, in Lean's terms: messages, goals and axioms come from Lean unchanged. Only the interface is Ruby: blocks, keyword arguments, `Data` objects and predicates like `success?`.

- **Talk LSP to Lean's own server.** RbLean runs `lean --server`, or `lake serve` in a Lake project, so it gets Lean's incremental elaboration and needs no Lean-side package.
- **Lean is not bundled.** Users install it with elan, which picks each project's `lean-toolchain`. RbLean finds `lean` on `PATH`, then in elan's `bin`, and takes `lake` from the same directory.

- **Justify Lean behavior from its source.** When RbLean relies on how Lean behaves, the commit links the [lean4](https://github.com/leanprover/lean4) source lines that show it.

## Non-goals

- **Editor features.** No completion, hover or go to definition: RbLean serves programs, not editors.
- **Reimplementing Lean.** Parsing, elaboration and checking stay in Lean; RbLean passes text in and results out.
- **Managing toolchains.** Installing or switching Lean versions is elan's job.
- **Sharing a server across `fork`.** A server belongs to the process that started it.
