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

## Architecture

- **`Server` and `Document`** are the public face. `Internal::Protocol` (JSON-RPC requests and replies) and `Internal::Transport` (Content-Length framing) sit below them and make no compatibility promise.
- **`Batch`** runs `lean --json FILE` once, or `lake env lean --json FILE` in a project, for `RbLean.elaborate`.
- **`Checker`** runs `lake check` and reports its exit code and output only. Lean 4.35 and 4.36 ignore `--json` there. It needs Linux, as `lake check` sandboxes with bwrap.
- `Result`, `Message`, `Goal`, `Position` and `Span` are the same on every path.

## Documents

- Lean starts a worker per document and reloads its imports on open, so documents stay open and are reused.
- Each call sends the whole text with `didChange`; Lean reuses the unchanged prefix itself.
- `textDocument/waitForDiagnostics` for the sent version marks the end: Lean sends the diagnostics before the reply.
- A document has a lock around send, wait and query, so an answer always belongs to the text passed in. Different documents run in parallel.
- `Server#elaborate` borrows one of `scratch:` unnamed documents, so `scratch:` is how many run at once.
- Lean's 200 ms report delay only avoids editor flicker; RbLean sets it to 0.

## Positions

Lines start at 1 and columns at 0, counted in characters, as Lean prints `line:col` and as Ruby indexes strings. LSP counts columns in UTF-16 units, so `Document` converts at the boundary.

## eval and bind

- Both append `#eval` to the source and read one line of `Lean.toJson`.
- `float.lean` replaces `ToJson Float`, which rounds to 6 digits through `toString`, with an exact decimal. It goes right after the imports so the source's own `deriving ToJson` uses it.
- `bind` reads types with `whnfR`, so an `abbrev` such as `Kind × Nat` is a `Prod`, and passes tuples as flat arrays.
- JSON nests up to 500 levels: deeper values raise `JSON::NestingError` before Ruby's stack overflows.
- An error on the `#eval` line raises `TermError`; an error in the source that keeps the term from running raises `SourceError` at its source position.

## Timeouts and crashes

- A timeout sends `$/cancelRequest` and raises `TimeoutError`. A timed-out scratch document is closed and replaced, which stops its worker.
- When `lean --server` exits, calls in flight raise `ServerCrashed` with the exit status and the tail of stderr. The next call starts a new Lean, and documents reopen on it.

## Lean extensions relied on

| Method | Used by |
| --- | --- |
| `textDocument/waitForDiagnostics` | every check |
| `$/lean/plainGoal` | `Document#goals` |
| `$/lean/plainTermGoal` | `Document#term_goal` |
