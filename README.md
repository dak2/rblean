# rblean

Drive Lean from Ruby. rblean talks LSP to the language server that ships with Lean (`lean --server`, or `lake serve` in a Lake project) and returns messages, tactic goals and type information as Ruby objects.

- No extra Lean packages: it uses the server Lean already has, so it follows your project's toolchain.
- Runtime dependencies: the Ruby standard library, plus `logger`, which ships with Ruby but is a bundled gem since Ruby 4.0.
- Ruby 4.0 or later. Only tested on Linux so far; macOS has not been verified. `check` needs Linux, because `lake check` does.

## Installation

```sh
gem install rblean
```

rblean does not bundle Lean. Install it with [elan](https://github.com/leanprover/elan), which also picks the version each project's `lean-toolchain` asks for. rblean looks for `lean` on `PATH`, then in `~/.elan/bin`.

## Usage

```ruby
require "rblean"

# Start a server and elaborate as often as you like. Lean is stopped when the block ends.
RbLean.open do |lean|
  r = lean.elaborate(<<~LEAN)
    theorem t (n : Nat) : n + 0 = n := by
      skip
      simp
  LEAN
  r.success?                    # => true (Lean reported no error)

  # Axioms a theorem depends on (#print axioms)
  lean.axioms("em", "theorem em (p : Prop) : p ∨ ¬p := Classical.em p")
  # => ["propext", "Classical.choice", "Quot.sound"]

  r = lean.elaborate("example : 1 = 2 := by decide")
  e = r.errors.first
  [e.line, e.column]            # => [1, 22]
  e.text                        # => "Tactic `decide` proved that the proposition\n  1 = 2\nis false"

  # Keep elaborating one named document; Lean reuses the unchanged prefix
  source = "theorem g : 2 + 2 = 4 := by\n  sorry\n"
  doc = lean.document("Search.lean")
  doc.goals(source, line: 2, column: 2)  # => [#<data RbLean::Goal text="⊢ 2 + 2 = 4">] (nil outside a tactic)
  found = %w[simp rfl decide].find do |tactic|
    r = doc.elaborate(source.sub("sorry", tactic))
    r.success? && r.warnings.empty?
  end
  found                                  # => "simp"

  # Expected type of the term at a position, e.g. at `rfl`
  lean.document("Term.lean").term_goal("example : 2 + 2 = 4 := rfl", line: 1, column: 23)
  # => #<data RbLean::Goal text="⊢ 2 + 2 = 4">

  # Type and docstring under the cursor, as Markdown
  lean.document("Term.lean").hover("example : 2 + 2 = 4 := rfl", line: 1, column: 23)
  # => "```lean\nrfl.{u} {α : Sort u} {a : α} : a = a\n```\n***\n`rfl : a = a` is the unique constructor ..."

  # Where the name at a position is defined
  lean.document("Term.lean").definition("example : 2 + 2 = 4 := rfl", line: 1, column: 23)
  # => [#<data RbLean::Location uri="file:///.../src/lean/Init/Prelude.lean", span=...>]
end

# Elaborate once, without a server
RbLean.elaborate("#eval 6 * 7").infos.map(&:text)  # => ["42"]

# Verify that the proofs are really correct with lake check (Linux only)
report = RbLean.check(project: "path/to/lake-project")
report.success?                 # => true / false
```

To import the modules of a Lake project, pass `project:` (run `lake build` there first).

```ruby
RbLean.open(project: "path/to/lake-project") do |lean|
  lean.elaborate("import MyProject\n#check MyProject.foo")
end
```

### Entry points

| Method | Returns | Description |
| --- | --- | --- |
| `RbLean.open(project: nil, strict: false, timeout: 60, scratch: 1, logger: nil) { \|server\| }` | the block's value | Starts a server and always closes it after the block |
| `RbLean.open(...)` (no block) | `RbLean::Server` | The caller closes it |
| `RbLean.elaborate(source, project: nil, strict: false, timeout: nil)` | `RbLean::Result` | One-shot elaboration with `lean --json` |
| `RbLean.elaborate_file(path, ...)` | `RbLean::Result` | One-shot elaboration of a file |
| `RbLean.check(project:, paranoid: false)` | `RbLean::CheckReport` | Runs `lake check`; `success?` and `output` |
| `RbLean.toolchain` | `RbLean::Toolchain` | The lean in use |

- `strict: true` passes `-DwarningAsError=true` to Lean, so Lean itself reports warnings (including `sorry`) as errors.
- `scratch:` is the number of scratch documents used by unnamed `elaborate` calls, i.e. how many of them can run at once.
- `logger:` takes a `Logger`-compatible object, which receives Lean's log messages and stderr. With `RBLEAN_DEBUG=1`, every JSON-RPC message sent and received is logged at debug level too.

### Positions

Lines are 1-based; columns are 0-based and counted in characters (code points). This matches the `line:col` Lean prints in its errors and the indices of Ruby's `String#[]`.
rblean converts to and from LSP's UTF-16 columns internally.

### `success?` and `check`

`Result#success?` means "Lean reported no error" (exit status 0 of `lean`). A `sorry` is a warning, so it can be `true` for an incomplete proof. Leave the question of whether a proof is really correct to `RbLean.check` (`lake check`): rblean never judges proofs itself.

### Threads

One `Server` can be used from several threads. Different documents are elaborated in parallel; operations on the same document run one at a time. Using a parent's `Server` from a forked child raises `RbLean::ClosedError`.

### Errors

Every error is a subclass of `RbLean::Error`. Mistakes in the Lean code are not raised: they come back as messages of a `Result`.

| Error | When |
| --- | --- |
| `ToolchainNotFound` | lean cannot be found |
| `TimeoutError` | `timeout:` passed (the request has been cancelled) |
| `ServerError` | The server answered with an LSP error |
| `ServerCrashed` | The Lean process exited (with its exit status and the tail of stderr) |
| `ClosedError` | A call after `close` |
| `CheckerUnavailable` | `lake check` cannot run (no bwrap, no `lake-manifest.json`, Lean too old, ...) |

## CLI

```
rblean check                       verify with lake check that the proofs are really correct
rblean goals FILE:LINE:COL         print the goals at a position
rblean axioms FILE NAME            print the axioms NAME depends on (#print axioms)
rblean version                     print the rblean and Lean versions

Options:
  -d, --dir DIR         root of the Lake project, default . (same name as lake's option)
      --json            with goals, print JSON (same name as lean's option)
```

Exit status: 0 success; 1 `check` failed, or the file given to `goals` has errors; 2 usage error; 3 toolchain not found, server crashed, or `lake check` could not run.

## Development

```sh
bundle install
bundle exec rake test                       # unit + integration tests (integration tests skip without Lean)
bundle exec steep check                     # type check
```

## License

MIT
