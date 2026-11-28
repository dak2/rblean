# rblean

Drive Lean 4 from Ruby. rblean talks LSP to the language server that ships with Lean (`lean --server`, or `lake serve` in a Lake project) and returns messages, tactic goals and type information as Ruby objects.

- No extra Lean packages: it uses the server Lean already has, so it follows your project's toolchain.
- Runtime dependencies: the Ruby standard library only.
- Ruby 4.0 or later. Linux and macOS are supported (`check` is Linux-only, because `lake check` is).

## Installation

```sh
gem install rblean
```

rblean does not bundle Lean. Install it with [elan](https://github.com/leanprover/elan), which also picks the version each project's `lean-toolchain` asks for. rblean looks for it in this order: the `lean:` argument, `RBLEAN_LEAN` / `RBLEAN_LAKE`, `LEAN` / `LAKE`, `PATH`, then `~/.elan/bin`.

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
  r.goals(line: 2, column: 2)   # => [#<data RbLean::Goal text="n : Nat\n⊢ n + 0 = n">]

  r = lean.elaborate("example : 1 = 2 := by decide")
  r.errors.first.to_s           # => "1:22: error: Tactic `decide` proved that the proposition\n  1 = 2\nis false"

  # Advanced: keep editing one document and elaborate it again
  source = "theorem g : 2 + 2 = 4 := by\n  sorry\n"
  doc = lean.document("Search.lean", source)
  found = %w[simp rfl decide].find do |tactic|
    doc.update(source.sub("sorry", tactic)).elaborate.warnings.empty?
  end
  found                         # => "simp"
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
| `RbLean.open(project: nil, lean: nil, strict: false, timeout: 60, scratch: 1, logger: nil) { \|server\| }` | the block's value | Starts a server and always closes it after the block |
| `RbLean.open(...)` (no block) | `RbLean::Server` | The caller closes it |
| `RbLean.elaborate(source, project: nil, lean: nil, strict: false)` | `RbLean::Result` | One-shot elaboration with `lean --json` |
| `RbLean.elaborate_file(path, ...)` | `RbLean::Result` | One-shot elaboration of a file |
| `RbLean.check(project:, paranoid: false, lean: nil)` | `RbLean::CheckReport` | Runs `lake check` and returns its report |
| `RbLean.toolchain(project: nil, lean: nil)` | `RbLean::Toolchain` | The lean / lake in use and their version |

- `strict: true` passes `-DwarningAsError=true` to Lean, so Lean itself reports warnings (including `sorry`) as errors.
- `scratch:` is the number of scratch documents used by unnamed `elaborate` calls, i.e. how many of them can run at once.
- `logger:` takes a `Logger`-compatible object, which receives Lean's log messages and stderr. With `RBLEAN_DEBUG=1`, every JSON-RPC message sent and received is logged at debug level too.

### Positions

Lines are 1-based; columns are 0-based and counted in characters (code points). This matches the `line:col` Lean prints in its errors and the indices of Ruby's `String#[]`. rblean converts to and from LSP's UTF-16 columns internally, so the server and `RbLean.elaborate` give the same values.

### `success?` and `check`

`Result#success?` means "Lean reported no error" (exit status 0 of `lean`). A `sorry` is a warning, so it can be `true` for an incomplete proof. Leave the question of whether a proof is really correct to `RbLean.check` (`lake check`): rblean never judges proofs itself.

### Threads

One `Server` can be used from several threads. Different documents are elaborated in parallel; operations on the same document run one at a time. Using a parent's `Server` from a forked child raises `RbLean::ClosedError`.

### Errors

Every error is a subclass of `RbLean::Error`. Mistakes in the Lean code are not raised: they come back as messages of a `Result`.

| Error | When |
| --- | --- |
| `ToolchainNotFound` | lean / lake cannot be found |
| `TimeoutError` | `timeout:` passed (the request has been cancelled) |
| `ServerError` | The server answered with an LSP error |
| `ServerCrashed` | The Lean process exited (with its exit status and the tail of stderr) |
| `ClosedError` | A call after `close` |
| `NoServerError` | goals / hover were asked of a `Result` from `RbLean.elaborate` |
| `CheckerUnavailable` | `lake check` cannot run (no bwrap, not Linux, not a Lake project, ...) |

## CLI

```
rblean check                       verify with lake check that the proofs are really correct
rblean goals FILE:LINE:COL         print the goals at a position
rblean version                     print the rblean and Lean versions

Options:
  -d, --dir DIR         root of the Lake project (same name as lake's option)
      --lean PATH       the lean executable
      --json            print JSON (same name as lean's / lake's option)
      --paranoid        with check, also verify with the external checkers bundled with Lean
```

Exit status: 0 success; 1 `check` failed, or the file given to `goals` has errors; 2 usage error; 3 toolchain not found, server crashed, or `lake check` could not run.

To just run one file through Lean and see its errors, use Lean's own `lean Foo.lean` / `lake lean Foo.lean`.

## Development

```sh
bundle install
bundle exec rake test                       # unit + integration tests (integration tests skip without Lean)
RBLEAN_TEST_CHECK=1 bundle exec rake test   # also run the lake check test (Linux + bwrap)
bundle exec rake steep                      # type check
```

## License

MIT
