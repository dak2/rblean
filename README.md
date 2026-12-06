<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
    <img src="assets/logo.svg" alt="RbLean" width="240">
  </picture>
</p>

# RbLean

Drive Lean from Ruby. RbLean talks LSP to the language server that ships with Lean (`lean --server`, or `lake serve` in a Lake project) and returns messages, tactic goals and type information as Ruby objects.

## Requirements

- Lean, installed with [elan](https://github.com/leanprover/elan). RbLean does not bundle it; elan picks the version each project's `lean-toolchain` asks for. RbLean looks for `lean` on `PATH`, then in `~/.elan/bin`.
- No extra Lean packages: it uses the server Lean already has, so it follows your project's toolchain.
- Ruby 4.0 or later.
- Only tested on Linux so far; macOS has not been verified. `check` needs Linux, because `lake check` does.

## Installation

```sh
gem install rblean
```

## Usage

```ruby
require "rblean"

# Start a server and elaborate as often as you like. Lean is stopped when the block ends.
RbLean.start do |lean|
  r = lean.elaborate(<<~LEAN)
    theorem t (n : Nat) : n + 0 = n := by
      skip
      simp
  LEAN
  r.success?                    # => true (Lean reported no error)

  # Axioms a theorem depends on (#print axioms)
  lean.axioms("em", "theorem em (p : Prop) : p ∨ ¬p := Classical.em p")
  # => ["propext", "Classical.choice", "Quot.sound"]

  # Axioms of every declaration in the source, e.g. to find sorry (an `example` declares nothing)
  lean.declaration_axioms("theorem t : 1 = 2 := sorry\ntheorem u : True := trivial")
  # => {"t" => ["sorryAx"], "u" => []}

  # Evaluate a term after the source and get it back through Lean.ToJson
  lean.eval("p", <<~LEAN)  # => {"x" => 1, "name" => "a"}
    import Lean
    structure P where
      x : Nat
      name : String
    deriving Lean.ToJson
    def p : P := { x := 1, name := "a" }
  LEAN

  # Call a Lean function; arguments go in through Lean.FromJson
  gcd = lean.bind("Nat.gcd", "")
  gcd.(12, 18)                  # => 6

  # Map an inductive or structure to Data classes, one per constructor
  source = <<~LEAN
    inductive Ty where
      | top
      | name : String → Ty
      | union : Ty → Ty → Ty
    def simp : Ty → Ty
      | .union a .top => a
      | t => t
  LEAN
  Ty = lean.bind("Ty", source)  # Ty::Top, Ty::Name, Ty::Union
  simp = lean.bind("simp", source)
  simp.(Ty::Union.new(Ty::Name.new("𝕜"), Ty::Top.new))  # => #<data Ty::Name _1="𝕜">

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
end

# Elaborate once, without a server
RbLean.elaborate("#eval 6 * 7").infos.map(&:text)  # => ["42"]

# Verify that the proofs are really correct with lake check (Linux only)
report = RbLean.check(project: "path/to/lake-project")
report.success?                 # => true / false
```

To import the modules of a Lake project, pass `project:` (run `lake build` there first).

```ruby
RbLean.start(project: "path/to/lake-project") do |lean|
  lean.elaborate("import MyProject\n#check MyProject.foo")

  # A document named after an existing project file elaborates under that file's module,
  # which Lean puts into generated names such as anonymous instances
  lean.document("MyProject/Inst.lean")
      .declaration_axioms("instance : Inhabited Nat := ⟨sorry⟩")
  # => {"instInhabitedNat_myProject" => ["sorryAx"]}
end
```

## CLI

```
rblean check                       verify with lake check that the proofs are really correct
rblean goals FILE:LINE:COL         print the goals at a position
rblean axioms FILE [NAME]          print the axioms NAME (or each declaration in FILE) depends on
rblean version                     print the rblean and Lean versions

Options:
  -d, --dir DIR         root of the Lake project, default `.`
      --json            with goals, print JSON
```

## Design

See [docs/design.md](docs/design.md) for the principles and non-goals.

## Development

```sh
bundle install
bundle exec rake test                       # unit + integration tests (integration tests skip without Lean)
bundle exec steep check                     # type check
```

## License

[MIT](LICENSE.txt)
