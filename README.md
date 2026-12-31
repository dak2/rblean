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
- Linux or macOS. `check` needs Linux, because `lake check` does.

## Installation

```sh
gem install rblean
```

## Usage

Each section below is one use case. The examples assume `require "rblean"`.

### Check Lean source

`RbLean.elaborate` runs Lean once on a source string and returns a `Result` with Lean's messages. Use `RbLean.elaborate_file` for a file on disk.

```ruby
r = RbLean.elaborate("example : 1 = 2 := by decide")
r.success?         # => false (true when Lean reports no error)
e = r.errors.first
[e.line, e.column] # => [1, 22]
e.text             # => "Tactic `decide` proved that the proposition\n  1 = 2\nis false"

RbLean.elaborate("#eval 6 * 7").infos.map(&:text)  # => ["42"]
```

`r.warnings` and `r.infos` hold the other messages. Pass `strict: true` to turn warnings into errors.

### Prove a theorem written in Ruby

`RbLean.theorem` turns a block into a Lean theorem, and `prove` asks Lean for a proof. Read this one as "for every natural number `n` and `m`, `n - m + m == n`, where `m <= n`":

```ruby
require "rblean/theorem"

sub_add = RbLean.theorem(:sub_add) { |n: Nat, m: Nat| n - m + m == n }.where { m <= n }
sub_add.prove  # => true

puts sub_add.to_lean
# theorem sub_add (n : Nat) (m : Nat) (h1 : m ≤ n) :
#     n - m + m = n := by
#   first
#   | grind
#   | (simp_all; done)
#   | (induction n generalizing m <;> grind)
#   | (induction m generalizing n <;> grind)
```

The last lines are the proof: Lean tries each tactic until one works.

`where` adds a condition on the theorem's variables, and can be repeated. When Lean finds that no values satisfy the conditions, such as `n > 10 && n < 5`, `prove` raises `TermError`: anything would follow from them. To prove that on purpose, give the theorem `false` as its conclusion.

The blocks are not run: RbLean reads their source and writes the same expression in Lean, so `Nat` is Lean's type, and the blocks must come from a file or irb.

| Ruby | Lean |
| --- | --- |
| `\|n: Nat, xs: List[Nat]\|` | `(n : Nat) (xs : List Nat)` |
| `.where { p }` | `(h1 : p)` |
| `==`, `!=`, `<=`, `>=`, `**` | `=`, `≠`, `≤`, `≥`, `^` |
| `&&`, `\|\|`, `!`, `p.implies(q)` | `∧`, `∨`, `¬`, `→` |
| `c ? a : b`, `if c then a else b end` | `if c then a else b` |
| `[x, *xs, *ys]` | `([x] ++ xs ++ ys : List _)` |
| `nil` | `Option.none` |
| `double(n)`, `List.range(n)` | `double n`, `List.range n` |
| `xs.map { \|x\| x + 1 }.length` | `(xs.map (fun x => x + 1)).length` |
| `Exists { \|k: Int\| k + 1 == 0 }` | `Exists (fun (k : Int) => k + 1 = 0)` |
| `xs[i]` | `xs[i]`, which needs `i` in bounds |

Operators and methods keep Lean's meaning, which can differ from Ruby's:

| Expression | Ruby | Lean |
| --- | --- | --- |
| `n - m` for `n: Nat`, `m: Nat` and `m > n` | below zero | `0` |
| `n / 0`, `n % 0` | `ZeroDivisionError` | `0`, `n` |
| `a % -2` for 7, `a / -2` for -7 | `-1`, `3` | `1`, `4` |
| `x == x` for a `Float` that is NaN | `false` | `true` |
| `x + 1` for a `UInt8` of 255 | `256` | `0` |

A number too large for its type, such as `x < 256` for `x: UInt8`, raises `TermError`: Lean would take it for `0`.

Lean works out the type of a block's variable. When only numbers could tell it, as in `Exists { |k| k + 1 == 0 }`, it takes `Nat`, so give the type: `|k: Int|`.

Method names are Lean's too: `length` for a list's `size`, `contains` for `include?`, `all` for `all?`, `filter` for `select`, `Item.mk(1)` for `Item.new(1)` and `Action.read` for a symbol such as `:read`.

A local variable outside the block that is not one of the theorem's stands for its integer, string or boolean value; a constant is a Lean name, not Ruby's value. Anything else raises `ArgumentError`.

To use your own Lean definitions, pass their source after the name, as for `bind`. The proof may look inside the definitions of that source, and inside the functions the blocks call by name, such as `double`. When it fails, `by` takes the tactics, as a block or as Lean text:

```ruby
even = RbLean.theorem(:double_even, "def double (n : Nat) := 2 * n") { |n: Nat| double(n) % 2 == 0 }
even.prove                       # => true
even.by { simp [double] }.prove  # => true
```

A proof may need a lemma, a theorem proved on the way. Give it to `prove` as `lemma:`:

```ruby
source = "def reverse : List Nat → List Nat\n  | [] => []\n  | x :: xs => reverse xs ++ [x]"
reverse_twice = RbLean.theorem(:reverse_twice, source) { |xs: List[Nat]| reverse(reverse(xs)) == xs }
reverse_joined = RbLean.theorem(:reverse_joined, source) do |xs: List[Nat], ys: List[Nat]|
  reverse([*xs, *ys]) == [*reverse(ys), *reverse(xs)]
end

reverse_twice.prove                         # => false
reverse_twice.prove(lemma: reverse_joined)  # => true
```

`reverse_twice.prove!` shows the step that needs the lemma: `reverse (reverse tail ++ [head]) = head :: tail`.

The lemma is proved too, so one that is not proved gives `false`. It needs the same Lean source as the theorem, or none. `lemma:` also takes an array, where each lemma may use the ones before it. Tactics given to `by` use a lemma only if they name it: `by { simp [reverse_joined] }`.

`prove` returns `true` when Lean accepts the proof and it depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`, so a proof by `sorry` gives `false`. A mistake in the source raises `SourceError`, and one in the theorem's statement, such as an unknown name, `TermError`. Declare type variables too: `|a: Type, xs: List[a]|`.

`false` means that the proof did not work: the theorem may be false, or only need other tactics. `prove!` raises a `ProofError` that says which: it gives values that make the theorem false, or a step that Lean cannot show. `counterexample` only looks for the values:

```ruby
sub_add = RbLean.theorem(:sub_add) { |n: Nat, m: Nat| n - m + m == n }
sub_add.prove                            # => false
sub_add.counterexample                   # => {n: 0, m: 1}
sub_add.where { m <= n }.counterexample  # => nil

sub_add.prove!
# RbLean::ProofError: sub_add is false for n = 0, m = 1

sub_add.by("sorry").prove!
# RbLean::ProofError: sub_add is proved only by assuming sorryAx
```

`counterexample` tries small generated values, and values near the numbers and strings in the source and the theorem, that satisfy every `where`, as it does [for Ruby code](#test-ruby-code-against-a-lean-property), so `nil` is not a proof. It raises `TermError` when Lean cannot decide a condition or the conclusion, such as `Exists { |k| n == 2 * k }`, or when a variable is a type, a proposition or a function.

The first call starts Lean, and later ones reuse it until Ruby exits. Inside a [`RbLean.start`](#keep-a-server-running) block, theorems use that block's server instead, so its options apply and Lean stops with the block:

```ruby
RbLean.start(project: "path/to/MyProject") { theorem.prove }
```

`RbLean.with_server` does the same for a server that is already running, and leaves it open:

```ruby
lean = RbLean.start(project: "path/to/MyProject")
RbLean.with_server(lean) { theorem.prove }
```

### Keep a server running

Starting Lean takes time. To elaborate many sources, start a server once with `RbLean.start`. The block form stops Lean when the block ends. Later sections call that server `lean`.

```ruby
RbLean.start do |lean|
  lean.elaborate("theorem t (n : Nat) : n + 0 = n := by simp").success?  # => true
  lean.elaborate("theorem u : 1 = 2 := by simp").success?               # => false
end
```

### Find sorry and axioms

`declaration_axioms` lists the axioms each declaration in the source depends on. A proof that uses `sorry` depends on `sorryAx`.

```ruby
RbLean.start do |lean|
  lean.declaration_axioms("theorem t : 1 = 2 := sorry\ntheorem u : True := trivial")
  # => {"t" => ["sorryAx"], "u" => []}

  # The axioms of one declaration, like #print axioms
  lean.axioms("em", "theorem em (p : Prop) : p ∨ ¬p := Classical.em p")
  # => ["propext", "Classical.choice", "Quot.sound"]
end
```

An `example` has no name, so all of them share one entry, `"example"`, with every axiom they depend on.

`declarations` lists the same declarations one by one, each `example` included, and says which are proofs: those whose type is a proposition.

```ruby
RbLean.start do |lean|
  lean.declarations("def two := 2\nexample : two = 2 := rfl").map { |d| [d.name, d.proof?] }
  # => [["two", false], ["example", true]]
end
```

`vacuous?` is true for a proof whose hypotheses Lean finds contradictory: it holds for no values, so it says nothing. A theorem that concludes `False` is never vacuous, as that is the way to state the contradiction on purpose. Lean does not find every contradiction.

```ruby
RbLean.start do |lean|
  lean.declarations("theorem t (n : Nat) (h : n > 5) (h' : n < 3) : n = 100 := by omega").first.vacuous?  # => true
end
```

### Read the goals of a proof

A document is a named source that the server keeps open. `goals` returns the tactic goals at a position (1-based line and column), and `term_goal` the expected type of the term there.

```ruby
RbLean.start do |lean|
  doc = lean.document("Goals.lean")
  doc.goals("theorem g : 2 + 2 = 4 := by\n  sorry\n", line: 2, column: 2)
  # => [#<data RbLean::Goal text="⊢ 2 + 2 = 4">] (nil outside a tactic, [] when no goal is left)

  doc.term_goal("example : 2 + 2 = 4 := rfl", line: 1, column: 23)
  # => #<data RbLean::Goal text="⊢ 2 + 2 = 4">
end
```

### Try tactics one by one

Elaborating the same document again lets Lean reuse the unchanged prefix, so only the edited part is checked again.

```ruby
RbLean.start do |lean|
  doc = lean.document("Search.lean")
  source = "theorem g : 2 + 2 = 4 := by\n  sorry\n"
  %w[simp rfl decide].find do |tactic|
    r = doc.elaborate(source.sub("sorry", tactic))
    r.success? && r.warnings.empty?
  end
  # => "simp"
end
```

### Evaluate a Lean term

`eval` evaluates a term after the source and returns its value through `Lean.ToJson`, as a Ruby object.

```ruby
RbLean.start do |lean|
  lean.eval("p", <<~LEAN)
    import Lean
    structure P where
      x : Nat
      name : String
    deriving Lean.ToJson
    def p : P := { x := 1, name := "a" }
  LEAN
  # => {"x" => 1, "name" => "a"}
end
```

It raises `TermError` when the term fails, and `SourceError` when an error in the source keeps the term from running.

### Call Lean functions from Ruby

`bind` turns a Lean function into a lambda, and an inductive or structure into a module with one `Data` class per constructor. Values go in through `Lean.FromJson` and come back through `Lean.ToJson`; RbLean derives both unless the type already has them.

```ruby
RbLean.start do |lean|
  gcd = lean.bind("Nat.gcd", "")
  gcd.(12, 18)  # => 6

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
end
```

A class not assigned to a constant prints with its Lean constructor name, such as `#<data Ty.name _1="𝕜">`.

A structure field with a default, such as `port : Nat := 80`, may be left out of `new`. A default that reads other fields stays required.

Values map like this:

| Lean | Ruby |
| --- | --- |
| `Nat`, `Int`, `Fin n`, `UInt8`–`UInt64`, `USize`, `Int8`–`Int64` | `Integer`, checked against the type's range |
| `Float` | `Float`, `NaN` and `Infinity` included |
| `String` | `String` |
| `Char` | a `String` of one character |
| `Bool` | `true`, `false` |
| `List α`, `Array α` | `Array` |
| `Vector α n` | `Array` of `n` elements |
| `Option α` | the value, or `nil` for `none` |
| `α × β × γ` | `[a, b, c]` |
| `Std.HashMap α β` | `Hash` |
| `Std.HashSet α` | `Set` |
| `Except ε α` | the value of `.ok`; `.error e` raises `ExceptError`, a `TermError` whose `value` is `e`; pass an `ExceptError` for `.error` |
| `α ⊕ β` | `[:inl, a]` or `[:inr, b]` |
| `{x : α // p x}` | the value of `α`; Lean checks `p` when it decodes it, so `p` must be decidable |
| an inductive or structure without its own `ToJson` and `FromJson` | its `Data` class |
| any other type with `ToJson` and `FromJson` | its JSON, such as a `Hash` |

`bind` raises `TermError` for:

- a Lean core type, such as `Nat`
- a type with indices, such as `Vec α n`
- a type with its own `ToJson` and `FromJson`: pass its JSON instead
- an inductive with constructors that would be the same Ruby constant, such as `read` and `Read`
- a type with a proof field, such as `ok : lo ≤ hi`: Lean cannot derive its `ToJson` and `FromJson`, so give it its own
- a polymorphic function, or one with an implicit argument or instance Lean cannot find
- a function with a type argument, such as `(α : Type)`
- a type without `ToJson` or `FromJson`, such as `Std.TreeSet α`, when the function is called

A function's proof arguments, such as `(h : i < xs.size)`, are not passed from Ruby: Lean decides each proposition when the function is called and raises `TermError` when it does not hold. `bind` raises `TermError` for a proposition Lean cannot decide.

Calling a bound function raises `TermError` when Lean rejects a value, `SourceError` when an error in the source keeps the function from running, and `ArgumentError` for a wrong number of arguments or a `Data` value bound on another source.

### Test Ruby code against a Lean property

`counterexample` runs the block on values generated from a Lean property's argument types, small ones first and then ones near the numbers and strings in the source, and asks Lean whether each result satisfies it. The property is a function returning `Bool` whose last argument is the block's result. It returns failing inputs, shrunk while they still fail (for up to 50 rounds, and not past a value the block raises on), and the block's result, or `nil`. When the block raises, the message ends with the arguments it got. This tests the Ruby code on many values; it does not prove it.

[examples/checkout](examples/checkout) goes from a bug found this way to a proof of the rule and a CI job.

```ruby
source = <<~LEAN
  def doubles (n m : Nat) : Bool := m == 2 * n
LEAN
RbLean.start do |lean|
  lean.counterexample("doubles", source) { |n| n * 2 }  # => nil
  lean.counterexample("doubles", source) { |n| n + 2 }  # => [[0], 2]
end
```

A proof argument, such as `(h : i < xs.length)`, is a precondition: the block gets only the other inputs, and cases where Lean decides it does not hold are skipped. A subtype, such as `{n : Nat // n > 0}`, works the same way, also as a structure's field: values are generated from the underlying type and those outside the condition are skipped. It raises `TermError` when no generated inputs satisfy them, and for a subtype with its own JSON.

An `Except` input is given to the block as the value of `.ok`, or as an `ExceptError` for `.error`, not raised. Return an `ExceptError` for an `Except` result's `.error`. An `Except` whose `.ok` holds another `Except`, also inside an `Option` or a subtype, is not generated: Ruby could not tell its `.ok (.error e)` from `.error e`.

### Use a Lake project

Pass `project:` to import the modules of a Lake project. Run `lake build` there first. The example uses a project made with `lake new MyProject lib`.

```ruby
RbLean.start(project: "path/to/MyProject") do |lean|
  lean.elaborate("import MyProject\n#check hello").infos.map(&:text)
  # => ["hello : String"]

  # A document named after a project file elaborates under that file's module,
  # which Lean puts into generated names such as anonymous instances
  lean.document("MyProject/Inst.lean").declaration_axioms("instance : Inhabited Nat := ⟨sorry⟩")
  # => {"instInhabitedNat_myProject" => ["sorryAx"]}
end
```

### Verify a whole project

`RbLean.check` runs `lake check`, which builds a Lake project and re-checks every proof with the kernel. It needs Linux.

```ruby
report = RbLean.check(project: "path/to/MyProject")
report.success?  # => true or false
report.output    # => what lake check printed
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

`rblean axioms` exits with 1 when it prints an axiom other than `propext`, `Classical.choice` and `Quot.sound`, such as `sorryAx`.

## Design

See [docs/design.md](docs/design.md) for the principles and non-goals.

## Development

```sh
bundle install
bundle exec rake test                       # unit + integration tests (integration tests skip without Lean)
bundle exec rake test:examples              # the examples' own tests, which need Lean
bundle exec steep check                     # type check
```

## License

[MIT](LICENSE.txt)
