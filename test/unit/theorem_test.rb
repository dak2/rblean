# frozen_string_literal: true

require "open3"
require "tmpdir"
require_relative "../test_helper"
require "rblean/theorem"

class TheoremTest < Minitest::Test
  def test_to_lean
    theorem = RbLean.theorem(:sub_add) { |n: Nat, m: Nat| n - m + m == n }.where { m <= n && n > 1 }.where { even(m) }
    assert_equal <<~LEAN, theorem.to_lean
      theorem sub_add (n : Nat) (m : Nat) (h1 : m ≤ n) (h2 : n > 1) (h3 : even m) :
          n - m + m = n := by
        first
        | grind
        | (simp_all; done)
        | grind [even]
        | (induction n generalizing m <;> grind [even])
        | (induction m generalizing n <;> grind [even])
        | (fun_induction even <;> grind [even])
    LEAN
  end

  def test_a_dotted_name_opens_no_namespace
    %w[List.twice _root_.List.twice].each do |name|
      assert_equal "theorem _root_.List.twice (n : Nat) :", RbLean.theorem(name) { |n: Nat| n == n }.to_lean.lines.first.chomp # rubocop:disable Lint/BinaryOperatorWithIdenticalOperands
    end
  end

  def test_where_names_the_theorem_variables
    n = 5
    limit = n
    theorem = RbLean.theorem(:t) { |n: Nat| n != 0 }
    assert_equal({ h1: "n > 5" }, theorem.where { n > limit }.hypotheses)
    assert_empty theorem.hypotheses
    assert_raises(ArgumentError) { theorem.where { k > 1 } }
    assert_raises(ArgumentError) { theorem.where { |m| m > 1 } }
  end

  def test_proves_with_the_functions_it_names
    theorem = RbLean.theorem(:t) { |n: Nat, xs: List[Nat]| Demo.double(n) == xs.sum }.where { List.range(n) == xs }
    assert_equal %w[Demo.double List.range], theorem.functions
    assert_equal(<<~LEAN, theorem.to_lean[/:= by\n(.*)/m, 1].gsub(/^  /, ""))
      first
      | grind
      | (simp_all; done)
      | try simp only [Demo.double] at *
        try simp only [List.range] at *
        all_goals grind
      | grind [Demo.double, List.range]
      | (induction n generalizing xs <;> grind [Demo.double, List.range])
      | (induction xs generalizing n <;> grind [Demo.double, List.range])
      | (fun_induction Demo.double <;> grind [Demo.double, List.range])
      | (fun_induction List.range <;> grind [Demo.double, List.range])
    LEAN
  end

  def test_proves_with_every_definition_of_the_source
    tactics = RbLean.theorem(:t, "def f := 1") { |n: Nat| n.g == 1 }.to_lean
    assert_operator tactics, :end_with?, <<-LEAN
  | grind +locals
  | (induction n <;> grind +locals)
  | (simp_all +locals; done)
  | (induction n <;> (simp_all +locals; done))
    LEAN
  end

  def test_induction_keeps_the_variables_its_type_names
    theorem = RbLean.theorem(:t) { |a: Type, ab: Nat, xs: List[a]| len(xs) == ab }
    assert_includes theorem.to_lean, "(induction xs generalizing ab <;>"
  end

  def test_types
    theorem = RbLean.theorem(:t) { |a: Type, h1: List[Option[a]], i: Fin[3], m: Std::HashMap[Nat, String], f: "Nat → Nat"| f.(i) == h1[m] }.where { i != 0 }
    assert_equal "f i = h1[m]", theorem.conclusion
    assert_includes theorem.to_lean, "  | grind\n"
    assert_equal("(a : Type) (h1 : List (Option a)) (i : Fin 3) (m : Std.HashMap Nat String) (f : Nat → Nat) (h2 : i ≠ 0)",
                 theorem.to_lean[/t (.*) :$/, 1])
  end

  def test_a_type_as_text_stays_one_argument
    assert_includes RbLean.theorem(:t) { |fs: List["Nat → Nat"]| fs == fs.reverse }.to_lean, "(fs : List (Nat → Nat))"
  end

  def test_lemma_must_be_a_theorem_of_the_same_source
    theorem = RbLean.theorem(:t, "def one := 1") { 1 + 0 == 1 }
    other = RbLean.theorem(:other, "def one := 2") { 1 + 1 == 2 }
    assert_match(/lemma needs a theorem, not String/, assert_raises(ArgumentError) { theorem.prove(lemma: "other") }.message)
    assert_raises(ArgumentError) { theorem.prove(lemma: {}) }
    assert_match(/give other the Lean source of t, or none/, assert_raises(ArgumentError) { theorem.prove(lemma: [other]) }.message)
  end

  def test_lemma_must_not_take_a_name_of_the_theorem
    theorem = RbLean.theorem(:t) { |n: Nat, k: Nat| max(n, k) >= n }.where { n > k }
    %w[max A.max «max» n h1 Nat].each do |name|
      lemma = RbLean.theorem(name) { 1 + 1 == 2 }
      assert_match(/rename the lemma #{name}/, assert_raises(ArgumentError) { theorem.prove(lemma:) }.message)
      assert_raises(ArgumentError) { lemma.with(name: "last").prove(lemma: [lemma, theorem]) }
    end
  end

  def test_tactics
    theorem = RbLean.theorem(:t) { |n: Nat| double(n) == n + n }
    assert_includes theorem.to_lean, "  | grind [double]\n  | (induction n <;>"
    assert_equal("simp [double, Nat.add_comm]\nexact (f h1)\nomega", theorem.by do
      simp [double, Nat.add_comm]
      exact f(h1)
      omega
    end.tactics)
    assert_equal("  cases n\n  · rfl\n", theorem.by("cases n\n· rfl").to_lean[/:= by\n(.*)/m, 1])
  end

  def test_operators_keep_ruby_grouping
    assert_equal("(a - (b - 1)) * 2 = a ^ b", show { |a: A, b: A| (a - (b - 1)) * 2 == a**b })
    assert_equal("¬(f a) ∧ (b ≠ 2 ∨ a < b)", show { |a: A, b: A| !f(a) && (b != 2 || a < b) })
    assert_equal("a = b → 2 * b = -(-a)", show { |a: A, b: A| (a == b).implies(2 * b == -(-a)) })
  end

  # rubocop:disable-next Style/YodaCondition, Style/NumericPredicate
  def test_nothing_is_evaluated_by_ruby
    assert_equal("a = a + (1 + -2 + 1)", show { |a: A| a == a + (1 - 2 + 1) })
    assert_equal("0 = a ∨ a > 0", show { |a: A| 0 == a || a > 0 })
  end

  def test_a_difference_below_zero_is_not_a_natural_number
    low = 2
    high = 5
    assert_equal("2 + -5 ≥ 0", show { low - high >= 0 })
    assert_equal("a * (2 * 2 + -(1 + 5)) = 3 - -1", show { |a: A| a * ((low * 2) - (1 + high)) == 3 - -1 })
    assert_equal("5 - 2 = a - 5", show { |a: A| high - low == a - high })
    assert_equal("a (fun low => low - 5)", show { |a: A| a.() { |low| low - high } })
  end

  # rubocop:disable-next Style/NumericPredicate
  def test_a_difference_of_any_known_integers
    base = 2
    assert_equal("2 + -(2 ^ 2) ≥ 0", show { base - (base**2) >= 0 })
    assert_equal("10 - 3 ^ 2 + -5 ≥ 0", show { 10 - (3**2) - 5 >= 0 })
    assert_equal("2 + -(7 / 2) = 2 - 7 % 2", show { 2 - (7 / 2) == 2 - (7 % 2) })
    assert_equal("2 + -(if a > 0 then 5 else 0) = 0", show { |a: A| 2 - (a > 0 ? 5 : 0) == 0 })
    assert_equal("5 - (if a > 0 then 5 else 0) = 0", show { |a: A| 5 - (a > 0 ? 5 : 0) == 0 })
    assert_equal("(if a > 0 then 5 else 0) - (if a > 0 then 5 else 0) = 0", show { |a: A| (a > 0 ? 5 : 0) - (a > 0 ? 5 : 0) == 0 })
    assert_equal("a - 2 ^ 1000000000 = 0", show { |a: A| a - (2**1_000_000_000) == 0 })
    assert_rejected("cannot translate `2**1_000_000_000`") { 5 - (2**1_000_000_000) == 0 }
    # Lean's values, where Ruby raises ZeroDivisionError
    assert_equal("2 - 7 / 0 = 2 + -(7 % 0)", show { 2 - (7 / 0) == 2 - (7 % 0) })
  end

  # rubocop:disable-next Style/LambdaCall
  def test_call_without_an_argument_is_a_function_of_lean
    assert_equal("a.call = a 1", show { |a: A| a.call == a.call(1) })
    assert_rejected("cannot translate `a.!(1)`") { |a: A| a.!(1) }
  end

  def test_calls_and_literals
    limit = 3
    assert_equal('(a.map (fun x => x + b)).take 3 = ["𝕜\\"", true]',
                 show { |a: A, b: A| a.map { |x| x + b }.take(limit) == ["𝕜\"", true] })
    assert_equal("f (a + 1) = (List.range b)[0]", show { |a: A, b: A| f(a + 1) == List.range(b)[0] })
    assert_equal("Exists (fun (k : Int) => k + 2 = 1)", show { Exists { |k: Int| k + 2 == 1 } })
    assert_equal("Exists (fun n (i : Fin n) => i = a)", show { |a: A| Exists { |n, i: Fin[n]| i == a } })
    assert_rejected("i needs a Lean type") { |a: A| Exists { |i:| i == a } }
    assert_equal("a.all (fun it => it = (2).succ)", show { |a: A| a.all { it == 2.succ } })
  end

  def test_escapes_strings
    text = "𝕜\\\"\r\n"
    assert_equal('a = "𝕜\\\\\\"\\r\\n"', show { |a: A| a == text })
  end

  # rubocop:disable-next Style/NestedTernaryOperator, Style/TernaryParentheses, Style/ConditionalAssignment, Style/NumericPredicate, Style/OneLineConditional
  def test_conditionals
    assert_equal("(if a > b then 1 else a) + 1 = a", show { |a: A, b: A| (a > b ? 1 : a) + 1 == a })
    assert_equal("if a = 1 then b = 1 else if a = 2 then b = 2 else b = 3",
                 show { |a: A, b: A| if a == 1 then b == 1 elsif a == 2 then b == 2 else b == 3 end })
    assert_equal("f (if (if a then b else a) then (if b then 1 else 2) else 3) = [if a then 1 else 2]",
                 show { |a: A, b: A| f((a ? b : a) ? (b ? 1 : 2) : 3) == [a ? 1 : 2] })
    assert_equal("(if _ : b < a.length then a[b] else 0) = 0", show { |a: A, b: A| (b < a.length ? a[b] : 0) == 0 })
  end

  def test_nil_and_splats
    assert_equal("a.head? = Option.none", show { |a: A| a.head? == nil }) # rubocop:disable Style/NilComparison
    assert_equal("([1, 2] ++ a ++ (b + a) ++ [3] : List _) = []", show { |a: A, b: A| [1, 2, *a, *(b + a), 3] == [] })
    assert_equal("(a : List _) = a", show { |a: A| [*a] == a })
  end

  def test_reads_a_lambda
    assert_equal("a = 1", show(&->(a: A) { a == 1 }))
    assert_equal("a = 1", show(&-> (a: A) { a == 1 })) # rubocop:disable Layout/SpaceInLambdaLiteral
    assert_equal("1 = 1", show(&-> { 1 == 1 })) # rubocop:disable Lint/BinaryOperatorWithIdenticalOperands
  end

  def test_reads_the_main_script_after_chdir
    script = "require 'rblean/theorem'\nDir.chdir('other')\nputs RbLean.theorem(:t) { |a: A| a == 1 }.conclusion\n"
    Dir.mktmpdir do |dir|
      Dir.mkdir("#{dir}/other")
      File.write("#{dir}/main.rb", script)
      File.write("#{dir}/other/main.rb", script.sub("a == 1", "a == 2"))
      out, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("lib"), "main.rb", chdir: dir)
      assert_equal ["a = 1\n", true], [out, status.success?]
    end
  end

  def test_rejects_a_block_edited_after_it_was_loaded
    Dir.mktmpdir do |dir|
      path = "#{dir}/blocks.rb"
      write = ->(body, rest = "1") { File.write(path, "BLOCKS = [proc { |a: A| #{body} }, #{rest}]\n") }
      load_blocks = lambda do
        load(path, mod = Module.new)
        mod::BLOCKS.first
      end
      write.("a != 1")
      block = load_blocks.()
      # The same place, but another meaning, another name or no Ruby at all
      ["a == 1", "b != 1", "a != 2", "a !== "].each do |body|
        write.(body)
        assert_rejected("blocks.rb:1", &block)
      end
      write.("a == 1")
      assert_equal "a = 1", show(&load_blocks.())
      # Only something else in the file
      write.("a == 1", "[2, 3]")
      assert_equal "a = 1", show(&load_blocks.().tap { write.("a == 1", "4") })
    end
  end

  def test_reads_a_block_whose_file_got_another_local
    Dir.mktmpdir do |dir|
      path = "#{dir}/blocks.rb"
      write = ->(body, rest = "") { File.write(path, "x = 1; y = 2; BLOCK = proc { |a: A| #{body} }#{rest}\n") }
      write.("a == x")
      load(path, mod = Module.new)
      write.("a == x", "; z = 3")
      assert_equal "a = 1", show(&mod::BLOCK)
      write.("a == y", "; z = 3")
      assert_rejected("blocks.rb:1", &mod::BLOCK)
      write.("a == y")
      assert_rejected("blocks.rb:1", &mod::BLOCK)
    end
  end

  def test_reads_a_block_typed_in_irb
    saved = RubyVM.keep_script_lines
    RubyVM.keep_script_lines = true
    session = 2.then { |limit| binding }
    # Not line 1: irb gives each input the line it has in the session.
    irb = ->(source) { eval(source, session, "(irb)", 7) } # rubocop:disable Security/Eval
    assert_equal(["a = 1", "a = 2"], irb.("[proc { |a: A| a == 1 },\nproc { |a: A| a == limit }]").map { show(&it) })
    assert_rejected("cannot read the block's source", &irb.("[proc { |a: A| a == 1 },\n proc { |a: A| a == 2 }]").first)
  ensure
    RubyVM.keep_script_lines = saved
  end

  # rubocop:disable-next Naming/AsciiIdentifiers, Naming/VariableName
  def test_quotes_the_names_that_lean_cannot_read
    theorem = RbLean.theorem(:二倍の定理) { |年齢: Nat, from: P, α: Nat| 二倍(年齢) + from.年齢 == from.at + α }.where { 年齢 < 3 }
    assert_equal "theorem «二倍の定理» («年齢» : Nat) («from» : P) (α : Nat) (h1 : «年齢» < 3) :\n    " \
                 "«二倍» «年齢» + «from».«年齢» = «from».at + α := by\n  simp\n", theorem.by { simp }.to_lean
    assert_equal "xs.map (fun «値» => «値» + 1) = xs", show(&proc { |xs: List[Nat]| xs.map { |値| 値 + 1 } == xs })
    # Not the tactic `show`, only the theorem's variable
    tactics = RbLean.theorem(:t) { |at: Nat| at + 1 == at }.by { show(at + 1 == at) }.tactics
    assert_equal "show («at» + 1 = «at»)", tactics
    assert_match(/\Atheorem _root_\.List\.«二倍»\.«a\.b» /, RbLean.theorem(:"List.二倍.«a.b»") { |n: Nat| n < 9 }.to_lean)
  end

  def test_rejects_what_it_cannot_translate
    assert_rejected("cannot translate `c`") { |a: A| a == c }
    assert_rejected("cannot translate `a & b`") { |a: A, b: A| a & b }
    assert_rejected("cannot translate `a if b`") { |a: A, b: A| a if b }
    assert_rejected("cannot translate `if a then b else end`") { |a: A, b: A| if a then b else end } # rubocop:disable Style/EmptyElse
    assert_rejected("cannot translate `x = a") do |a: A|
      x = a
      x == a
    end
    assert_rejected("cannot translate `a&.b`") { |a: A| a&.b }
    assert_rejected("cannot translate `|a: A; b|`") { |a: A; b| a == b }
    assert_rejected("cannot translate `|a|`") { |a| a == 1 }
    assert_rejected("a needs a Lean type") { |a:| a == 1 }
    assert_rejected("cannot read the block's source", &eval("proc { |a: A| a == 1 }", binding, "(eval)")) # rubocop:disable Style/EvalWithLocation
  end

  private

  def show(&) = RbLean.theorem(:t, &).conclusion

  def assert_rejected(message, &) = assert_includes(assert_raises(ArgumentError) { show(&) }.message, message)
end
