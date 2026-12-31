# frozen_string_literal: true

require_relative "../test_helper"

class AxiomsIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  def setup
    skip "lean not found" unless lean_available?
  end

  def teardown
    assert_no_leftover_processes if lean_available?
  end

  def test_axioms
    RbLean.start(timeout: 60) do |l|
      assert_equal [], l.axioms("𝕜", "theorem 𝕜 : True := trivial")
      assert_equal %w[propext Classical.choice Quot.sound],
                   l.axioms(:lem, "open Classical\ntheorem lem (p : Prop) : p ∨ ¬p := em p\n")
      assert_equal ["sorryAx"], l.axioms("𝓝", "theorem 𝓝 : 1 = 2 := sorry")
    end
  end

  def test_declaration_axioms
    source = <<~LEAN
      namespace 𝕜
      structure P where
        x : Nat
      def f : Nat → Nat
        | 0 => 1
        | n + 1 => f n
      theorem lem (p : Prop) : p ∨ ¬p := Classical.em p
      private theorem 𝓝 : 1 = 2 := sorry
      macro "mk" : command => `(theorem byMacro : 1 = 2 := sorry)
      mk
      mk
      example : 1 = 2 := sorry
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal({
                     "𝕜.P" => [], "𝕜.P.mk" => [], "𝕜.P.x" => [], "𝕜.f" => [],
                     "𝕜.lem" => %w[propext Classical.choice Quot.sound], "𝕜.𝓝" => ["sorryAx"],
                     "𝕜.commandMk" => [], "𝕜.byMacro" => ["sorryAx"], "example" => ["sorryAx"]
                   }, l.declaration_axioms(source))
      assert_equal({}, l.declaration_axioms(""))
      assert_equal({ "𝕜" => ["sorryAx"], "example" => [] }, l.declaration_axioms("example : True := trivial\ntheorem 𝕜 : 1 = 2 := sorry"))
      assert_equal({ "example" => ["sorryAx"] }, l.declaration_axioms("@[simp] example : 1 = 2 := by\n  sorry"))
      assert_equal({ "𝕜" => ["sorryAx"], "example" => ["sorryAx"] },
                   l.declaration_axioms("import Lean.Data.Json\ntheorem 𝕜 : 1 = 2 := sorry\nexample : 1 = 2 := sorry"))
    end
  end

  def test_declaration_axioms_of_examples
    axiom = "axiom bad : 1 = 2\n"
    RbLean.start(timeout: 60) do |l|
      {
        "example : 1 = 2 := bad" => ["bad"],
        "example : 1 = 1 := rfl\nexample : 1 = 2 := bad" => ["bad"],
        "mutual\nexample : 1 = 2 := bad\nend" => ["bad"],
        "namespace 𝕜\nset_option maxRecDepth 1000 in\n@[simp] example : 1 = 2 := bad" => ["bad"],
        "#guard_msgs(drop all) in\nexample : 1 = 2 := by decide" => ["sorryAx"],
        "example (p : Prop) : p ∨ ¬p := Classical.em p" => %w[propext Classical.choice Quot.sound]
      }.each { |source, axioms| assert_equal axioms, l.declaration_axioms(axiom + source)["example"], source }
      native = l.declaration_axioms("example : 10 < 20 := by native_decide")["example"]
      assert_equal 1, native.size
      assert_includes native.first, "native_decide"
    end
  end

  def test_declarations
    source = <<~LEAN
      def two := 2
      theorem 𝕜 : two = 2 := rfl
      def p : 1 = 1 := rfl
      example : Nat := 1
      example : 1 = 2 := sorry
      example (p : Prop) (h : p) : p := h
    LEAN
    RbLean.start(timeout: 60) do |l|
      expected = [["two", [], false], ["𝕜", [], true], ["p", [], true],
                  ["example", [], false], ["example", ["sorryAx"], true], ["example", [], true]]
      assert_equal(expected, l.declarations(source).map { |d| [d.name, d.axioms, d.proof?] })
      assert_equal(expected, l.document("Decls.lean").declarations(source).map { |d| [d.name, d.axioms, d.proof?] })
      assert_equal [], l.declarations("-- nothing")
    end
  end

  def test_declarations_keep_the_order_of_examples
    source = (1..12).map { |i| i.even? ? "example : 1 = 1 := rfl\n" : "example : Nat := 1\n" }.join
    RbLean.start(timeout: 60) do |l|
      assert_equal (1..12).map(&:even?), l.declarations(source).map(&:proof?)
    end
  end

  def test_vacuous_declarations
    source = <<~LEAN
      def even (n : Nat) : Bool := n % 2 = 0
      theorem numbers (n : Nat) (h : n > 5) (h' : n < 3) : n = 100 := by omega
      theorem conjunction : ∀ n : Nat, n > 5 ∧ n < 3 → n ≠ 7 := by omega
      theorem not (n : Nat) (h : n > 5) (h' : n < 3) : ¬n = 7 := by omega
      theorem definition (n : Nat) (h : even n = true) (h' : even n = false) : n = 3 := by simp_all
      theorem typo (n : Nat) (h : n > 5) (h' : n < 3) : n = 100 := sorry
      example (n : Nat) (h : n > 5) (h' : n < 3) : n = 100 := by omega
      theorem possible (n : Nat) (h : n > 5) : n > 1 := by omega
      theorem onPurpose (n : Nat) (h : n > 5) (h' : n < 3) : False := by omega
      theorem noHypotheses : 1 + 1 = 2 := rfl
      def notProof (n : Nat) (_ : n > 5) (_ : n < 3) : Nat := n
      @[simp] theorem bad : False := sorry
      theorem possibleAfterBad (n : Nat) (h : n > 5) : n > 1 := by omega
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal %w[numbers conjunction not definition typo example], l.declarations(source).select(&:vacuous?).map(&:name)
    end
  end

  def test_declaration_axioms_under_strict
    RbLean.start(strict: true, timeout: 60) do |l|
      assert_equal({ "𝕜" => ["sorryAx"], "example" => ["sorryAx"] },
                   l.declaration_axioms("theorem 𝕜 : 1 = 2 := sorry\nexample : 1 = 2 := sorry"))
      refute l.elaborate("theorem 𝕜 : 1 = 2 := sorry").success?
    end
  end

  def test_declaration_axioms_of_broken_source
    RbLean.start(timeout: 60) do |l|
      err = assert_raises(RbLean::SourceError) { l.declaration_axioms("theorem 𝕜 : 1 = 1 := by\n  exact (rfl") }
      assert_equal([[3, 0]], err.errors.map { |m| [m.line, m.column] })
      refute_includes err.message, "namespace"

      err = assert_raises(RbLean::SourceError) { l.declaration_axioms("theorem 𝕜 : True := trivial\n/- open") }
      assert_equal "3:0: unterminated comment", err.message

      err = assert_raises(RbLean::SourceError) { l.declaration_axioms("import Nope\n") }
      assert_equal [1, 0], [err.errors.first.line, err.errors.first.column]

      err = assert_raises(RbLean::SourceError) { l.declaration_axioms("theorem 𝕜 : 1 := 1\ntheorem 𝓝 : 2 := 2") }
      assert_equal [1, 2], err.errors.map(&:line)

      err = assert_raises(RbLean::SourceError) { l.declaration_axioms("import Lean.Data.Json\ntheorem 𝕜 : 1 := 1") }
      assert_equal([[2, 12]], err.errors.map { |m| [m.line, m.column] })
    end
  end

  def test_list_that_lean_wraps
    long = Array.new(3) { |i| "axiom_#{i}_#{"x" * 50}" }
    source = long.map { |a| "axiom #{a} : True\n" }.join +
             "theorem t : True ∧ True ∧ True := ⟨#{long.join(", ")}⟩\n"
    RbLean.start(timeout: 60) do |l|
      assert_equal long.sort, l.axioms("t", source).sort
    end
  end

  def test_ambiguous_name
    RbLean.start(timeout: 60) do |l|
      source = "open Classical\ntheorem em (p : Prop) : p ∨ ¬p := Classical.em p\n"
      err = assert_raises(RbLean::TermError) { l.axioms("em", source) }
      assert_includes err.message, "2 results"
      assert_equal %w[propext Classical.choice Quot.sound], l.axioms("_root_.em", source)
    end
  end

  def test_timeout
    RbLean.start(timeout: 60) do |l|
      slow = "#eval IO.sleep 5000\ntheorem 𝕜 : True := trivial"
      assert_equal "axioms", assert_raises(RbLean::TimeoutError) { l.axioms("𝕜", slow, timeout: 0.5) }.method_name
      assert_equal "declaration_axioms",
                   assert_raises(RbLean::TimeoutError) { l.declaration_axioms(slow, timeout: 0.5) }.method_name
    end
  end

  def test_unknown_name
    RbLean.start(timeout: 60) do |l|
      err = assert_raises(RbLean::TermError) { l.axioms("nope", "") }
      assert_includes err.message, "nope"
    end
  end
end
