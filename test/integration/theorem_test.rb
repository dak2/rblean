# frozen_string_literal: true

require_relative "../test_helper"
require "rblean/theorem"

class TheoremIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  def setup
    skip "lean not found" unless lean_available?
  end

  def test_lean_checks_a_theorem
    double = "def double (n : Nat) : Nat := 2 * n"
    even = RbLean.theorem(:double_even) { |n: Nat| double(n) % 2 == 0 } # rubocop:disable Style/EvenOdd, Style/NumericPredicate
    RbLean.start do |lean|
      assert_checks(lean, RbLean.theorem(:map_length) { |xs: List[Nat], k: Nat| xs.map { |x| x + k }.length == xs.length })
      assert_checks(lean, RbLean.theorem(:sub_add) { |n: Nat, m: Nat| n - m + m == n }.where { m <= n })
      assert_checks(lean, RbLean.theorem(:first) { |xs: List[Nat]| xs[0] >= 0 }.where { xs.length > 0 }) # rubocop:disable Style/NumericPredicate, Style/ZeroLengthPredicate
      assert_checks(lean, "#{double}\n#{even}")
      assert_checks(lean, "#{double}\n#{RbLean.theorem(:t) { |n: Nat, m: Nat| double(n) == n + n && Nat.succ(m) != 0 }}")
      assert_checks(lean, "def Demo.next (n : Nat) := n + 1\n#{RbLean.theorem(:t) { |n: Nat| Demo.next(n) == n + 1 }}")
      assert_checks(lean, RbLean.theorem(:t) { |n: Nat, m: Nat| Nat.succ(n) == Nat.succ(m) }.where { n == m })
      assert_checks(lean, "#{double}\n#{even.by { simp [double] }}")
      refute_predicate lean.elaborate(RbLean.theorem(:sub_add) { |n: Nat, m: Nat| n - m + m == n }), :success?
      refute_predicate lean.elaborate(RbLean.theorem(:truncated) { |n: Nat| n == n + (1 - 2 + 1) }), :success?
    end
  end

  def test_prove
    axiom = "axiom double_even (n : Nat) : 2 * n % 2 = 0"
    even = RbLean.theorem(:even) { |n: Nat| 2 * n % 2 == 0 } # rubocop:disable Style/EvenOdd, Style/NumericPredicate
    RbLean.start do |lean|
      assert_equal [true, true], [lean.prove(even), lean.prove!(even)]

      assert_same false, lean.prove(even.by("sorry"))
      error = assert_raises(RbLean::ProofError) { lean.prove!(even.by("sorry")) }
      assert_equal ["even is proved only by assuming sorryAx", ["sorryAx"]], [error.message, error.axioms]
      error = assert_raises(RbLean::ProofError) { lean.prove!(even.by("exact double_even n"), axiom) }
      assert_equal ["double_even"], error.axioms

      # `open` also brings in Classical.em, and `namespace` makes the theorem Demo.em
      em = RbLean.theorem(:em) { |p: Prop| p || !p }.by("exact Classical.em p")
      ["open Classical", "namespace Demo", "theorem em : True := trivial\nnamespace Demo\nopen Classical"].each do |source|
        assert lean.prove(em, source), source
      end

      wrong = RbLean.theorem(:t) { |n: Nat| n == n + 1 }
      assert_same false, lean.prove(wrong)
      error = assert_raises(RbLean::ProofError) { lean.prove!(wrong) }
      assert_match(/\At is not proved: .*grind/, error.message)
      refute_empty error.errors
    end
  end

  def test_prove_raises_for_what_is_not_a_failed_proof
    double = RbLean.theorem(:t) { |n: Nat| double(n) == n + n }
    [false, true].each do |strict|
      RbLean.start(strict:) do |lean|
        assert_match(/double/, assert_raises(RbLean::TermError) { lean.prove(double) }.message)
        error = assert_raises(RbLean::SourceError) { lean.prove(double, 'def double (n : Nat) : Nat := n + "a"') }
        assert_equal 1, error.errors.first.line
        assert_raises(RbLean::SourceError) { lean.prove(double, "def double (n : Nat) : Nat :=") }
        assert_same false, lean.prove(double, "def double (n : Nat) : Nat := 3 * n")
        assert lean.prove(RbLean.theorem(:t) { |n: Nat, m: Nat| n == n }) # rubocop:disable Lint/UnusedBlockArgument, Lint/BinaryOperatorWithIdenticalOperands
        assert_equal "prove", assert_raises(RbLean::TimeoutError) { lean.prove(double, timeout: 0.0001) }.method_name
      end
    end
  end

  def test_counterexample
    sub_add = RbLean.theorem(:sub_add) { |n: Nat, m: Nat| n - m + m == n }
    RbLean.start do |lean|
      assert_equal({ n: 0, m: 1 }, lean.counterexample(sub_add))
      assert_nil lean.counterexample(sub_add.where { m <= n })
      assert_equal({ xs: [1] }, lean.counterexample(RbLean.theorem(:first) { |xs: List[Nat]| xs[0] == 0 }.where { xs.length > 0 })) # rubocop:disable Style/NumericPredicate, Style/ZeroLengthPredicate
      assert_equal({}, lean.counterexample(RbLean.theorem(:t) { 1 == 2 }))
      # The proof h has no value
      assert_equal({ n: 1, m: 0 }, lean.counterexample(RbLean.theorem(:t) { |n: Nat, h: "n > 0", m: Nat| m > n })) # rubocop:disable Lint/UnusedBlockArgument
      # `open` also brings in Classical.em
      assert_equal({ n: 1 }, lean.counterexample(RbLean.theorem(:em) { |n: Nat| n == 0 }, "open Classical")) # rubocop:disable Style/NumericPredicate

      source = "structure Account where\n  balance : Nat\ndef withdraw (a : Account) (n : Nat) : Account := ⟨a.balance - n⟩"
      kept = RbLean.theorem(:kept) { |a: Account, n: Nat| withdraw(a, n).balance + n == a.balance }
      found = lean.counterexample(kept, source)
      account = lean.bind("Account", source)
      assert_equal({ a: account.new(balance: 0), n: 1 }, found)
      assert_equal account.new(balance: 0), lean.bind("withdraw", source).(*found.values)
    end
  end

  def test_counterexample_lean_cannot_test
    RbLean.start do |lean|
      assert_raises(ArgumentError) { lean.counterexample(RbLean.theorem(:t) { |n: Nat| n == 0 }) { 1 } } # rubocop:disable Style/NumericPredicate
      even = RbLean.theorem(:even) { |n: Nat| Exists { |k| n == 2 * k } }
      assert_match(/Decidable/, assert_raises(RbLean::TermError) { lean.counterexample(even, "def one := 1\n") }.message)
      em = RbLean.theorem(:em) { |p: Prop| p || !p }
      assert_match(/argument p is a type/, assert_raises(RbLean::TermError) { lean.counterexample(em) }.message)
      double = RbLean.theorem(:t) { |n: Nat| double(n) == 2 * n }
      error = assert_raises(RbLean::SourceError) { lean.counterexample(double, 'def double (n : Nat) : Nat := n + "a"') }
      assert_equal 1, error.errors.first.line
      assert_equal "counterexample", assert_raises(RbLean::TimeoutError) { lean.counterexample(even, timeout: 0.001) }.method_name
    end
  end

  private

  def assert_checks(lean, source) = assert_empty(lean.elaborate(source).errors)
end
