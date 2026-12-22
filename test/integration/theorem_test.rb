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

  private

  def assert_checks(lean, source) = assert_empty(lean.elaborate(source).errors)
end
