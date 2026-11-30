# frozen_string_literal: true

require_relative "../test_helper"
require_relative "../support/real_lean"
require_relative "../support/fake_lean"

class AxiomsIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  def setup
    skip "lean not found" unless RealLean.available?
  end

  def teardown
    assert_no_leftover_processes if RealLean.available?
  end

  def test_axioms
    RbLean.open(timeout: 60) do |l|
      assert_equal [], l.axioms("𝕜", "theorem 𝕜 : True := trivial")
      assert_equal %w[propext Classical.choice Quot.sound],
                   l.axioms(:lem, "open Classical\ntheorem lem (p : Prop) : p ∨ ¬p := em p\n")
      assert_equal ["sorryAx"], l.axioms("𝓝", "theorem 𝓝 : 1 = 2 := sorry")
    end
  end

  def test_list_that_lean_wraps
    long = Array.new(3) { |i| "axiom_#{i}_#{"x" * 50}" }
    source = long.map { |a| "axiom #{a} : True\n" }.join +
             "theorem t : True ∧ True ∧ True := ⟨#{long.join(", ")}⟩\n"
    RbLean.open(timeout: 60) do |l|
      assert_equal long.sort, l.axioms("t", source).sort
    end
  end

  def test_ambiguous_name
    RbLean.open(timeout: 60) do |l|
      source = "open Classical\ntheorem em (p : Prop) : p ∨ ¬p := Classical.em p\n"
      err = assert_raises(ArgumentError) { l.axioms("em", source) }
      assert_includes err.message, "2 results"
      assert_equal %w[propext Classical.choice Quot.sound], l.axioms("_root_.em", source)
    end
  end

  def test_unknown_name
    RbLean.open(timeout: 60) do |l|
      err = assert_raises(ArgumentError) { l.axioms("nope", "") }
      assert_includes err.message, "nope"
    end
  end
end
