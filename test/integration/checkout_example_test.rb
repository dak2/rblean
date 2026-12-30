# frozen_string_literal: true

require_relative "../test_helper"
require "rblean/theorem"

# The results that examples/checkout/README.md shows for the versions with bugs.
class CheckoutExampleTest < Minitest::Test
  include RbLeanTestHelper

  RULES = File.read(File.expand_path("../../examples/checkout/checkout.lean", __dir__))

  def setup
    skip "lean not found" unless lean_available?
  end

  def test_finds_both_bugs
    shipping = ->(paid) { paid >= 5000 ? 0 : 500 }
    RbLean.start do |lean|
      first = lean.counterexample("totalIs", RULES, random: Random.new(1)) { |items, coupon| (items - coupon) + shipping.(items - coupon) }
      assert_equal [[0, 1], 499], first
      second = lean.counterexample("totalIs", RULES, random: Random.new(1)) { |items, coupon| [items - coupon, 0].max.then { it + shipping.(it) } }
      assert_equal [[5000, 1], 5499], second
    end
  end

  def test_finds_a_wrong_rule
    wrong = RULES.sub("if items ≥", "if items - coupon ≥")
    RbLean.start do
      theorem = RbLean.theorem(:coupon_never_costs_more, wrong) { |items: Nat, coupon: Nat| total(items, coupon) <= total(items, 0) }
      # Not prove!: it takes no seed.
      assert_equal({ items: 5000, coupon: 1 }, theorem.counterexample(random: Random.new(1)))
    end
  end
end
