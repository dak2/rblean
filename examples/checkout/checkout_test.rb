# frozen_string_literal: true

require "minitest/autorun"
require "rblean/theorem"
require_relative "checkout"

class CheckoutTest < Minitest::Test
  RULES = File.read("#{__dir__}/checkout.lean")

  def test_ruby_follows_the_rule
    RbLean.start do |lean|
      assert_nil lean.counterexample("totalIs", RULES) { |items, coupon| Checkout.total(items, coupon) }
    end
  end

  def test_a_coupon_never_costs_more
    theorem = RbLean.theorem(:coupon_never_costs_more, RULES) do |items: Nat, coupon: Nat|
      total(items, coupon) <= total(items, 0)
    end
    assert theorem.prove!
  end
end
