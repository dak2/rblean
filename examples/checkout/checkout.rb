# frozen_string_literal: true

module Checkout
  def self.total(items, coupon)
    shipping = items >= 5000 ? 0 : 500
    [items - coupon, 0].max + shipping
  end
end
