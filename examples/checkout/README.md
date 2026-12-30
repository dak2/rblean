# Checkout: find a bug, fix it, prove the rule

A shop takes a coupon off the price of the items and adds 500 for shipping, which is free from 5000. This example tests the Ruby code against that rule written in Lean, then proves something about the rule itself. It needs RbLean 0.16 or later.

## 1. Write the rule in Lean

[`checkout.lean`](checkout.lean):

```lean
def total (items coupon : Nat) : Nat :=
  let shipping := if items ≥ 5000 then 0 else 500
  (items - coupon) + shipping

def totalIs (items coupon : Nat) (result : Int) : Bool :=
  result == total items coupon
```

`Nat` has no negative numbers, so `items - coupon` stops at 0. `totalIs` says whether a result from Ruby is right.

## 2. Find the bugs

The first version of the Ruby code:

```ruby
def self.total(items, coupon)
  paid = items - coupon
  paid + (paid >= 5000 ? 0 : 500)
end
```

Ask for values where it breaks the rule:

```ruby
lean.counterexample("totalIs", RULES) { |items, coupon| Checkout.total(items, coupon) }
# => [[0, 1], 499]
```

For items of 0 and a coupon of 1, it returns 499: the coupon also paid for shipping. Stop at 0, and ask again:

```ruby
paid = [items - coupon, 0].max
# => [[5000, 1], 5499]
```

Now a coupon of 1 makes an order of 5000 cost 5499, because it lost the free shipping. [`checkout.rb`](checkout.rb) decides the shipping before the coupon, and the answer is `nil`: no counterexample.

## 3. Prove the rule

`counterexample` tries many values, not all. And the rule could be wrong too: if `checkout.lean` had the second bug, Ruby and Lean would agree on it. So prove what the shop wants, for every price and coupon:

```ruby
theorem = RbLean.theorem(:coupon_never_costs_more, RULES) do |items: Nat, coupon: Nat|
  total(items, coupon) <= total(items, 0)
end
theorem.prove!  # => true
```

With `if items - coupon ≥ 5000` in the rule, it says why not:

```
coupon_never_costs_more is false for items = 5000, coupon = 1
```

The proof is about the Lean rule. The test in step 2 is what ties the Ruby code to it.

## 4. Keep both in CI

[`checkout_test.rb`](checkout_test.rb) has both as minitest tests:

```sh
ruby checkout_test.rb
```

On GitHub Actions, install Lean first:

```yaml
jobs:
  test:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: ruby/setup-ruby@v1
        with:
          ruby-version: "4.0"
          bundler-cache: true # with rblean and minitest in the Gemfile
      - name: Install Lean
        run: |
          curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain stable
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
      - run: bundle exec ruby checkout_test.rb
```
