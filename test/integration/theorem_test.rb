# frozen_string_literal: true

require_relative "../test_helper"
require_relative "../support/lake_project"
require "rbconfig"
require "tempfile"
require "rblean/theorem"

class TheoremIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  def setup
    skip "lean not found" unless lean_available?
  end

  DOUBLE = "def double (n : Nat) : Nat := 2 * n"

  def test_prove
    RbLean.start do
      assert_same true, RbLean.theorem(:map_length) { |xs: List[Nat], k: Nat| xs.map { |x| x + k }.length == xs.length }.prove
      sub_add = RbLean.theorem(:sub_add) { |n: Nat, m: Nat| n - m + m == n }
      assert_equal [false, true], [sub_add.prove, sub_add.where { m <= n }.prove]
      assert_predicate RbLean.theorem(:first) { |xs: List[Nat]| xs[0] >= 0 }.where { xs.length > 0 }, :prove # rubocop:disable Style/NumericPredicate, Style/ZeroLengthPredicate
      assert_predicate RbLean.theorem(:t) { |n: Nat, m: Nat| Nat.succ(n) == Nat.succ(m) }.where { n == m }, :prove
    end
  end

  def test_prove_with_a_source
    RbLean.start do
      even = RbLean.theorem(:double_even, DOUBLE) { |n: Nat| double(n) % 2 == 0 } # rubocop:disable Style/EvenOdd, Style/NumericPredicate
      assert_predicate even, :prove
      assert_predicate even.by { simp [double] }, :prove
      assert_predicate RbLean.theorem(:t, DOUBLE) { |n: Nat, m: Nat| double(n) == n + n && Nat.succ(m) != 0 }, :prove
      assert_predicate RbLean.theorem(:t, "def Demo.next (n : Nat) := n + 1") { |n: Nat| Demo.next(n) == n + 1 }, :prove

      # `open` also brings in Classical.em, and `namespace` makes the theorem Demo.em
      ["open Classical", "namespace Demo", "theorem em : True := trivial\nnamespace Demo\nopen Classical"].each do |source|
        assert_predicate RbLean.theorem(:em, source) { |p: Prop| p || !p }.by("exact Classical.em p"), :prove, source
      end
    end
  end

  def test_prove_by_induction
    source = <<~LEAN
      def sum : List Nat → Nat
        | [] => 0
        | x :: xs => x + sum xs
      def sumTo : Nat → Nat → Nat
        | 0, acc => acc
        | n + 1, acc => sumTo n (acc + n + 1)
      def fib : Nat → Nat
        | 0 => 0
        | 1 => 1
        | n + 2 => fib n + fib (n + 1)
      def len {α : Type} : List α → Nat
        | [] => 0
        | _ :: xs => 1 + len xs
    LEAN
    RbLean.start do
      assert_predicate RbLean.theorem(:t, source) { |ys: List[Nat], xs: List[Nat]| sum([*xs, *ys]) == sum(xs) + sum(ys) }, :prove
      # The accumulator changes in the recursive call
      assert_predicate RbLean.theorem(:t, source) { |n: Nat, a: Nat| 2 * sumTo(n, a) == (2 * a) + (n * (n + 1)) }, :prove
      # Two base cases
      assert_predicate RbLean.theorem(:t, source) { |n: Nat| fib(n) > 0 }.where { n > 0 }, :prove # rubocop:disable Style/NumericPredicate
      assert_predicate RbLean.theorem(:t, source) { |a: Type, xs: List[a], ys: List[a]| len([*xs, *ys]) == len(xs) + len(ys) }, :prove
      refute_predicate RbLean.theorem(:t, source) { |xs: List[Nat], ys: List[Nat]| sum([*xs, *ys]) == sum(xs) }, :prove
    end
  end

  # rubocop:disable-next Style/LambdaCall
  def test_prove_keeps_the_meaning_of_ruby
    low = 2
    high = 5
    call = RbLean.theorem(:t, "def Nat.call (n : Nat) := n + 1") { |n: Nat| n.call == n }
    difference = RbLean.theorem(:t) { low - high >= 0 }
    RbLean.start do
      assert_equal [false, false], [call.prove, difference.prove]
      assert_same false, RbLean.theorem(:t) { low - (low**2) >= 0 }.prove
      assert_same false, RbLean.theorem(:t) { |n: Nat| low - (n > 0 ? high : 0) >= 0 }.prove # rubocop:disable Style/NumericPredicate
      assert_predicate RbLean.theorem(:t) { |n: Int| n + (low - high) == n - 3 }, :prove
      # Not natural numbers
      assert_raises(RbLean::TermError) { RbLean.theorem(:t) { |n: Nat| n == n + (1 - 2 + 1) }.prove }
      assert_raises(RbLean::TermError) { RbLean.theorem(:t) { |xs: List[Nat]| xs.take(low - high) == [] }.prove }
    end
  end

  def test_prove_uses_the_functions_of_the_source_whatever_the_name
    source = "def reverse (xs : List Nat) : List Nat := []\ndef push (n : Nat) := n\ndef Stack.push (n : Nat) := n + 1"
    twice = RbLean.theorem("List.twice", source) { |xs: List[Nat]| reverse(reverse(xs)) == xs }
    same = RbLean.theorem(:Stack, source) { |n: Nat| push(n) == n }
    RbLean.start do
      assert_equal [false, { xs: [0] }], [twice.prove, twice.counterexample]
      assert_equal [true, nil], [same.prove, same.counterexample]
      # In an open namespace too, with a lemma and with another theorem of that name
      open = "namespace Demo\ntheorem List.zero : True := trivial"
      zero = RbLean.theorem("List.zero", open) { |n: Nat| 0 + n == n }
      assert_equal [true, false], [zero.prove, zero.by("sorry").prove]
      assert RbLean.theorem(:t, open) { |n: Nat| 0 + n == n }.prove(lemma: zero)
    end
  end

  def test_prove_looks_inside_methods_on_values
    source = <<~LEAN
      structure Account where
        balance : Nat
      def Account.deposit (a : Account) (n : Nat) : Account := { a with balance := a.balance + n }
      def Account.pay (a : Account) : List Nat → Account
        | [] => a
        | n :: ns => (a.deposit n).pay ns
    LEAN
    RbLean.start do
      assert_predicate RbLean.theorem(:deposit, source) { |a: Account, n: Nat| a.deposit(n).balance == a.balance + n }, :prove
      assert_predicate RbLean.theorem(:pay, source) { |a: Account, ns: List[Nat]| a.pay(ns).balance == a.balance + ns.sum }, :prove
      refute_predicate RbLean.theorem(:wrong, source) { |a: Account, n: Nat| a.deposit(n).balance == a.balance }, :prove
      # Induction without a function of the source
      assert_predicate RbLean.theorem(:sum) { |xs: List[Nat]| xs.map { |x| x + 1 }.sum == xs.sum + xs.length }, :prove
    end
  end

  def test_prove_rejects_a_hypothesis_the_source_adds
    RbLean.start do
      ["variable (h : False)\ninclude h", "class Bad where\n  p : False\nvariable [Bad]"].each do |source|
        theorem = RbLean.theorem(:t, source) { |n: Nat| n == n + 1 }
        error = assert_raises(RbLean::TermError) { theorem.prove }
        assert_match(/adds a hypothesis to every theorem: `(False|∀ \[Bad\])`/, error.message)
        assert_equal false, theorem.with(source: "section\n#{source}\nend").prove
      end
      # A variable that the theorem names
      assert_predicate RbLean.theorem(:t, "variable (a : Type)") { |xs: "List a"| xs.reverse.reverse == xs }, :prove
    end
  end

  def test_prove_with_a_lemma
    source = "def reverse : List Nat → List Nat\n  | [] => []\n  | x :: xs => reverse xs ++ [x]"
    joined = RbLean.theorem(:reverse_joined, source) { |xs: List[Nat], ys: List[Nat]| reverse([*xs, *ys]) == [*reverse(ys), *reverse(xs)] }
    twice = RbLean.theorem(:reverse_twice, source) { |xs: List[Nat]| reverse(reverse(xs)) == xs }
    thrice = RbLean.theorem(:reverse_thrice, source) { |xs: List[Nat]| reverse(reverse(reverse(xs))) == reverse(xs) }.by { simp [reverse_twice] }
    RbLean.start do
      assert_equal [false, true], [twice.prove, twice.prove(lemma: joined)]
      assert_equal [true, false], [thrice.prove(lemma: [joined, twice]), thrice.prove(lemma: [twice, joined])]
      # A lemma without a source, which grind refuses to take in its list
      assert twice.prove(lemma: [RbLean.theorem(:more) { |n: Nat| n + 1 > n }, joined])
    end
  end

  def test_prove_with_a_lemma_it_does_not_need
    source = "open List\ndef size : List Nat → Nat\n  | [] => 0\n  | _ :: xs => size xs + 1"
    joined = RbLean.theorem(:reverse_append, source) { |xs: List[Nat], ys: List[Nat]| size([*xs, *ys]) == size(xs) + size(ys) }
    # grind searches on and on with this one
    square = RbLean.theorem(:square) { |a: Nat, b: Nat| (a + b) * (a + b) == (a * a) + (2 * a * b) + (b * b) }
    RbLean.start do
      assert joined.prove(lemma: square, timeout: 30)
      # List.reverse_append is open too
      theorem = RbLean.theorem(:joined_twice, source) { |xs: List[Nat]| size([*xs, *xs]) == 2 * size(xs) }
      assert_equal [false, true], [theorem.prove, theorem.prove(lemma: joined)]
    end
  end

  def test_prove_with_a_lemma_that_is_not_proved
    source = "def double (n : Nat) := n + n"
    theorem = RbLean.theorem(:twofold, source) { |n: Nat| double(n) == 2 * n }
    # False, and so it would prove anything
    wrong = RbLean.theorem(:wrong, source) { |n: Nat| double(n) == n }
    RbLean.start do
      refute theorem.prove(lemma: wrong)
      assert_match(/\Awrong is false for n = /, assert_raises(RbLean::ProofError) { theorem.prove!(lemma: wrong) }.message)
      error = assert_raises(RbLean::ProofError) { theorem.prove!(lemma: wrong.by("sorry")) }
      assert_equal "wrong is proved only by assuming sorryAx", error.message
      # Two theorems of one name
      assert_match(/already/, assert_raises(RbLean::TermError) { theorem.prove(lemma: theorem) }.message)
    end
  end

  def test_prove_tells_the_reason
    axiom = "axiom double_even (n : Nat) : 2 * n % 2 = 0"
    RbLean.start do
      even = RbLean.theorem(:even, axiom) { |n: Nat| 2 * n % 2 == 0 } # rubocop:disable Style/EvenOdd, Style/NumericPredicate
      assert_same true, even.prove!
      assert_same false, even.by("sorry").prove
      error = assert_raises(RbLean::ProofError) { even.by("sorry").prove! }
      assert_equal ["even is proved only by assuming sorryAx", ["sorryAx"]], [error.message, error.axioms]
      assert_equal ["double_even"], assert_raises(RbLean::ProofError) { even.by("exact double_even n").prove! }.axioms

      error = assert_raises(RbLean::ProofError) { RbLean.theorem(:t) { |n: Nat, m: Nat| n + m < n }.prove! }
      assert_match(/\At is false for n = \d+, m = \d+\z/, error.message)
      assert_equal %i[n m], error.counterexample.keys
      refute_empty error.errors
      assert_equal "u is false", assert_raises(RbLean::ProofError) { RbLean.theorem(:u) { 1 == 2 }.prove! }.message
    end
  end

  def test_prove_tells_what_is_left_of_a_true_theorem
    source = "def reverse : List Nat → List Nat\n  | [] => []\n  | x :: xs => reverse xs ++ [x]"
    theorem = RbLean.theorem(:twice, source) { |xs: List[Nat]| reverse(reverse(xs)) == xs }
    message = ->(t) { assert_raises(RbLean::ProofError) { t.prove! }.message }
    RbLean.start do
      assert_match(/\Atwice is not proved: Lean cannot show this step.*⊢ reverse \(reverse \w+ \+\+ \[\w+\]\) = /m, message.(theorem))
      assert_match(/\Atwice is not proved: .*rfl/m, message.(theorem.by("rfl")))
      # No values to try for a proposition
      half = RbLean.theorem(:half) { |n: Nat| Exists { |k| n == 2 * k || n == (2 * k) + 1 } }
      assert_match(/default tactics are not enough/, message.(half))
    end
  end

  def test_prove_raises_for_what_is_not_a_failed_proof
    [false, true].each do |strict|
      RbLean.start(strict:) do
        twice = ->(source) { RbLean.theorem(:t, source) { |n: Nat| double(n) == n + n } }
        assert_match(/double/, assert_raises(RbLean::TermError) { twice.("").prove }.message)
        error = assert_raises(RbLean::SourceError) { twice.('def double (n : Nat) : Nat := n + "a"').prove }
        assert_equal 1, error.errors.first.line
        assert_raises(RbLean::SourceError) { twice.("def double (n : Nat) : Nat :=").prove }
        assert_same false, twice.("def double (n : Nat) : Nat := 3 * n").prove
        assert_predicate RbLean.theorem(:t) { |n: Nat, m: Nat| n == n }, :prove # rubocop:disable Lint/UnusedBlockArgument, Lint/BinaryOperatorWithIdenticalOperands
        assert_equal "prove", assert_raises(RbLean::TimeoutError) { twice.(DOUBLE).prove(timeout: 0.0001) }.method_name
      end
    end
  end

  def test_prove_raises_for_conditions_that_never_hold
    RbLean.start do
      source = "def succ (n : Nat) : Nat := n + 1"
      [RbLean.theorem(:t) { |n: Nat| n == 7 }.where { n > 10 && n < 5 },
       RbLean.theorem(:t) { |a: Nat, b: Nat| a == b }.where { a < b && b < a },
       RbLean.theorem(:t, source) { |n: Nat| n == 7 }.where { succ(n) < 1 }].each do |theorem|
        e = assert_raises(RbLean::TermError) { theorem.prove }
        assert_match(/\Ano values satisfy the conditions of t: /, e.message)
        assert_raises(RbLean::TermError) { theorem.prove! }
      end
      # `false` is how a theorem says so on purpose
      assert_predicate RbLean.theorem(:t) { |_n: Nat| false }.where { _n > 10 && _n < 5 }, :prove
      refute_predicate RbLean.theorem(:t) { |_n: Nat| false }.where { _n > 10 }, :prove
      assert_predicate RbLean.theorem(:t) { |n: Nat, m: Nat| n > m }.where { n > 10 && m < 5 }, :prove
    end
  end

  def test_prove_with_a_source_that_makes_any_condition_look_impossible
    RbLean.start do
      ["@[simp] theorem bad : False := sorry", "namespace 𝔻\nabbrev False : Prop := True"].each do |source|
        assert_predicate RbLean.theorem(:t, source) { |n: Nat| Nat.succ(n) == n + 1 }.where { n > 3 }.by("rfl"), :prove
      end
    end
  end

  def test_typed_block_parameters
    RbLean.start do
      assert_predicate RbLean.theorem(:t) { !Exists { |k| k + 2 == 1 } }, :prove
      assert_predicate RbLean.theorem(:t) { Exists { |k: Int| k + 2 == 1 } }.by("exact ⟨-1, rfl⟩"), :prove
      refute_predicate RbLean.theorem(:t) { !Exists { |k: Int| k + 2 == 1 } }, :prove
    end
  end

  def test_conditionals
    RbLean.start do
      clip = RbLean.theorem(:clip) { |n: Nat| (n > 10 ? 9 : n) <= 10 }
      assert_equal [true, nil], [clip.prove, clip.counterexample]
      # False only in the else branch
      theorem = RbLean.theorem(:t) { |n: Nat| (n == 0 ? 0 : 1) == 0 } # rubocop:disable Style/NumericPredicate
      assert_equal [false, { n: 1 }], [theorem.prove, theorem.counterexample]
      assert_predicate RbLean.theorem(:t) { |b: Bool, n: Nat| b ? n + 1 > n : n >= 0 }, :prove
      at = RbLean.theorem(:t) { |xs: List[Nat], i: Nat| (i < xs.length ? xs[i] : 0) >= 0 }
      assert_equal [true, nil], [at.prove, at.counterexample]
      # Ruby's truthiness is not Lean's
      assert_raises(RbLean::TermError) { RbLean.theorem(:t) { |n: Nat| (n ? 1 : 0) == 1 }.prove }
    end
  end

  def test_nil_and_splats
    RbLean.start do
      assert_predicate RbLean.theorem(:t) { |xs: List[Nat]| xs.head? == nil }.where { xs.length == 0 }, :prove # rubocop:disable Style/NilComparison, Style/NumericPredicate, Style/ZeroLengthPredicate
      assert_equal({ o: nil }, RbLean.theorem(:t) { |o: Option[Nat]| o != nil }.counterexample) # rubocop:disable Style/NonNilCheck
      assert_same false, RbLean.theorem(:t) { |none: Option[Nat]| none == nil }.prove # rubocop:disable Style/NilComparison
      assert_predicate RbLean.theorem(:t) { |xs: List[Nat], ys: List[Nat], x: Nat| [x, *xs, *ys].length == xs.length + ys.length + 1 }, :prove
      # Not one pair: [0] and [1] are a counterexample in either order.
      found = RbLean.theorem(:t) { |xs: List[Nat], ys: List[Nat]| [*xs, *ys] == [*ys, *xs] }.counterexample
      refute_equal found[:xs] + found[:ys], found[:ys] + found[:xs]
      assert_raises(RbLean::TermError) { RbLean.theorem(:t) { |s: String, t: String| [*s, *t] == [*s, *t] }.prove } # rubocop:disable Lint/BinaryOperatorWithIdenticalOperands
    end
  end

  def test_strings_keep_their_line_ends
    crlf = "\r\n"
    theorem = RbLean.theorem(:t) { crlf == "\n" }
    RbLean.start { assert_equal [false, {}], [theorem.prove, theorem.counterexample] }
  end

  OFFSET = -1

  def test_rejects_unknown_names
    RbLean.start do
      {
        "OFFSET" => RbLean.theorem(:t) { |n: Nat| n + OFFSET >= n },
        "Natt" => RbLean.theorem(:t) { |xs: List[Natt]| xs.reverse.reverse == xs },
        "limt" => RbLean.theorem(:t, "set_option autoImplicit true") { |n: Nat| limt(n) == n }
      }.each do |name, theorem|
        %i[prove counterexample].each do |method|
          assert_match(/Unknown identifier `#{name}`/, assert_raises(RbLean::TermError) { theorem.public_send(method) }.message)
        end
      end
      assert_predicate RbLean.theorem(:t) { |a: Type, xs: List[a]| xs.reverse.reverse == xs }, :prove
    end
  end

  def test_rejects_numbers_too_large_for_their_type
    RbLean.start do
      large = RbLean.theorem(:t) { |x: UInt8| x >= 256 }
      %i[prove prove! counterexample].each do |method|
        error = assert_raises(RbLean::TermError) { large.public_send(method) }
        assert_equal "256 does not fit in UInt8: Lean would take another number for it", error.message
      end
      {
        "3 does not fit in Fin 3" => RbLean.theorem(:t) { |i: Fin[3]| i < 3 },
        "-129 does not fit in Int8" => RbLean.theorem(:t) { |x: Int8| x >= -129 },
        "300 does not fit in Byte" => RbLean.theorem(:t, "abbrev Byte := UInt8") { |n: Nat, x: Byte| n > 300 }.where { x < 300 }, # rubocop:disable Lint/UnusedBlockArgument
        "256 does not fit in UInt8" => RbLean.theorem(:t, "set_option pp.explicit true") { |n: Nat| n.toUInt8 >= 256 },
        "257 does not fit in UInt8" => RbLean.theorem(:t, 'notation "big" => (257 : UInt8)') { |x: UInt8| x >= 257 },
        "4294967296 does not fit in UInt32" => RbLean.theorem(:t) { |c: Char| c.val >= 4_294_967_296 }
      }.each do |message, theorem|
        assert_match(/\A#{message}:/, assert_raises(RbLean::TermError) { theorem.prove }.message)
      end
      assert_predicate RbLean.theorem(:t) { |x: Int8, i: Fin[3]| x >= -128 && i <= 2 }, :prove
    end
  end

  def test_counterexample
    RbLean.start do |lean|
      sub_add = RbLean.theorem(:sub_add) { |n: Nat, m: Nat| n - m + m == n }
      assert_equal({ n: 0, m: 1 }, sub_add.counterexample)
      assert_nil sub_add.where { m <= n }.counterexample
      assert_equal({ xs: [1] }, RbLean.theorem(:first) { |xs: List[Nat]| xs[0] == 0 }.where { xs.length > 0 }.counterexample) # rubocop:disable Style/NumericPredicate, Style/ZeroLengthPredicate
      assert_equal({}, RbLean.theorem(:t) { 1 == 2 }.counterexample)
      # The proof h has no value
      assert_equal({ n: 1, m: 0 }, RbLean.theorem(:t) { |n: Nat, h: "n > 0", m: Nat| m > n }.counterexample) # rubocop:disable Lint/UnusedBlockArgument
      # `open` also brings in Classical.em
      assert_equal({ n: 1 }, RbLean.theorem(:em, "open Classical") { |n: Nat| n == 0 }.counterexample) # rubocop:disable Style/NumericPredicate

      source = "structure Account where\n  balance : Nat\ndef withdraw (a : Account) (n : Nat) : Account := ⟨a.balance - n⟩"
      found = RbLean.theorem(:kept, source) { |a: Account, n: Nat| withdraw(a, n).balance + n == a.balance }.counterexample
      account = lean.bind("Account", source)
      assert_equal({ a: account.new(balance: 0), n: 1 }, found)
      assert_equal account.new(balance: 0), lean.bind("withdraw", source).(*found.values)
    end
  end

  def test_counterexample_names_the_variables_of_the_source
    RbLean.start do
      theorem = RbLean.theorem(:t, "variable (N : Nat)") { |xs: List[Nat]| xs.length <= N }
      assert_equal({ N: 0, xs: [0] }, theorem.counterexample)
      assert_equal({ N: 1, xs: [0, 0] }, theorem.where { N > 0 }.counterexample) # rubocop:disable Style/NumericPredicate
      assert_equal "t is false for N = 0, xs = [0]", assert_raises(RbLean::ProofError) { theorem.prove! }.message
    end
  end

  def test_counterexample_next_to_the_numbers_in_the_theorem_and_its_source
    RbLean.start do
      free = RbLean.theorem(:t, "def free (total : Nat) : Bool := total >= 5000") { |total: Nat| free(total) == (total > 5000) }
      assert_equal({ total: 5000 }, free.counterexample)
      assert_equal({ n: 5100 }, RbLean.theorem(:t) { |n: Nat| n < 5100 }.where { n >= 4990 }.counterexample)
      assert_equal({ x: 200 }, RbLean.theorem(:t) { |x: UInt8| x != 200 }.counterexample)
    end
  end

  # rubocop:disable-next Naming/AsciiIdentifiers, Naming/VariableName
  def test_names_that_lean_cannot_read_without_quotes
    source = <<~LEAN
      def «二倍» : Nat → Nat
        | 0 => 0
        | n + 1 => «二倍» n + 2
    LEAN
    RbLean.start do
      double = RbLean.theorem(:二倍の定理, source) { |年齢: Nat, from: Nat| 二倍(年齢) + from == from + (2 * 年齢) }
      assert_predicate double, :prove
      small = RbLean.theorem(:"数.小さい", source) { |年齢: Nat, at: Nat| 二倍(年齢) < 7 || at > 2 }
      assert_equal "数.小さい is false for 年齢 = 4, at = 0", assert_raises(RbLean::ProofError) { small.prove! }.message
      assert RbLean.theorem(:t, source) { |at: Nat| 二倍(at) == 2 * at }.prove(lemma: double)
    end
  end

  def test_counterexample_when_lean_cannot_compute_large_values
    fib = <<~LEAN
      def fib : Nat → Nat
        | 0 => 0
        | 1 => 1
        | n + 2 => fib n + fib (n + 1)
    LEAN
    RbLean.start do
      assert_nil RbLean.theorem(:t, fib) { |n: Nat| fib(n) != 1000 }.counterexample
      assert_equal({ n: 7 }, RbLean.theorem(:t, fib) { |n: Nat| fib(n) < 13 }.counterexample)
    end
  end

  def test_counterexample_lean_cannot_test
    RbLean.start do
      even = RbLean.theorem(:even, "def one := 1\n") { |n: Nat| Exists { |k| n == 2 * k } }
      assert_match(/Decidable/, assert_raises(RbLean::TermError) { even.counterexample }.message)
      em = RbLean.theorem(:em) { |p: Prop| p || !p }
      assert_match(/argument p is a type/, assert_raises(RbLean::TermError) { em.counterexample }.message)
      double = RbLean.theorem(:t, 'def double (n : Nat) : Nat := n + "a"') { |n: Nat| double(n) == 2 * n }
      assert_equal 1, assert_raises(RbLean::SourceError) { double.counterexample }.errors.first.line
      missing = RbLean.theorem(:t, "import Missing") { |x: UInt8| x >= 1 }
      assert_equal 1, assert_raises(RbLean::SourceError) { missing.counterexample }.errors.first.line
      assert_equal "counterexample", assert_raises(RbLean::TimeoutError) { even.counterexample(timeout: 0.001) }.method_name
    end
  end

  # Not in this process: the Lean that theorems share lives until Ruby exits, and other tests check that none is left.
  def test_shares_one_lean_outside_a_block
    script = <<~RUBY
      require "rblean/theorem"
      servers = -> { `ps -A -o ppid=,args=`.lines.count { it.to_i == Process.pid && it.include?("--server") } }
      theorem = RbLean.theorem(:t) { |n: Nat| n + 0 == n }
      p servers.()
      p 4.times.map { Thread.new { theorem.prove } }.map(&:value), servers.()
      p RbLean.start { [theorem.prove, servers.()] }, servers.()
      Process.wait(fork { exit!(theorem.prove ? 0 : 1) })
      p $?.success?, theorem.prove
    RUBY
    out, = Tempfile.create(["theorem", ".rb"]) do |f|
      f.write(script)
      f.close
      Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../../lib", __dir__), f.path)
    end
    assert_equal ["0", "[true, true, true, true]", "1", "[true, 2]", "1", "true", "true"], out.lines(chomp: true)
  end

  def test_uses_the_server_of_the_block
    imported = RbLean.theorem(:t, "import Demo") { 1 + 1 == 2 }.by("exact two")
    RbLean.start(project: LakeProject.path) do
      assert_equal [true, true], [imported.prove, Thread.new { imported.prove }.value]
    end
  end

  def test_with_server
    lean = RbLean.start(project: LakeProject.path)
    imported = RbLean.theorem(:t, "import Demo") { 1 + 1 == 2 }.by("exact two")
    RbLean.start do
      assert_same true, RbLean.with_server(lean) { imported.prove }
      # The outer server, which has no Demo, is back
      assert_raises(RbLean::SourceError) { imported.prove }
    end
    assert_predicate lean.elaborate("import Demo"), :success?
  ensure
    lean&.close
  end
end
