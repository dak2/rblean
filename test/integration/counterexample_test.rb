# frozen_string_literal: true

require_relative "../test_helper"

class CounterexampleIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  def setup
    skip "lean not found" unless lean_available?
  end

  def teardown
    assert_no_leftover_processes if lean_available?
  end

  SOURCE = <<~LEAN
    inductive Tree where
      | leaf
      | node (left : Tree) (value : Int) (right : Tree)
    def Tree.size : Tree → Nat
      | .leaf => 0
      | .node l _ r => l.size + 1 + r.size
    def Tree.sizeIs (t : Tree) (n : Nat) : Bool := t.size == n
    structure 𝕜 where
      keys : List (String × Float)
    instance : Lean.ToJson 𝕜 := ⟨fun k => Lean.Json.mkObj (k.keys.map fun (s, f) => (s, Lean.toJson f))⟩
    instance : Lean.FromJson 𝕜 :=
      ⟨fun j => do return ⟨← (← j.getObj?).toList.mapM fun (s, v) => return (s, ← Lean.fromJson? v)⟩⟩
    def 𝕜.sizeIs (k : 𝕜) (n : Nat) : Bool := k.keys.length == n
    def 𝕜.twoKeys (k : 𝕜) (h : k.keys.length = 2) (n : Nat) : Bool := n == 2
    def notBool (n : Nat) : Nat := n
    def isOne (n : Nat) : Bool := n == 1
    def doubles (n m : Nat) : Bool := m == 2 * n
    def lengthIs (xs : List Nat) (n : Nat) : Bool := xs.length == n
    structure Point where
      x : Nat
    structure Point3 extends Point where
      z : Nat
    def Point3.sumIs (p : Point3) (n : Nat) : Bool := p.x + p.z == n
    structure 𝓝 where
      n : Nat
      ok : n % 2 = 0
    instance : Lean.ToJson 𝓝 := ⟨fun x => Lean.toJson x.n⟩
    instance : Lean.FromJson 𝓝 :=
      ⟨fun j => do let n ← Lean.fromJson? j; if h : n % 2 = 0 then return ⟨n, h⟩ else throw "odd"⟩
    def 𝓝.halfIs (x : 𝓝) (n : Nat) : Bool := x.n / 2 == n
    structure 𝔽 (α : Type) [BEq α] where
      items : List α
    def 𝔽.countIs (f : 𝔽 String) (n : Nat) : Bool := f.items.length == n
    structure 𝔹 {α : Type} where
      x : α
    def 𝔹.is (b : @𝔹 Nat) (n : Nat) : Bool := b.x == n
  LEAN

  def test_bound_type
    RbLean.start(timeout: 60) do |l|
      size = ->(t) { t.respond_to?(:left) ? size.(t.left) + 1 + size.(t.right) : 0 }
      assert_nil l.counterexample("Tree.sizeIs", SOURCE) { |t| size.(t) }
      (tree,), result = l.counterexample("Tree.sizeIs", SOURCE) { |t| [size.(t), 1].min }
      tree_class = tree.class
      leaf = l.bind("Tree", SOURCE)::Leaf.new
      assert_includes [tree_class.new(left: leaf, value: 0, right: tree_class.new(left: leaf, value: 0, right: leaf)),
                       tree_class.new(left: tree_class.new(left: leaf, value: 0, right: leaf), value: 0, right: leaf)], tree
      assert_equal 1, result
    end
  end

  def test_type_with_its_own_json
    RbLean.start(timeout: 60) do |l|
      assert_nil l.counterexample("𝕜.sizeIs", SOURCE, &:size)
      (hash,), result = l.counterexample("𝕜.sizeIs", SOURCE, random: Random.new(1)) { |k| k.keys.uniq(&:size).size }
      assert_instance_of Hash, hash
      refute_equal hash.size, result
    end
  end

  def test_type_with_its_own_json_and_a_proof_field
    RbLean.start(timeout: 60) do |l|
      assert_equal "𝓝 has its own ToJson and FromJson, so its values pass as JSON",
                   assert_raises(RbLean::TermError) { l.bind("𝓝", SOURCE) }.message
      error = assert_raises(RbLean::TermError) { l.counterexample("𝓝.halfIs", SOURCE) { |n| n / 2 } }
      assert_equal "no values of 𝓝 can be generated", error.message
    end
  end

  def test_property_without_inputs
    RbLean.start(timeout: 60) do |l|
      assert_nil l.counterexample("isOne", SOURCE) { 1 }
      assert_equal [[], 2], l.counterexample("isOne", SOURCE) { 2 }
    end
  end

  def test_counterexample_that_cannot_shrink
    RbLean.start(timeout: 60) do |l|
      assert_equal [[0], 2], l.counterexample("doubles", SOURCE) { |n| n + 2 }
    end
  end

  def test_block_that_raises_while_shrinking
    RbLean.start(timeout: 60) do |l|
      calls = 0
      (n,), result = l.counterexample("doubles", SOURCE, count: 10) do |k|
        calls += 1
        raise "shrinking" if calls > 10

        k + 2
      end
      refute_equal 2 * n, result
    end
  end

  def test_block_that_changes_its_inputs
    RbLean.start(timeout: 60) do |l|
      (xs,), result = l.counterexample("lengthIs", SOURCE) { |ys| ys.clear.size }
      refute_empty xs
      assert_equal 0, result
    end
  end

  def test_block_that_returns_one_object_each_time
    source = <<~LEAN
      def single (n : Nat) (xs : List Nat) : Bool := xs == [n]
      def isEmpty (n : Nat) (xs : List Nat) : Bool := xs.isEmpty
      def empty (n : Nat) (xs : {xs : List Nat // xs.isEmpty}) : Bool := true
    LEAN
    RbLean.start(timeout: 60) do |l|
      buffer = []
      assert_nil l.counterexample("single", source) { |n| buffer.replace([n]) }
      (n,), result = l.counterexample("isEmpty", source) { |k| buffer.replace([k]) }
      assert_equal [n], result
      # Not a list, so the counterexample shows it as it was
      text = +""
      (n,), result = l.counterexample("empty", source) { |k| text.replace(k.to_s) }
      assert_equal n.to_s, result
    end
  end

  def test_block_that_raises
    source = "def ok (xs : List Nat) (s : String) (r : Nat) : Bool := true"
    RbLean.start(timeout: 60) do |l|
      e = assert_raises(KeyError) do
        l.counterexample("ok", source) do |xs, _|
          xs << 0
          raise KeyError.new("no key", key: 1, receiver: {})
        end
      end
      # As the block got them, without the added 0
      assert_match(/\Ano key \(for the arguments \[\d?\], ".?"\)\z/, e.message)
      assert_equal 1, e.key
      assert_match(/counterexample_test/, e.backtrace.first)
    end
  end

  def test_strings_in_the_source
    source = <<~'LEAN'
      def isAdmin (s : String) (r : Bool) : Bool := r == (s == "admin")
      def escape (s : String) : String := String.join (s.toList.map fun c => if c == '"' || c == '\\' then "\\" ++ c.toString else c.toString)
      def escapes (s r : String) : Bool := r == escape s
      def reverses (s r : String) : Bool := r == String.ofList s.toList.reverse
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_nil(l.counterexample("isAdmin", source) { |s| s == "admin" })
      assert_equal [["admin"], false], l.counterexample("isAdmin", source) { |_| false }
      refute_nil(l.counterexample("isAdmin", source) { |s| s.downcase == "admin" })
      assert_nil(l.counterexample("escapes", source) { |s| s.gsub(/["\\]/) { "\\#{it}" } })
      assert_equal [["\\"], "\\"], l.counterexample("escapes", source) { |s| s.gsub('"') { "\\\"" } }
      assert_equal [["ab"], "ab"], l.counterexample("reverses", source, &:itself)
    end
  end

  def test_structure_with_a_parent
    RbLean.start(timeout: 60) do |l|
      assert_nil l.counterexample("Point3.sumIs", SOURCE) { |p| p.x + p.z }
    end
  end

  def test_type_with_implicit_arguments
    RbLean.start(timeout: 60) do |l|
      assert_nil l.counterexample("𝔽.countIs", SOURCE) { |f| f.items.size }
      refute_nil l.counterexample("𝔽.countIs", SOURCE) { |f| f.items.uniq.size }
      assert_nil l.counterexample("𝔹.is", SOURCE, &:x)
    end
  end

  def test_type_with_value_parameters
    source = <<~LEAN
      structure 𝕜 (b : Bool) where
        value : Nat
      def same (k : 𝕜 true) (r : Nat) : Bool := r == k.value
      def below (n : Nat) (r : Fin 5) : Bool := r.val < 5
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_nil l.counterexample("same", source, &:value)
      refute_nil l.counterexample("same", source) { |k| k.value + 1 }
      assert_nil l.counterexample("below", source) { |n| n % 5 }
    end
  end

  def test_core_types_lean_has_no_json_for
    source = <<~LEAN
      def wraps (a : UInt8) (r : Nat) : Bool := r == (a + 1).toNat
      def upper (c : Char) (r : String) : Bool := r == c.toUpper.toString
      def total (v : Vector Int8 3) (r : Int) : Bool := r == (v.toList.map (·.toInt)).sum
      def sumIs (m : Std.HashMap (Nat × Bool) Nat) (n : Nat) : Bool := m.fold (fun a _ v => a + v) 0 == n
      def leftIs (s : Nat ⊕ String) (r : Bool) : Bool := r == s.isLeft
      def sizeIs (s : Std.HashSet String) (n : Nat) : Bool := s.size == n
      def okOr (e : Except String Nat) (r : Nat) : Bool := r == match e with | .ok n => n | .error s => s.length
      def same (e : Except String Nat) (r : Except String Nat) : Bool := toString r == toString e
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal [[255], 256], l.counterexample("wraps", source) { |a| a + 1 }
      assert_nil l.counterexample("upper", source, &:upcase)
      assert_nil l.counterexample("total", source, &:sum)
      assert_nil l.counterexample("sumIs", source) { |m| m.values.sum }
      (map,), result = l.counterexample("sumIs", source) { |m| m.keys.sum(&:first) }
      assert_instance_of Hash, map
      refute_equal map.values.sum, result
      assert_nil l.counterexample("leftIs", source) { |s| s[0] == :inl }
      assert_equal [[[:inr, ""]], true], l.counterexample("leftIs", source) { |s| s[0] == :inl || s[1].is_a?(String) }
      assert_nil l.counterexample("sizeIs", source, &:size)
      assert_equal [[Set[]], 1], l.counterexample("sizeIs", source) { |s| s.size + 1 }
      assert_nil(l.counterexample("okOr", source) { |e| e.is_a?(RbLean::ExceptError) ? e.value.size : e })
      assert_equal [[0], 1], l.counterexample("okOr", source) { |e| e.is_a?(RbLean::ExceptError) ? e.value.size : e + 1 }
      (error,), result = l.counterexample("okOr", source) { |e| e.is_a?(RbLean::ExceptError) ? 1 : e }
      assert_equal ["", 1], [error.value, result]
      # Not raised in the block: an ExceptError given to it passes back to Lean as the same `.error`.
      assert_nil l.counterexample("same", source) { it }
    end
  end

  def test_proof_argument
    RbLean.start(timeout: 60) do |l|
      source = <<~LEAN
        def nth (xs : List Nat) (i : Nat) (h : i < xs.length) (r : Nat) : Bool := xs[i] == r
        def ordered (i : Nat) (h : 0 < i) (j : Nat) (h₂ : j < i) (r : Nat) : Bool := r == i - j
        def never (n : Nat) (h : n < 0) (r : Nat) : Bool := r == n
      LEAN
      # Not called on an index out of range: Lean drops the cases where `i < xs.length` does not hold.
      assert_nil l.counterexample("nth", source) { |xs, i| xs.fetch(i) }
      assert_equal [[[0], 0], 1], l.counterexample("nth", source) { |xs, i| xs.fetch(i) + 1 }
      assert_nil l.counterexample("ordered", source) { |i, j| i - j }
      assert_equal [[2, 1], 0], l.counterexample("ordered", source) { |i, j| j.positive? ? 0 : i }
      # Not the generated 𝕜: two equal keys become one in its JSON, so Lean checks the value the block gets.
      assert_nil l.counterexample("𝕜.twoKeys", SOURCE) { |k| k.size == 2 ? 2 : raise("#{k} has #{k.size} keys") }
      assert_equal "no generated inputs satisfy n < 0",
                   assert_raises(RbLean::TermError) { l.counterexample("never", source) { 0 } }.message
    end
  end

  def test_subtype
    RbLean.start(timeout: 60) do |l|
      source = <<~LEAN
        def pred (n : {n : Nat // n > 0}) (m : Nat) : Bool := m + 1 == n.val
        def evens (xs : List {n : Nat // n % 2 = 0}) (m : Nat) : Bool := m % 2 == 0
        def positive (n : Nat) (m : {m : Nat // m > 0}) : Bool := m.val == n + 1
        def huge (n : {n : Nat // n > 1000}) (m : Nat) : Bool := m == n.val
        def never (n : {n : Nat // n < 0}) (m : Nat) : Bool := m == n.val
        structure 𝔾 where
          n : {n : Nat // n > 0}
          xs : List {x : Int // x < 0}
        def 𝔾.ok (g : 𝔾) (m : Int) : Bool := m == g.n.val + (g.xs.map (·.val)).sum
        inductive 𝕜 where
          | never (n : {n : Nat // n < 0})
        def 𝕜.ok (k : 𝕜) (m : Nat) : Bool := m > 0
        def wrap (n : Nat) (g : 𝔾) : Bool := g.n.val == n
      LEAN
      # Not called on 0: Lean drops the values outside the subtype.
      assert_nil l.counterexample("pred", source) { |n| n.positive? ? n - 1 : raise("got 0") }
      assert_equal [[2], 2], l.counterexample("pred", source) { |n| n == 1 ? 0 : n }
      assert_nil l.counterexample("evens", source, &:sum)
      # Not an error for a result outside the subtype: the block broke the property, so it is a counterexample.
      assert_equal [[0], 0], l.counterexample("positive", source) { |n| n }
      assert_equal [[1001], 0], l.counterexample("huge", source) { 0 }
      assert_equal "no generated inputs satisfy a subtype's condition",
                   assert_raises(RbLean::TermError) { l.counterexample("never", source) { 0 } }.message
      # Not called with 0 or a non-negative element: Lean drops the structures whose fields fail their condition.
      assert_nil(l.counterexample("𝔾.ok", source) { |g| g.n.positive? && g.xs.all?(&:negative?) ? g.n + g.xs.sum : raise("got #{g}") })
      g = l.bind("𝔾", source)
      assert_equal [[g.new(n: 1, xs: [-1])], 1], l.counterexample("𝔾.ok", source, &:n)
      assert_equal "no generated inputs satisfy a subtype's condition",
                   assert_raises(RbLean::TermError) { l.counterexample("𝕜.ok", source) { 1 } }.message
      # Not an error for a result whose field is outside the subtype: the block broke the property, so it is a counterexample.
      assert_equal [[0], g.new(n: 0, xs: [])], l.counterexample("wrap", source) { |n| g.new(n:, xs: []) }
    end
  end

  def test_not_a_property
    RbLean.start(timeout: 60) do |l|
      error = assert_raises(RbLean::TermError) { l.counterexample("notBool", SOURCE) { |n| n } }
      assert_equal "notBool is not a function that returns Bool", error.message
    end
  end
end
