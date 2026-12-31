# frozen_string_literal: true

require_relative "../test_helper"

class BindIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  def setup
    skip "lean not found" unless lean_available?
  end

  def teardown
    assert_no_leftover_processes if lean_available?
  end

  TYPES = <<~LEAN
    namespace 𝕜
    inductive Kind where | cls | mod
    structure Base where
      id : Nat
    structure Named extends Base where
      label? : Option String
      kind : Kind
    inductive Ty where
      | top
      | name (n : String) (k : Kind)
      | proc : List Ty → Option Named → Ty
    def flip : Ty → Ty
      | .proc ps (some n) => .proc ps.reverse (some { n with label? := some "𝓝" })
      | t => t
    end 𝕜
  LEAN

  def test_function
    source = <<~LEAN
      def 𝕜 (s : String) (n : Nat) : List String := List.replicate n s
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal 6, l.bind("Nat.gcd", "").(12, 18)
      assert_equal ["𝓝\"\\\n", "𝓝\"\\\n"], l.bind("𝕜", source).("𝓝\"\\\n", 2)
    end
  end

  def test_float
    source = <<~LEAN
      def 𝕜 (xs : List Float) : List Float := xs.map (· / 3)
    LEAN
    RbLean.start(timeout: 60) do |l|
      xs = [0.1, 1e-7, 3.0, -5e-324, Float::INFINITY, -Float::INFINITY]
      assert_equal(xs.map { [it / 3, Float] }, l.bind("𝕜", source).(xs).map { [it, it.class] })
      assert_predicate l.bind("𝕜", source).([Float::NAN]).first, :nan?
    end
  end

  def test_types
    RbLean.start(timeout: 60) do |l|
      ty = l.bind("𝕜.Ty", TYPES)
      kind = l.bind("𝕜.Kind", TYPES)
      named = l.bind("𝕜.Named", TYPES)
      flip = l.bind("𝕜.flip", TYPES)
      a = ty::Name.new(n: "a", k: kind::Cls.new)
      t = ty::Proc.new([a, ty::Top.new], named.new(id: 1, label: nil, kind: kind::Mod.new))
      expected = ty::Proc.new([ty::Top.new, a], named.new(id: 1, label: "𝓝", kind: kind::Mod.new))
      assert_equal expected, flip.(t)
      assert_equal %i[Cls Mod], kind.constants.sort
    end
  end

  def test_values_print_with_lean_names
    RbLean.start(timeout: 60) do |l|
      ty = l.bind("𝕜.Ty", TYPES)
      kind = l.bind("𝕜.Kind", TYPES)
      assert_equal '#<data 𝕜.Ty.name n="a", k=#<data 𝕜.Kind.cls>>', ty::Name.new(n: "a", k: kind::Cls.new).inspect
      named = l.bind("𝕜.Named", TYPES)
      assert_equal "#<data 𝕜.Named.mk id=1, label=nil, kind=#<data 𝕜.Kind.mod>>", named.new(id: 1, label: nil, kind: kind::Mod.new).inspect
    end
  end

  def test_returned_value_alone_survives_gc
    RbLean.start(timeout: 60) do |l|
      # Not bound on this thread: a stale reference on its stack would keep the bindings alive.
      top = Thread.new { l.bind("𝕜.flip", TYPES).(l.bind("𝕜.Ty", TYPES)::Top.new) }.value
      3.times { GC.start(full_mark: true, immediate_sweep: true) }
      assert_equal top, l.bind("𝕜.flip", TYPES).(top)
    end
  end

  def test_sources_no_longer_bound_are_dropped
    RbLean.start(timeout: 60) do |l|
      Thread.new { 3.times { |i| l.bind("Nat.gcd", "-- #{i}") } }.join
      3.times { GC.start(full_mark: true, immediate_sweep: true) }
      assert_equal 0, l.instance_variable_get(:@bindings).size
    end
  end

  def test_types_with_their_own_instances
    source = <<~LEAN
      inductive Kind where | cls | «end»
        deriving Lean.ToJson, Lean.FromJson
      structure Tag where
        «end» : Nat
      instance : Lean.ToJson Tag := ⟨fun _ => "𝕜"⟩
      structure Node where
        kind : Kind
        tag : Tag
      def tags (n : Node) : List Tag := [n.tag]
    LEAN
    RbLean.start(timeout: 60) do |l|
      tags = l.bind("tags", source)
      node = l.bind("Node", source)
      tag = l.bind("Tag", source)
      assert_equal [tag.new(end: 1)], tags.(node.new(kind: "end", tag: tag.new(end: 1)))
      error = assert_raises(RbLean::TermError) { l.bind("Kind", source) }
      assert_equal "Kind has its own ToJson and FromJson, so its values pass as JSON", error.message
    end
  end

  def test_type_whose_json_is_a_hash
    source = <<~LEAN
      open Lean in
      structure Settings where
        entries : List (String × Nat)
      instance : Lean.ToJson Settings := ⟨fun s => Lean.Json.mkObj (s.entries.map fun (k, v) => (k, Lean.toJson v))⟩
      instance : Lean.FromJson Settings :=
        ⟨fun j => do return ⟨← (← j.getObj?).toList.mapM fun (k, v) => return (k, ← Lean.fromJson? v)⟩⟩
      def Settings.merge (a b : Settings) : Settings := ⟨b.entries ++ a.entries.filter (fun (k, _) => !b.entries.any (·.1 == k))⟩
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal({ "𝕜" => 1, "𝓝" => 3 }, l.bind("Settings.merge", source).({ "𝕜" => 1, "𝓝" => 2 }, { "𝓝" => 3 }))
    end
  end

  def test_deep_value
    source = <<~LEAN
      inductive ℕ' where | zero | succ (n : ℕ')
      def ℕ'.lift : ℕ' → ℕ' := .succ
    LEAN
    with_max_nesting(5) do
      RbLean.start(timeout: 60) do |l|
        n = l.bind("ℕ'", source)
        lift = l.bind("ℕ'.lift", source)
        one = n::Succ.new(n::Zero.new)
        assert_equal n::Succ.new(one), lift.(one)
        assert_raises(JSON::NestingError) { lift.(n::Succ.new(one)) }
        assert_raises(JSON::NestingError) { lift.(n::Succ.new(n::Succ.new(one))) }
      end
    end
  end

  def test_triple
    source = <<~LEAN
      inductive Kind where | cls | mod
      def rotate : Nat × String × Kind → Kind × Nat × String
        | (n, s, k) => (k, n, s)
    LEAN
    RbLean.start(timeout: 60) do |l|
      kind = l.bind("Kind", source)
      rotate = l.bind("rotate", source)
      assert_equal [kind::Mod.new, 1, "𝓝"], rotate.([1, "𝓝", kind::Mod.new])
      assert_equal [kind::Mod.new, 1, "𝓝"], rotate.([1, ["𝓝", kind::Mod.new]])
    end
  end

  def test_abbrev
    source = <<~LEAN
      inductive Kind where | cls | mod
      abbrev Pair := Kind × Nat
      def swap : Pair → Nat × Kind
        | (k, n) => (n, k)
      def pair (n : Nat) : Pair := (.mod, n)
    LEAN
    RbLean.start(timeout: 60) do |l|
      kind = l.bind("Kind", source)
      assert_equal [1, kind::Cls.new], l.bind("swap", source).([kind::Cls.new, 1])
      assert_equal [kind::Mod.new, 1], l.bind("pair", source).(1)
    end
  end

  def test_core_type
    RbLean.start(timeout: 60) do |l|
      err = assert_raises(RbLean::TermError) { l.bind("Nat", "") }
      assert_includes err.message, "core"
      assert_equal 6, l.bind("Nat.gcd", "").(12, 18)
    end
  end

  def test_type_with_parameters
    source = <<~LEAN
      inductive Kind where | cls | mod
      structure Box (α : Type u) where
        x : α
      structure Pair (α β : Type) extends Box α where
        y : β
      inductive Tree (α : Type) where
        | leaf
        | node (l : Tree α) (v : α) (r : Tree α)
      def swap (p : Pair Nat String) : Pair String Nat := { x := p.y, y := p.x }
      def boxed : Tree Kind → Tree (Box Kind)
        | .leaf => .leaf
        | .node l v r => .node (boxed l) ⟨v⟩ (boxed r)
      inductive Vec (α : Type) : Nat → Type where
        | nil : Vec α 0
    LEAN
    RbLean.start(timeout: 60) do |l|
      pair = l.bind("Pair", source)
      assert_equal pair.new(x: "𝕜", y: 1), l.bind("swap", source).(pair.new(x: 1, y: "𝕜"))
      assert_equal pair.new(x: "𝕜", y: 1), l.bind("swap", source).({ "x" => 1, "y" => "𝕜" })
      tree = l.bind("Tree", source)
      kind = l.bind("Kind", source)
      box = l.bind("Box", source)
      t = tree::Node.new(l: tree::Leaf.new, v: kind::Cls.new, r: tree::Leaf.new)
      assert_equal tree::Node.new(l: tree::Leaf.new, v: box.new(x: kind::Cls.new), r: tree::Leaf.new), l.bind("boxed", source).(t)
      assert_includes assert_raises(RbLean::TermError) { l.bind("Vec", source) }.message, "indices"
    end
  end

  def test_type_with_an_implicit_parameter
    source = <<~LEAN
      inductive Kind where | cls | mod
      structure Wrap {α : Type} where
        x : α
      def wrap (k : Kind) : @Wrap Kind := ⟨k⟩
    LEAN
    RbLean.start(timeout: 60) do |l|
      kind = l.bind("Kind", source)
      wrapped = l.bind("wrap", source).(kind::Mod.new)
      assert_equal kind::Mod.new, wrapped.x
      assert_equal l.bind("Wrap", source).new(x: kind::Mod.new), wrapped
    end
  end

  def test_type_that_cannot_be_derived
    source = <<~LEAN
      structure 𝕜 where
        c : Char
      instance : Lean.ToJson 𝕜 := ⟨fun k => toString k.c⟩
      instance : Lean.FromJson 𝕜 := ⟨fun j => return ⟨(← j.getStr?).front⟩⟩
      def next (k : 𝕜) : 𝕜 := ⟨Char.ofNat (k.c.toNat + 1)⟩
      structure Pt where
        x : Nat
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_raises(RbLean::TermError) { l.bind("𝕜", source) }
      assert_equal "b", l.bind("next", source).("a")
      assert_equal l.bind("Pt", source).new(x: 1), l.bind("Pt", source).new(x: 1)
    end
  end

  def test_type_with_a_proof_field
    source = <<~LEAN
      structure 𝕜 where
        lo : Nat
        hi : Nat
        ok : lo ≤ hi
      inductive 𝓝 where
        | mk (n : Nat) : n % 2 = 0 → 𝓝
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal "𝕜's field ok is a proof, which Lean cannot derive ToJson and FromJson for: give 𝕜 its own",
                   assert_raises(RbLean::TermError) { l.bind("𝕜", source) }.message
      assert_equal "𝓝.mk has a proof field, which Lean cannot derive ToJson and FromJson for: give 𝓝 its own",
                   assert_raises(RbLean::TermError) { l.bind("𝓝", source) }.message
    end
  end

  def test_structure_defaults
    source = <<~LEAN
      noncomputable def 𝓝 : Nat := Classical.choice ⟨1⟩
      structure 𝕜 where
        port : Nat := 80
        ratio : Float := 0.1
        tags : List String := ["a"]
        label? : Option String := none
        tls : Bool := port == 443
        n : Nat := 𝓝
      structure 𝕜₁ extends 𝕜 where
        port := 8080
    LEAN
    RbLean.start(timeout: 60) do |l|
      k = l.bind("𝕜", source)
      assert_equal k.new(port: 80, ratio: 0.1, tags: ["a"], label: nil, tls: true, n: 1), k.new(tls: true, n: 1)
      # Not computed in Ruby: a default that reads other fields, or one Lean cannot run, stays required.
      assert_equal "missing keywords: :tls, :n", assert_raises(ArgumentError) { k.new }.message
      k.new(tls: true, n: 1).tags[0] << "b"
      assert_equal ["a"], k.new(tls: true, n: 1).tags
      assert_equal 8080, l.bind("𝕜₁", source).new(tls: false, n: 1).port
    end
  end

  def test_core_types_lean_has_no_json_for
    source = <<~LEAN
      def inc (a : UInt8) (b : Int8) (c : Fin 5) : UInt8 × Int8 × Fin 5 := (a + 1, b - 1, c + 1)
      def up (c : Char) : Char := c.toUpper
      def rev (v : Vector Nat 3) : Vector Nat 3 := v.reverse
      structure 𝕜 (n : Nat) where
        cs : Vector Char n
      def first (k : 𝕜 2) : Char := k.cs[0]
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal [0, 127, 0], l.bind("inc", source).(255, -128, 4)
      assert_equal "256 does not fit in UInt8", assert_raises(RbLean::TermError) { l.bind("inc", source).(256, 0, 0) }.message
      assert_equal "-129 does not fit in Int8", assert_raises(RbLean::TermError) { l.bind("inc", source).(0, -129, 0) }.message
      assert_equal "5 is not below 5", assert_raises(RbLean::TermError) { l.bind("inc", source).(0, 0, 5) }.message
      assert_equal "𝕜", l.bind("up", source).("𝕜")
      assert_equal "\"ab\" is not one character", assert_raises(RbLean::TermError) { l.bind("up", source).("ab") }.message
      assert_equal [3, 2, 1], l.bind("rev", source).([1, 2, 3])
      assert_equal "expected 3 elements, got 1", assert_raises(RbLean::TermError) { l.bind("rev", source).([1]) }.message
      assert_equal "x", l.bind("first", source).(l.bind("𝕜", source).new(cs: %w[x y]))
    end
  end

  def test_every_fixed_width_integer
    widths = [8, 16, 32, 64].flat_map { |n| [["UInt#{n}", 0, (2**n) - 1], ["Int#{n}", -(2**(n - 1)), (2**(n - 1)) - 1]] }
    widths << ["USize", 0, (2**64) - 1]
    source = <<~LEAN
      #{widths.map { |type, _, _| "def id#{type} (x : #{type}) : #{type} := x" }.join("\n")}
      structure 𝕜 where
        id : UInt64
      def next (k : 𝕜) : 𝕜 := ⟨k.id + 1⟩
      def double (x r : UInt64) : Bool := r == 2 * x
    LEAN
    RbLean.start(timeout: 60) do |l|
      widths.each do |type, min, max|
        same = l.bind("id#{type}", source)
        [min, max].each { |n| assert_equal n, same.(n) }
        [min - 1, max + 1].each { |n| assert_equal "#{n} does not fit in #{type}", assert_raises(RbLean::TermError) { same.(n) }.message }
      end
      assert_equal 6, l.bind("next", source).(l.bind("𝕜", source).new(id: 5)).id
      assert_nil(l.counterexample("double", source) { |n| 2 * n % (2**64) })
      # The source's own instance comes later, so it wins
      own = "instance : Lean.ToJson UInt64 := ⟨fun _ => .str \"mine\"⟩\ndef one : UInt64 := 1"
      assert_equal "mine", l.eval("one", own)
    end
  end

  def test_constructors_that_differ_only_in_case
    source = "inductive 𝕜 where\n  | read\n  | Read"
    RbLean.start(timeout: 60) do |l|
      error = assert_raises(RbLean::TermError) { l.bind("𝕜", source) }
      assert_equal "constructors read and Read would be the same Ruby constant", error.message
    end
  end

  def test_hash_map
    source = <<~LEAN
      def invert (m : Std.HashMap String Nat) : Std.HashMap Nat (List String) :=
        m.fold (fun acc k v => acc.insert v (k :: acc.getD v [])) {}
      def mark (m : Std.HashMap (Nat × Bool) (Option Nat)) : Std.HashMap (Nat × Bool) (Option Nat) := m.insert (0, true) none
      instance : Lean.ToJson (Std.HashMap Nat Nat) := ⟨fun m => Lean.toJson m.size⟩
      def mine (n : Nat) : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert n n
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal({ 1 => ["b"], 2 => ["c"] }, l.bind("invert", source).({ "b" => 1, "c" => 2 }))
      assert_equal({ [1, false] => 3, [0, true] => nil }, l.bind("mark", source).({ [1, false] => 3 }))
      # Not pairs for the source's own instance: its JSON passes as is.
      assert_equal 1, l.bind("mine", source).(5)
    end
  end

  def test_hash_set
    source = <<~LEAN
      def evens (s : Std.HashSet Nat) : Std.HashSet Nat := s.filter (· % 2 == 0)
      def pairs (n : Nat) : Std.HashSet (Nat × Bool) := Std.HashSet.ofList [(n, true), (n, false)]
      instance : Lean.ToJson (Std.HashSet String) := ⟨fun s => Lean.toJson s.size⟩
      def mine (s : String) : Std.HashSet String := ({} : Std.HashSet String).insert s
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal Set[2, 4], l.bind("evens", source).(Set[1, 2, 3, 4])
      assert_equal Set[[3, true], [3, false]], l.bind("pairs", source).(3)
      # Not a Set for the source's own instance: its JSON passes as is.
      assert_equal 1, l.bind("mine", source).("𝕜")
    end
  end

  def test_except
    source = <<~LEAN
      def parse (s : String) : Except String Nat := match s.toNat? with
        | some n => .ok n
        | none => .error s!"{s} is not a number"
      inductive 𝕜 where
        | neg (n : Int)
      def check (n : Int) : Except 𝕜 (List Int) := if n < 0 then .error (.neg n) else .ok [n]
      def orZero (e : Except String Nat) : Nat := match e with | .ok n => n | .error _ => 0
      def all (xs : List String) : List (Except String Nat) := xs.map parse
      instance : Lean.ToJson (Except String Bool) := ⟨fun _ => "mine"⟩
      def mine (b : Bool) : Except String Bool := .ok b
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal 42, l.bind("parse", source).("42")
      assert_equal "x is not a number", assert_raises(RbLean::TermError) { l.bind("parse", source).("x") }.message
      assert_equal [3], l.bind("check", source).(3)
      assert_equal "#<data 𝕜.neg n=-2>", assert_raises(RbLean::TermError) { l.bind("check", source).(-2) }.message
      # Not an error from Ruby: a value passed for an Except is its `.ok`.
      assert_equal 7, l.bind("orZero", source).(7)
      assert_equal "y is not a number", assert_raises(RbLean::TermError) { l.bind("all", source).(%w[1 y]) }.message
      # Not unwrapped for the source's own instance: its JSON passes as is.
      assert_equal "mine", l.bind("mine", source).(true)
      error = assert_raises(RbLean::ExceptError) { l.bind("check", source).(-2) }
      assert_equal(-2, error.value.n)
      # Not `.ok`: an ExceptError passes back as `.error`, keeping its value.
      assert_equal 0, l.bind("orZero", source).(RbLean::ExceptError.new("x"))
    end
  end

  def test_sum
    source = <<~LEAN
      def swap (s : String ⊕ Nat) : Nat ⊕ String := match s with | .inl a => .inr a | .inr b => .inl b
      def same (s : Nat ⊕ Nat) : Nat := match s with | .inl a => a | .inr b => b + 100
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal [:inr, "x"], l.bind("swap", source).([:inl, "x"])
      assert_equal [:inl, 3], l.bind("swap", source).([:inr, 3])
      # Not told by the value's type: both sides are Nat, so the tag picks the side.
      assert_equal 101, l.bind("same", source).([:inr, 1])
      assert_equal "1 is not [:inl, value] or [:inr, value]", assert_raises(ArgumentError) { l.bind("same", source).(1) }.message
    end
  end

  def test_subtype
    source = <<~LEAN
      def pred (n : {n : Nat // n > 0}) : Nat := n.val - 1
      def succ (n : Nat) : {n : Nat // n > 0} := ⟨n + 1, by omega⟩
      def count (xs : List {s : String // s.length < 3}) : Nat := xs.length
      structure 𝕜 where
        lo : Nat
        hi : {n : Nat // n ≥ lo}
      def width (r : 𝕜) : Nat := r.hi.val - r.lo
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal 4, l.bind("pred", source).(5)
      assert_equal "0 does not satisfy the subtype's condition", assert_raises(RbLean::TermError) { l.bind("pred", source).(0) }.message
      assert_equal 4, l.bind("succ", source).(3)
      assert_equal 2, l.bind("count", source).(%w[𝓝 ab])
      assert_raises(RbLean::TermError) { l.bind("count", source).(["abc"]) }
      range = l.bind("𝕜", source)
      assert_equal 3, l.bind("width", source).(range.new(lo: 1, hi: 4))
      assert_raises(RbLean::TermError) { l.bind("width", source).(range.new(lo: 5, hi: 4)) }
      assert_equal 2, l.eval("(⟨2, by decide⟩ : {n : Nat // n > 0})", "")
    end
  end

  def test_subtype_with_its_own_json
    source = <<~LEAN
      abbrev 𝕜 := {xs : List Nat // xs.length < 3}
      instance : Lean.ToJson 𝕜 := ⟨fun x => .str (toString x.val)⟩
      instance : Lean.FromJson 𝕜 := ⟨fun j => do
        let xs : List Nat := (← j.getStr?).toList.filter Char.isDigit |>.map (·.toNat - '0'.toNat)
        if h : xs.length < 3 then pure ⟨xs, h⟩ else throw "too long"⟩
      def rev (x : 𝕜) : 𝕜 := ⟨x.val.reverse, by simpa using x.property⟩
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal "[2, 1]", l.bind("rev", source).("[1, 2]")
    end
  end

  def test_proof_arguments
    source = <<~LEAN
      def get (xs : Array Nat) (i : Nat) (h : i < xs.size) : Nat := xs[i]
      def between (a b : Nat) (h₁ : a < b) (h₂ : b < 10) : Nat := b - a
      def any (n : Nat) (h : ∀ k : Nat, k + n = n + k) : Nat := n
      def x0 (n : Nat) (h0 : n > 0) : Nat := n - 1
    LEAN
    RbLean.start(timeout: 60) do |l|
      get = l.bind("get", source)
      assert_equal 3, get.([1, 2, 3], 2)
      assert_equal "i < xs.size does not hold", assert_raises(RbLean::TermError) { get.([1, 2, 3], 3) }.message
      assert_raises(ArgumentError) { get.([1, 2, 3], 2, true) }
      between = l.bind("between", source)
      assert_equal 4, between.(1, 5)
      assert_equal "a < b does not hold", assert_raises(RbLean::TermError) { between.(5, 1) }.message
      assert_equal "b < 10 does not hold", assert_raises(RbLean::TermError) { between.(1, 20) }.message
      assert_equal 1, l.bind("x0", source).(2)
      assert_equal "any needs a proof of ∀ (k : Nat), k + n = n + k, which Lean cannot decide",
                   assert_raises(RbLean::TermError) { l.bind("any", source) }.message
    end
  end

  def test_wrong_number_of_arguments
    RbLean.start(timeout: 60) do |l|
      gcd = l.bind("Nat.gcd", "")
      err = assert_raises(ArgumentError) { gcd.(12) }
      assert_equal "wrong number of arguments (given 1, expected 2)", err.message
    end
  end

  def test_argument_of_another_type
    RbLean.start(timeout: 60) do |l|
      gcd = l.bind("Nat.gcd", "")
      assert_raises(RbLean::TermError) { gcd.("𝕜", 18) }
    end
  end

  def test_function_whose_source_has_an_error
    RbLean.start(timeout: 60) do |l|
      f = l.bind("𝕜", "def 𝕜 (n : Nat) : Nat := n + \"𝓝\"")
      err = assert_raises(RbLean::SourceError) { f.(1) }
      assert_equal([[1, 25]], err.errors.map { [it.line, it.column] })
    end
  end

  def test_polymorphic_function
    RbLean.start(timeout: 60) do |l|
      err = assert_raises(RbLean::TermError) { l.bind("List.length", "") }
      assert_equal "List.length's type depends on its implicit argument α", err.message
    end
  end

  def test_function_with_a_type_argument
    RbLean.start(timeout: 60) do |l|
      err = assert_raises(RbLean::TermError) { l.bind("𝕜", "def 𝕜 (α : Type) (x : α) : α := x") }
      assert_equal "𝕜's argument α is a type, which Ruby cannot pass", err.message
    end
  end

  def test_dependent_function
    RbLean.start(timeout: 60) do |l|
      err = assert_raises(RbLean::TermError) { l.bind("𝕜", "def 𝕜 {n : Nat} (x : Fin n) : Nat := x.val") }
      assert_equal "𝕜's type depends on its implicit argument n", err.message
      err = assert_raises(RbLean::TermError) { l.bind("𝕜", "abbrev 𝓕 := {n : Nat} → Fin n → Nat\ndef 𝕜 : 𝓕 := (·.val)") }
      assert_equal "𝕜's type depends on its implicit argument n", err.message
    end
  end

  def test_function_with_implicit_argument
    RbLean.start(timeout: 60) do |l|
      err = assert_raises(RbLean::TermError) { l.bind("𝕜", "def 𝕜 {n : Nat} : Nat := n") }
      assert_includes err.message, "implicit argument"
    end
  end

  def test_strict
    source = <<~LEAN
      structure 𝕜 where
        n : Nat
        m : Nat := 1
      def 𝕜.total (k : 𝕜) (h : k.n > 0) : Nat := k.n + k.m
    LEAN
    RbLean.start(strict: true, timeout: 60) do |l|
      assert_equal 3, l.bind("𝕜.total", source).(l.bind("𝕜", source).new(n: 2))
    end
  end

  def test_function_after_lean_dies
    RbLean.start(timeout: 60) do |l|
      f = l.bind("𝕜", "def 𝕜 (n : Nat) : Nat := n + 1")
      # Not found with ps: macOS prints the full path as the command name.
      Process.kill("KILL", l.instance_variable_get(:@process).instance_variable_get(:@wait).pid)
      deadline = Time.now + 10
      sleep 0.01 until l.instance_variable_get(:@protocol).failed? || Time.now > deadline
      assert_equal 2, f.(1)
    end
  end

  def test_timeout
    source = <<~LEAN
      def 𝕜 (n : Nat) : Nat := dbgSleep 60000 fun _ => n
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal "bind", assert_raises(RbLean::TimeoutError) { l.bind("𝕜", "#eval IO.sleep 5000", timeout: 0.5) }.method_name
      assert_equal "𝕜", assert_raises(RbLean::TimeoutError) { l.bind("𝕜", source, timeout: 10).(1) }.method_name
    end
  end

  def test_unknown_name
    RbLean.start(timeout: 60) do |l|
      err = assert_raises(RbLean::TermError) { l.bind("𝕜", "") }
      assert_includes err.message, "𝕜"
    end
  end
end
