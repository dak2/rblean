# frozen_string_literal: true

require_relative "../test_helper"

class EvalIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  def setup
    skip "lean not found" unless lean_available?
  end

  def teardown
    assert_no_leftover_processes if lean_available?
  end

  def test_eval
    RbLean.start(timeout: 60) do |l|
      assert_equal 4, l.eval("2 + 2", "")
      assert_equal 2**70, l.eval("2 ^ 70", "")
      assert_equal [[1, 2], "𝕜\n"], l.eval('([1, 2], "𝕜\n")', "")
      assert_nil l.eval("(none : Option Nat)", "")
    end
  end

  def test_float
    RbLean.start(timeout: 60) do |l|
      values = l.eval("[1.0, 0.1, 1e-7, -2.5, 1.7976931348623157e308, 5e-324, 0.0]", "")
      assert_equal([[1.0, Float], [0.1, Float], [1e-7, Float], [-2.5, Float], [1.7976931348623157e308, Float],
                    [5e-324, Float], [0.0, Float]], values.map { [it, it.class] })
      assert_equal([[1, Integer], [1.0, Float]], l.eval("(1, 1.0)", "").map { [it, it.class] })
    end
  end

  def test_float_in_a_type_the_source_derives
    source = <<~LEAN
      /- 𝕜 -/ import /- 𝕜 -/ Lean -- 𝕜
      import -- 𝕜
        Lean.Data.Json
      structure 𝓝 where
        x : Float
      deriving Lean.ToJson
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal({ "x" => 1e-7 }, l.eval("({ x := 1e-7 } : 𝓝)", source))
    end
  end

  def test_deep_value
    nested = ->(depth) { "(List.range #{depth}).foldl (fun j _ => Lean.Json.arr #[j]) .null" }
    with_max_nesting(5) do
      RbLean.start(timeout: 60) do |l|
        assert_equal [[[[[nil]]]]], l.eval(nested.(5), "")
        assert_raises(JSON::NestingError) { l.eval(nested.(6), "") }
      end
    end
  end

  def test_structure
    source = <<~LEAN
      import Lean
      structure 𝓝 where
        x : Nat
        name : String
      deriving Lean.ToJson
      #eval 1
    LEAN
    RbLean.start(timeout: 60) do |l|
      assert_equal({ "x" => 1, "name" => "a" }, l.eval('{ x := 1, name := "a" : 𝓝 }', source))
    end
  end

  def test_error_on_a_later_line_of_the_term
    RbLean.start(timeout: 60) do |l|
      err = assert_raises(RbLean::TermError) { l.eval("(1 +\n  𝕜)", "") }
      assert_includes err.message, "𝕜"
    end
  end

  def test_panic
    RbLean.start(timeout: 60) do |l|
      err = assert_raises(RbLean::TermError) { l.eval('(panic! "𝕜" : Nat)', "") }
      assert_includes err.message, "𝕜"
      err = assert_raises(RbLean::TermError) { l.eval('(panic! "𝕜" : Nat)', "set_option stderrAsMessages false") }
      assert_includes err.message, "𝕜"
      refute_includes err.message, "backtrace:"
      assert_match(/\APANIC at _eval: 𝕜$/, err.message)
    end
  end

  def test_panic_in_source
    RbLean.start(timeout: 60) do |l|
      body = 'def f (n : Nat) : Nat := if n = 0 then panic! "𝕜" else n'
      err = assert_raises(RbLean::TermError) { l.eval("f 0", "def g := 1\n#{body}") }
      assert_match(/\APANIC at f 2:39: 𝕜$/, err.message)
      err = assert_raises(RbLean::TermError) { l.eval("f 0", "import Lean\n/- 𝕜 -/ private #{body}") }
      assert_match(/\APANIC at f 2:55: 𝕜$/, err.message)
    end
  end

  def test_source_that_stops_lean
    RbLean.start(timeout: 60) do |l|
      err = assert_raises(RbLean::SourceError) { l.eval("1", "def 𝕜 := 1\nimport Lean") }
      assert_equal([[2, 0]], err.errors.map { [it.line, it.column] })
      source = "import Lean /- 𝕜 -/ def 𝕜 := 1 import Lean"
      err = assert_raises(RbLean::SourceError) { l.eval("1", source) }
      assert_equal([[1, source.rindex("import")]], err.errors.map { [it.line, it.column] })
      err = assert_raises(RbLean::SourceError) { l.eval("1", "#exit") }
      assert_empty err.errors
    end
  end

  def test_source_with_an_error_the_term_depends_on
    RbLean.start(timeout: 60) do |l|
      source = "import Lean\ndef 𝕜 (n : Nat) : Nat := n + \"𝓝\"\ntheorem t : 1 = 2 := by simp"
      err = assert_raises(RbLean::SourceError) { l.eval("𝕜 1", source) }
      assert_equal([[2, 25], [3, 21]], err.errors.map { [it.line, it.column] })
      assert_equal 1, l.eval("1", source)
      err = assert_raises(RbLean::TermError) { l.eval("𝓝", source) }
      assert_includes err.message, "𝓝"
    end
  end

  def test_term_with_sorry
    RbLean.start(timeout: 60) do |l|
      err = assert_raises(RbLean::TermError) { l.eval("𝕜", "def 𝕜 : Nat := sorry") }
      assert_includes err.message, "sorry"
    end
  end

  def test_timeout
    RbLean.start(timeout: 60) do |l|
      err = assert_raises(RbLean::TimeoutError) { l.eval("0", "#eval IO.sleep 5000", timeout: 0.5) }
      assert_equal "eval", err.method_name
    end
  end

  def test_term_without_to_json
    RbLean.start(timeout: 60) do |l|
      err = assert_raises(RbLean::TermError) { l.eval("fun x : Nat => x", "") }
      assert_includes err.message, "ToJson"
    end
  end
end
