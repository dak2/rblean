# frozen_string_literal: true

require_relative "../../test_helper"

class GeneratorTest < Minitest::Test
  def t(const, *args) = { "const" => const, "args" => args }

  TYPES = {
    "𝕜.Tree" => { "ctors" => [
      { "name" => "leaf", "ctor" => "𝕜.Tree.leaf", "fields" => [] },
      { "name" => "node", "ctor" => "𝕜.Tree.node", "fields" => [
        { "name" => "l", "type" => { "const" => "𝕜.Tree", "args" => [] } },
        { "name" => "r", "type" => { "const" => "𝕜.Tree", "args" => [] } }
      ] }
    ] },
    "𝕜.Void" => { "ctors" => [] },
    "𝕜.Loop" => { "ctors" => [
      { "name" => "next", "ctor" => "𝕜.Loop.next", "fields" => [{ "name" => "l", "type" => { "const" => "𝕜.Loop", "args" => [] } }] }
    ] },
    "𝕜.Box" => { "ctor" => "𝕜.Box.mk", "fields" => [{ "name" => "x", "type" => { "param" => 0 } }] }
  }.freeze

  def test_type
    assert_equal "(Prod Nat (List String))", RbLean::Internal::Generator.type(t("Prod", t("Nat"), t("List", t("String"))))
    assert_equal "(@Set String _)", RbLean::Internal::Generator.type(t("Set", t("String"), t("_")).merge("explicit" => true))
  end

  def test_term_is_lean_syntax
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    100.times do
      term = generator.term(t("Prod", t("List", t("Option", t("Int"))), t("𝕜.Box", t("String"))), 3)
      assert_match(/\A\(\[.*\], \(\{ «x» := "(|a|b|𝕜)" \} : \(𝕜\.Box String\)\)\)\z/, term)
    end
  end

  def test_recursive_type_stops_when_the_size_runs_out
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    assert_equal "𝕜.Tree.leaf", generator.term(t("𝕜.Tree"), 0)
    assert(100.times.map { generator.term(t("𝕜.Tree"), 3) }.any? { it.include?("node") })
  end

  def test_type_without_a_description
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    error = assert_raises(RbLean::TermError) { generator.term(t("Char"), 1) }
    assert_equal "no values of Char can be generated", error.message
  end

  def test_type_without_finite_values
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    error = assert_raises(RbLean::TermError) { generator.term(t("𝕜.Loop"), 1) }
    assert_equal "no finite values of 𝕜.Loop can be generated", error.message
  end

  def test_type_without_constructors
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    error = assert_raises(RbLean::TermError) { generator.term(t("𝕜.Void"), 1) }
    assert_equal "𝕜.Void has no values", error.message
  end
end
