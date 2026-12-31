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
    "𝕜.Chain" => { "ctors" => [
      { "name" => "next", "ctor" => "𝕜.Chain.next", "fields" => [
        { "name" => nil, "type" => { "const" => "Vector", "args" => [{ "const" => "𝕜.Chain", "args" => [] }, { "const" => "1", "args" => [] }] } }
      ] }
    ] },
    "𝕜.Box" => { "ctor" => "𝕜.Box.mk", "fields" => [{ "name" => "x", "type" => { "param" => 0 } }] },
    "𝕜.Pos" => { "ctor" => "𝕜.Pos.mk", "fields" => [
      { "name" => "n", "type" => { "const" => "Subtype", "args" => [{ "const" => "Nat", "args" => [] }] } },
      { "name" => "k", "type" => { "const" => "Nat", "args" => [] } }
    ] }
  }.freeze

  def test_type
    assert_equal "(Prod Nat (List String))", RbLean::Internal::Generator.type(t("Prod", t("Nat"), t("List", t("String"))))
    assert_equal "(@Set String _)", RbLean::Internal::Generator.type(t("Set", t("String"), t("_")).merge("explicit" => true))
  end

  def test_term_is_lean_syntax
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    100.times do
      term = generator.lean(generator.value(t("Prod", t("List", t("Option", t("Int"))), t("𝕜.Box", t("String"))), 3))
      assert_match(/\A\(\[.*\], \(\{ «x» := "(|a|b|ab|𝕜|A| )" \} : \(𝕜\.Box String\)\)\)\z/, term)
    end
  end

  def test_recursive_type_stops_when_the_size_runs_out
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    assert_equal "𝕜.Tree.leaf", generator.lean(generator.value(t("𝕜.Tree"), 0))
    assert(100.times.map { generator.lean(generator.value(t("𝕜.Tree"), 3)) }.any? { it.include?("node") })
  end

  def test_subtype_field
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    assert generator.subtype?(t("List", t("𝕜.Pos")))
    refute generator.subtype?(t("𝕜.Tree"))
    term = generator.lean(generator.value(t("𝕜.Pos"), 3))
    assert_match(/\A\(\{ «n» := \(← RbLeanSubtype\.recast \(\d+ : Nat\)\), «k» := \d+ \} : 𝕜\.Pos\)\z/, term)
    # Not recast: a subtype as a type argument is written as its underlying type, and Lean checks it when it decodes the value.
    assert_match(/\A\(\{ «x» := \d+ \} : \(𝕜\.Box Nat\)\)\z/, generator.lean(generator.value(t("𝕜.Box", t("Subtype", t("Nat"))), 3)))
  end

  def test_nested_except
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    error = assert_raises(RbLean::TermError) { generator.value(t("Except", t("String"), t("Except", t("String"), t("Nat"))), 1) }
    assert_equal "no values of an Except whose value is an Except can be generated", error.message
    error = assert_raises(RbLean::TermError) { generator.value(t("Except", t("String"), t("Option", t("Except", t("String"), t("Nat")))), 1) }
    assert_equal "no values of an Except whose value is an Except can be generated", error.message
  end

  def test_type_without_a_description
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    error = assert_raises(RbLean::TermError) { generator.value(t("Std.TreeSet", t("String")), 1) }
    assert_equal "no values of Std.TreeSet can be generated", error.message
  end

  def test_core_types_lean_has_no_json_for
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    type = t("Prod", t("UInt8"), t("Prod", t("Int8"), t("Prod", t("Fin", t("5")), t("Vector", t("Char"), t("2")))))
    terms = 200.times.map { generator.lean(generator.value(type, 3)) }
    vector = "\\(#\\['[ab𝕜A ]', '[ab𝕜A ]'\\]\\.toVector : \\(Vector Char 2\\)\\)"
    terms.each { assert_match(/\A\(\(\d+ : UInt8\), \(\(-?\d+ : Int8\), \(\([0-4] : \(Fin 5\)\), #{vector}\)\)\)\z/, it) }
    assert(terms.any? { it.include?("(255 : UInt8)") } && terms.any? { it.include?("(-128 : Int8)") })
  end

  def test_fin_without_a_size
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    assert_equal "no values of (Fin _) can be generated", assert_raises(RbLean::TermError) { generator.value(t("Fin", t("_")), 1) }.message
    assert_equal "(Fin 0) has no values", assert_raises(RbLean::TermError) { generator.value(t("Fin", t("0")), 1) }.message
  end

  def test_type_without_finite_values
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    error = assert_raises(RbLean::TermError) { generator.value(t("𝕜.Loop"), 1) }
    assert_equal "no finite values of 𝕜.Loop can be generated", error.message
    error = assert_raises(RbLean::TermError) { generator.value(t("𝕜.Chain"), 1) }
    assert_equal "no finite values of 𝕜.Chain can be generated", error.message
  end

  def test_type_without_constructors
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    error = assert_raises(RbLean::TermError) { generator.value(t("𝕜.Void"), 1) }
    assert_equal "𝕜.Void has no values", error.message
  end

  def test_shrink
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    node = ->(tree, head, *args) { RbLean::Internal::Generator::Node.new(tree, head, args) }
    shrunk = ->(n) { generator.shrink(n).map { generator.lean(it) } }
    assert_equal %w[0 3 5], shrunk.(node.(t("Nat"), 6))
    assert_equal ["(0 : Int)", "(-1 : Int)"], shrunk.(node.(t("Int"), -2))
    assert_equal [], shrunk.(node.(t("Nat"), 0))
    list = node.(t("List", t("Nat")), nil, node.(t("Nat"), 1), node.(t("Nat"), 0))
    assert_equal ["[]", "[0]", "[1]", "[0, 0]"], shrunk.(list)
    leaf = node.(t("𝕜.Tree"), "𝕜.Tree.leaf")
    tree = node.(t("𝕜.Tree"), "𝕜.Tree.node", leaf, node.(t("𝕜.Tree"), "𝕜.Tree.node", leaf, leaf))
    assert_equal ["𝕜.Tree.leaf", "(𝕜.Tree.node 𝕜.Tree.leaf 𝕜.Tree.leaf)"], shrunk.(tree)
  end

  def test_shrink_reaches_a_large_bound
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    [10_001, -10_001].each do |start|
      node = RbLean::Internal::Generator::Node.new(t("Int"), start, [])
      rounds = 0
      while (smaller = generator.shrink(node).find { it.head.abs >= 5100 })
        node = smaller
        rounds += 1
      end
      assert_equal 5100, node.head.abs
      assert_operator rounds, :<, 15
    end
  end

  def test_numbers_in_a_source
    numbers = ->(source) { RbLean::Internal::Generator.numbers(source).select(&:positive?).sort }
    assert_equal [4999, 5000, 5001], numbers.("n >= 5000")
    assert_equal [15, 16, 17, 999, 1000, 1001], numbers.("0x10 + 1_000")
    assert_equal [], numbers.("(x1 : UInt8) = p.2 𝕜3")
  end

  def test_values_next_to_numbers
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1),
                                                numbers: RbLean::Internal::Generator.numbers("300 (2^64 = 18446744073709551616)"))
    heads = ->(tree) { 200.times.map { generator.value(tree, 1).head }.uniq }
    assert_empty [299, 300, 301] - heads.(t("Nat"))
    assert_empty [-301, -300, -299, 299, 300, 301] - heads.(t("Int"))
    assert_empty [299.0, 300.0, 301.0] - heads.(t("Float"))
    assert_operator heads.(t("Float")).max, :<=, 301.0
    assert_empty(heads.(t("UInt8")).grep_v(0..255))
    assert_equal 300, heads.(t("Fin", t("301"))).max
    assert(heads.(t("Nat")).any? { it < 3 })
  end

  def test_strings_in_a_source
    strings = ->(source) { RbLean::Internal::Generator.strings(source) }
    source = %q(def f' := s == "admin" || c == '"' || c == '\\\\' || s == "\\x1d\\u0041".take 0 ++ "𝕜\\n")
    assert_equal ["admin", "\"", "\\", "\u001dA", "𝕜\n"], strings.(source)
    assert_equal ["a"], strings.("-- 5\" wide\n/- \" -/ x == \"a\"")
    assert_equal ["a"], strings.("/- /- in -/ \" -/ x == \"a\"")
    assert_equal ['\d"', "b"], strings.('r#"\d""# ++ "b"')
    assert_equal %w[z y], strings.("c == f' 'z' || c == f'' 'y'")
    assert_equal ["ab"], strings.("\"a\\\n    b\"")
  end

  def test_values_near_strings
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1), strings: %W[admin \n])
    heads = 500.times.map { generator.value(t("String"), 3).head }.uniq
    assert_empty ["admin", "ADMIN", "admin ", "\n", "", "a"] - heads
    assert(heads.any? { it.size > 1 && it.include?("\n") && it != "\n " })
    assert_includes 200.times.map { generator.lean(generator.value(t("Char"), 3)) }, "'\\x0a'"
  end

  def test_every_string_is_tried
    strings = ("a".."j").map { it * 3 }
    50.times do |seed|
      generator = RbLean::Internal::Generator.new(TYPES, Random.new(seed), strings:)
      assert_empty strings - 100.times.map { generator.value(t("String"), 3).head }
    end
  end

  def test_shrink_string
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    node = RbLean::Internal::Generator::Node.new(t("String"), "abc", [])
    assert_equal ["", "a", "bc", "ac", "ab"], generator.shrink(node).map(&:head)
    assert_equal [""], generator.shrink(node.with(head: "a")).map(&:head)
    assert_empty generator.shrink(node.with(head: ""))
    assert_operator generator.shrink(node.with(head: ("a".."zzz").to_a.join)).size, :<=, 103
  end

  def test_shrink_case_takes_turns_between_inputs
    generator = RbLean::Internal::Generator.new(TYPES, Random.new(1))
    nat = ->(n) { RbLean::Internal::Generator::Node.new(t("Nat"), n, []) }
    cases = generator.shrink_case([nat.(6), nat.(2)]).map { |c| c.map(&:head) }
    assert_equal [[0, 2], [6, 0], [3, 2], [6, 1], [5, 2]], cases
  end
end
