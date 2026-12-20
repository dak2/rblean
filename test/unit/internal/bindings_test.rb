# frozen_string_literal: true

require_relative "../../test_helper"

class BindingsTest < Minitest::Test
  def t(const, *args) = { "const" => const, "args" => args }

  TYPES = {
    "𝕜.Ty" => { "ctors" => [
      { "name" => "top", "fields" => [] },
      { "name" => "name", "fields" => [{ "name" => "n", "type" => { "const" => "String", "args" => [] } },
                                       { "name" => "k", "type" => { "const" => "𝕜.Kind", "args" => [] } }] },
      { "name" => "proc", "fields" => [
        { "name" => nil, "type" => { "const" => "List", "args" => [{ "const" => "𝕜.Ty", "args" => [] }] } },
        { "name" => nil, "type" => { "const" => "Option", "args" => [{ "const" => "𝕜.Named", "args" => [] }] } }
      ] },
      { "name" => "tag", "fields" => [{ "name" => nil, "type" => { "const" => "Nat", "args" => [] } }] }
    ] },
    "𝕜.Kind" => { "ctors" => [{ "name" => "cls", "fields" => [] }, { "name" => "mod", "fields" => [] }] },
    "𝕜.Named" => { "ctor" => "𝕜.Named.mk", "fields" => [{ "name" => "id", "type" => { "const" => "Nat", "args" => [] } },
                                                        { "name" => "label?", "type" => { "const" => "Option",
                                                                                          "args" => [{ "const" => "String", "args" => [] }] } }] }
  }.freeze

  def setup
    @bindings = RbLean::Internal::Bindings.new("")
    @bindings.define(TYPES) { |_| nil }
    @ty = @bindings["𝕜.Ty"]
    @kind = @bindings["𝕜.Kind"]
    @named = @bindings["𝕜.Named"]
  end

  def test_derives_fields_before_their_types
    assert_equal(%w[𝕜.Kind 𝕜.Named 𝕜.Ty], @bindings.derived.lines.filter_map { |l| l.split.last })
  end

  def test_define_skips_known_types
    @bindings.define(TYPES.slice("𝕜.Kind")) { |_| flunk }
    assert_equal(3, @bindings.derived.lines.count { |l| l.start_with?("deriving") })
  end

  def test_define_leaves_out_a_type_lean_rejects
    bindings = RbLean::Internal::Bindings.new("")
    failures = bindings.define(TYPES) { |derived| raise RbLean::TermError if derived.end_with?("𝕜.Named") }
    assert_equal ["𝕜.Named"], failures.keys
    refute_includes bindings.derived, "𝕜.Named"
    assert_raises(KeyError) { bindings["𝕜.Named"] }
    assert_equal({ "id" => 1 }, bindings.decode({ "id" => 1 }, t("𝕜.Named")))
  end

  def test_define_leaves_a_type_with_its_own_json_to_it
    bindings = RbLean::Internal::Bindings.new("")
    failures = bindings.define({ "𝓝" => { "json" => true } }) { |_| flunk }
    assert_instance_of RbLean::TermError, failures["𝓝"]
    assert_equal({ "𝕜" => 1 }, bindings.encode({ "𝕜" => 1 }, t("𝓝")))
    assert_equal({ "𝕜" => 1 }, bindings.decode({ "𝕜" => 1 }, t("𝓝")))
  end

  def test_define_leaves_out_a_constructor_ruby_cannot_name
    bindings = RbLean::Internal::Bindings.new("")
    failures = bindings.define({ "𝓝" => { "ctors" => [{ "name" => "𝕜", "fields" => [] }] } }) { |_| flunk }
    assert_instance_of RbLean::TermError, failures["𝓝"]
    assert_includes failures["𝓝"].message, "𝕜"
  end

  def test_encode_data_bound_elsewhere
    other = RbLean::Internal::Bindings.new("")
    other.define(TYPES) { |_| nil }
    assert_raises(ArgumentError) { @bindings.encode(other["𝕜.Kind"]::Cls.new, t("𝕜.Kind")) }
  end

  def test_round_trip_in_the_shapes_of_derived_to_json
    value = @ty::Proc.new([@ty::Top.new, @ty::Name.new(n: "𝓝", k: @kind::Mod.new), @ty::Tag.new(3)],
                          @named.new(id: 1, label: nil))
    json = { "proc" => [["top", { "name" => { "n" => "𝓝", "k" => "mod" } }, { "tag" => 3 }],
                        { "id" => 1, "label" => nil }] }
    assert_equal json, @bindings.encode(value, t("𝕜.Ty"))
    assert_equal value, @bindings.decode(json, t("𝕜.Ty"))
  end

  def test_decode_omitted_option_field
    assert_equal @named.new(id: 1, label: nil), @bindings.decode({ "id" => 1 }, t("𝕜.Named"))
  end

  def test_decode_containers
    assert_equal [@ty::Top.new, nil], @bindings.decode(["top", nil], t("Prod", t("𝕜.Ty"), t("Option", t("Nat"))))
  end

  def test_vector_as_an_array
    type = t("Vector", t("𝕜.Kind"), t("_"))
    assert_equal %w[mod], @bindings.encode([@kind::Mod.new], type)
    assert_equal [@kind::Mod.new], @bindings.decode(%w[mod], type)
  end

  def test_subtype_as_its_value
    type = t("Subtype", t("𝕜.Kind"))
    assert_equal "mod", @bindings.encode(@kind::Mod.new, type)
    assert_equal @kind::Mod.new, @bindings.decode("mod", type)
  end

  def test_triple_in_lean_notation
    triple = t("Prod", t("Nat"), t("Prod", t("𝕜.Kind"), t("String")))
    json = [1, %w[mod 𝓝]]
    assert_equal json, @bindings.encode([1, @kind::Mod.new, "𝓝"], triple)
    assert_equal json, @bindings.encode([1, [@kind::Mod.new, "𝓝"]], triple)
    assert_equal [1, @kind::Mod.new, "𝓝"], @bindings.decode(json, triple)
  end

  def test_pair_of_a_pair_stays_nested
    pair = t("Prod", t("Prod", t("Nat"), t("Nat")), t("𝕜.Kind"))
    assert_equal [[1, 2], "cls"], @bindings.encode([[1, 2], @kind::Cls.new], pair)
    assert_equal [[1, 2], @kind::Cls.new], @bindings.decode([[1, 2], "cls"], pair)
  end

  def test_type_parameters_take_the_arguments_of_each_use
    @bindings.define({ "Box" => { "fields" => [{ "name" => "x", "type" => { "param" => 0 } }] } }) { |_| nil }
    box = @bindings["Box"]
    assert_equal({ "x" => "cls" }, @bindings.encode(box.new(x: @kind::Cls.new), t("Box", t("𝕜.Kind"))))
    assert_equal box.new(x: @kind::Cls.new), @bindings.decode({ "x" => "cls" }, t("Box", t("𝕜.Kind")))
    assert_equal({ "x" => "NaN" }, @bindings.encode(box.new(x: Float::NAN), t("Box", t("Float"))))
  end

  def test_unexpected_json
    assert_raises(RbLean::Error) { @bindings.decode({ "nope" => 1 }, t("𝕜.Ty")) }
  end

  def test_constructor_that_is_not_a_ruby_constant
    types = { "T" => { "ctors" => [{ "name" => "α", "fields" => [] }] } }
    assert_equal ["T"], RbLean::Internal::Bindings.new("").define(types) { |_| nil }.keys
  end
end
