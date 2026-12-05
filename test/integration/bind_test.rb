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

  def test_function
    source = <<~LEAN
      def 𝕜 (s : String) (n : Nat) : List String := List.replicate n s
    LEAN
    RbLean.open(timeout: 60) do |l|
      assert_equal 6, l.bind("Nat.gcd", "").(12, 18)
      assert_equal ["𝓝\"\\\n", "𝓝\"\\\n"], l.bind("𝕜", source).("𝓝\"\\\n", 2)
    end
  end

  def test_wrong_number_of_arguments
    RbLean.open(timeout: 60) do |l|
      gcd = l.bind("Nat.gcd", "")
      err = assert_raises(ArgumentError) { gcd.(12) }
      assert_equal "wrong number of arguments (given 1, expected 2)", err.message
    end
  end

  def test_argument_of_another_type
    RbLean.open(timeout: 60) do |l|
      gcd = l.bind("Nat.gcd", "")
      assert_raises(ArgumentError) { gcd.("𝕜", 18) }
    end
  end

  def test_polymorphic_function
    RbLean.open(timeout: 60) do |l|
      err = assert_raises(ArgumentError) { l.bind("List.length", "") }
      assert_includes err.message, "polymorphic"
    end
  end

  def test_unknown_name
    RbLean.open(timeout: 60) do |l|
      err = assert_raises(ArgumentError) { l.bind("𝕜", "") }
      assert_includes err.message, "𝕜"
    end
  end
end
