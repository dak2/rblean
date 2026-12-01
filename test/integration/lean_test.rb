# frozen_string_literal: true

require_relative "../test_helper"
require_relative "../support/real_lean"
require_relative "../support/fake_lean"

class LeanIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  THEOREM = <<~LEAN
    theorem t (n : Nat) : n + 0 = n := by
      skip
      simp
  LEAN

  def setup
    skip "lean not found" unless RealLean.available?
  end

  def teardown
    assert_no_leftover_processes if RealLean.available?
  end

  # Not a shared server: each test must leave no process behind.
  def with_lean(**kw, &) = RbLean.open(timeout: 60, **kw, &)

  def test_goals
    with_lean do |l|
      doc = l.document("T.lean")
      assert_equal [RbLean::Goal.new(text: "n : Nat\n⊢ n + 0 = n")], doc.goals(THEOREM, line: 2, column: 2)
      assert_equal [], doc.goals(THEOREM, line: 3, column: 6)
      assert_nil doc.goals(THEOREM, line: 1, column: 0)
    end
  end

  def test_term_goal
    with_lean do |l|
      source = "example (𝕜 : Type) (x : 𝕜) : x = x := rfl"
      assert_equal RbLean::Goal.new(text: "𝕜 : Type\nx : 𝕜\n⊢ x = x"), l.document("T.lean").term_goal(source, line: 1, column: 40)
    end
  end

  def test_hover
    with_lean do |l|
      doc = l.document("T.lean")
      assert_includes doc.hover("theorem a : 2 + 2 = 4 := rfl", line: 1, column: 25), "rfl"
      assert_nil doc.hover("theorem a : 2 + 2 = 4 := rfl\n\n", line: 2, column: 0)
    end
  end

  def test_definition
    with_lean do |l|
      doc = l.document("T.lean")
      source = "theorem 𝕜 : True := trivial\nexample : True := 𝕜\n"
      span = RbLean::Span.new(start: RbLean::Position.new(line: 1, column: 8), stop: RbLean::Position.new(line: 1, column: 9))
      assert_equal [RbLean::Location.new(uri: doc.uri, span:)], doc.definition(source, line: 2, column: 18)

      prelude = doc.definition(source, line: 1, column: 20).first
      assert_match %r{/Init/.+\.lean\z}, prelude.uri
      assert_operator prelude.span.start.line, :>, 1
    end
  end

  def test_success
    with_lean { |l| assert l.elaborate("theorem a : 2 + 2 = 4 := rfl").success? }
  end

  def test_error_message_and_position
    with_lean do |l|
      r = l.elaborate("example : 1 = 2 := by decide")
      refute r.success?
      e = r.errors.first
      assert_equal [1, 22], [e.line, e.column]
      assert_match(/\ATactic `decide` proved/, e.text)
    end
  end

  def test_sorry_is_a_warning
    with_lean do |l|
      r = l.elaborate("theorem s : 1 = 1 := sorry")
      assert r.success?
      assert_equal ["declaration uses `sorry`"], r.warnings.map(&:text)
    end
  end

  def test_eval_info
    with_lean { |l| assert_equal ["42"], l.elaborate("#eval 6 * 7").infos.map(&:text) }
  end

  def test_parallel_elaborate
    with_lean(scratch: 3) do |l|
      results = 6.times.map do |i|
        Thread.new { l.elaborate("theorem p#{i} : #{i} + 1 = #{i + 1} := rfl\n#eval #{i}") }
      end.map(&:value)
      results.each_with_index do |r, i|
        assert r.success?
        assert_equal [i.to_s], r.infos.map(&:text)
      end
    end
  end

  def test_timeout_then_keep_using
    with_lean do |l|
      err = assert_raises(RbLean::TimeoutError) { l.elaborate("#eval IO.sleep 5000", timeout: 0.5) }
      assert_equal "elaborate", err.method_name
      assert_equal ["1"], l.elaborate("#eval 1").infos.map(&:text)
    end
  end

  def test_strict_makes_warnings_errors
    with_lean(strict: true) { |l| refute l.elaborate("theorem s : 1 = 1 := sorry").success? }
  end

  def test_closed
    l = RbLean.open
    l.elaborate(THEOREM)
    l.close
    assert_raises(RbLean::ClosedError) { l.elaborate("#eval 1") }
  end
end
