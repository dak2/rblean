# frozen_string_literal: true

require_relative "../test_helper"
require_relative "../support/fake_lean"
require_relative "../support/lake_project"

class BatchIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  THEOREM = <<~LEAN
    theorem t (n : Nat) : n + 0 = n := by
      skip
      simp
  LEAN

  MATH = "example (𝕜 : Type) (x : 𝕜) : x = x := by exact foo\n"

  def setup
    skip "lean not found" unless RealLean.available?
  end

  def teardown
    assert_no_leftover_processes if RealLean.available?
  end

  # Not a shared server: each test must leave no process behind.
  def with_lean(**kw, &) = RbLean.open(timeout: 60, **kw, &)

  def test_batch
    assert_equal ["42"], RbLean.elaborate("#eval 6 * 7").infos.map(&:text)
    r = RbLean.elaborate("example : 1 = 2 := by decide")
    assert_equal [1, 22], [r.errors.first.line, r.errors.first.column]
  end

  def test_positions_are_characters_and_match_batch
    batch = RbLean.elaborate(MATH).errors.map(&:span)
    with_lean do |l|
      server = l.elaborate(MATH).errors.map(&:span)
      refute_empty server
      assert_equal 47, batch.first.start.column
      assert_equal batch, server
    end
  end

  def test_multi_line_spans_match_batch
    source = "theorem u (n : Nat) : n + 0 = n := by\n  skip\n"
    batch = RbLean.elaborate(source).errors.map(&:span)
    with_lean do |l|
      assert_equal 2, batch.first.stop.line
      assert_equal batch, l.elaborate(source).errors.map(&:span)
    end
  end

  def test_batch_reports_import_failure
    r = RbLean.elaborate("import Does.Not.Exist\n#eval 1")
    refute r.success?
  end

  def test_strict_makes_warnings_errors
    refute RbLean.elaborate("theorem s : 1 = 1 := sorry", strict: true).success?
  end

  def test_batch_in_project
    r = RbLean.elaborate("import Demo\n#eval hello", project: LakeProject.path)
    assert_equal ["\"world\""], r.infos.map(&:text)
  end

  def test_timeout_in_project_kills_lean_too
    assert_raises(RbLean::TimeoutError) do
      RbLean.elaborate("#eval IO.sleep 10000", project: LakeProject.path, timeout: 1)
    end
    # Not assert_no_leftover_processes: an orphaned lean is no longer our descendant.
    sleep 0.5
    refute system("pgrep", "-f", "RbLeanBatch.lean", out: File::NULL), "lean outlived the killed lake"
  end
end
