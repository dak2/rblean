# frozen_string_literal: true

require_relative "../test_helper"

# Against a real Lean. Skipped when no lean is found.
class LeanIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  THEOREM = <<~LEAN
    theorem t (n : Nat) : n + 0 = n := by
      skip
      simp
  LEAN

  # The line from the design doc's measurement: column 34 in characters, 36 in UTF-16.
  EMOJI = %(example : "😀😀" = "a" ++ "b" := by exact rfl\n)

  def setup
    skip "lean not found" unless RealLean.available?
  end

  def teardown
    assert_no_leftover_processes if RealLean.available?
  end

  # A shared server would be faster, but each test owns one so that the
  # leftover-process check covers every path.
  def with_lean(**kw, &) = RbLean.open(timeout: 60, **kw, &)

  # --- the 8 tests carried over from lean_client --------------------------------

  def test_success
    with_lean { |l| assert l.elaborate("theorem a : 2 + 2 = 4 := rfl").success? }
  end

  def test_error_message_and_position
    with_lean do |l|
      r = l.elaborate("example : 1 = 2 := by decide")
      refute r.success?
      assert_match(/\A1:22: error: Tactic `decide` proved/, r.errors.first.to_s)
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

  def test_goals
    with_lean do |l|
      r = l.elaborate(THEOREM)
      assert_equal ["n : Nat\n⊢ n + 0 = n"], r.goals(line: 2, column: 2).map(&:text)
      assert_equal "n + 0 = n", r.goals(line: 2, column: 2).first.target
      assert_equal [], r.goals(line: 1, column: 0)
    end
  end

  def test_hover
    with_lean do |l|
      r = l.elaborate("theorem a : 2 + 2 = 4 := rfl")
      h = r.hover(line: 1, column: 14)
      assert_includes h.markdown, "Nat"
      assert_kind_of RbLean::Span, h.span
    end
  end

  def test_document_reuse
    with_lean do |l|
      source = "theorem g : 2 + 2 = 4 := by\n  sorry\n"
      doc = l.document("Search.lean", source)
      winner = %w[rfl simp decide].find { |tac| doc.update(source.sub("sorry", tac)).elaborate.warnings.empty? }
      assert_equal "rfl", winner
      assert_equal 2, doc.version
    end
  end

  def test_batch
    assert_equal ["42"], RbLean.elaborate("#eval 6 * 7").infos.map(&:text)
    r = RbLean.elaborate("example : 1 = 2 := by decide")
    assert_match(/\A1:22: error:/, r.errors.first.to_s)
    assert_raises(RbLean::NoServerError) { r.goals(line: 1, column: 0) }
  end

  # --- added for 0.1 ------------------------------------------------------------------

  def test_positions_are_characters_and_match_batch
    batch = RbLean.elaborate(EMOJI).errors.map(&:span)
    with_lean do |l|
      server = l.elaborate(EMOJI).errors.map(&:span)
      refute_empty server
      assert_equal 34, batch.first.start.column
      assert_equal batch.map(&:start), server.map(&:start)
    end
  end

  def test_old_result_answers_for_its_own_source
    with_lean do |l|
      r = l.elaborate(THEOREM)
      l.elaborate("example : True := by\n  trivial\n")
      assert_equal ["n : Nat\n⊢ n + 0 = n"], r.goals(line: 2, column: 2).map(&:text)
    end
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

  def test_same_document_from_threads
    with_lean do |l|
      doc = l.document("Shared.lean")
      results = 6.times.map do |i|
        Thread.new { doc.update("#eval #{i}").elaborate }
      end.map(&:value)
      results.each { |r| assert_equal [r.source.split.last], r.infos.map(&:text) }
    end
  end

  def test_timeout_then_keep_using
    with_lean do |l|
      err = assert_raises(RbLean::TimeoutError) { l.elaborate("#eval IO.sleep 5000", timeout: 0.5) }
      assert_equal "elaborate", err.method_name
      assert_equal ["1"], l.elaborate("#eval 1").infos.map(&:text)

      doc = l.document("Slow.lean", "#eval IO.sleep 3000\n#eval 2")
      assert_raises(RbLean::TimeoutError) { doc.elaborate(timeout: 0.3) }
      assert_equal ["2"], doc.elaborate(timeout: 30).infos.map(&:text)
    end
  end

  def test_strict_makes_warnings_errors
    with_lean(strict: true) { |l| refute l.elaborate("theorem s : 1 = 1 := sorry").success? }
    refute RbLean.elaborate("theorem s : 1 = 1 := sorry", strict: true).success?
  end

  def test_version
    with_lean { |l| assert_match(/\A4\.\d+/, l.version) }
  end

  def test_closed
    l = RbLean.open
    r = l.elaborate(THEOREM)
    l.close
    assert_raises(RbLean::ClosedError) { l.elaborate("#eval 1") }
    assert_raises(RbLean::ClosedError) { r.goals(line: 2, column: 2) }
  end

  def test_batch_reports_import_failure
    r = RbLean.elaborate("import Does.Not.Exist\n#eval 1")
    refute r.success?
  end
end
