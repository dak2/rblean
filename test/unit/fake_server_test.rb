# frozen_string_literal: true

require_relative "../test_helper"

# Server / Document / Protocol against the fake LSP server in test/support.
class FakeServerTest < Minitest::Test
  include RbLeanTestHelper

  def teardown
    assert_no_leftover_processes
    cleanup_fake_dirs
  end

  def open_fake(mode = "normal", **kw, &)
    RbLean.open(lean: fake_lean(mode), timeout: 10, **kw, &)
  end

  def test_elaborate_and_messages_in_character_columns
    open_fake do |s|
      r = s.elaborate("ok\n😀😀 error here\n")
      assert_equal 1, r.errors.size
      m = r.errors.first
      assert_equal [2, 3], [m.line, m.column]
      assert_equal RbLean::Position.new(line: 2, column: 8), m.span.stop
      refute r.success?
      assert s.elaborate("fine").success?
    end
  end

  def test_goals_and_hover_convert_positions
    open_fake do |s|
      r = s.elaborate("😀😀 x\n")
      # column 3 (characters) is 5 in UTF-16
      assert_equal ["x : Nat\n⊢ 0:5"], r.goals(line: 1, column: 3).map(&:text)
      h = r.hover(line: 1, column: 3)
      assert_equal "at 0:5", h.markdown
      assert_equal RbLean::Position.new(line: 1, column: 3), h.span.start
      assert_equal RbLean::Position.new(line: 1, column: 4), h.span.stop
    end
  end

  def test_old_result_is_answered_for_its_own_source
    open_fake do |s|
      first = s.elaborate("error\n")
      s.elaborate("😀 fine\n")
      # The scratch document now holds the second text; asking the first
      # result sends its text again.
      assert_equal ["x : Nat\n⊢ 0:1"], first.goals(line: 1, column: 1).map(&:text)
    end
  end

  def test_document_update_and_version
    open_fake do |s|
      doc = s.document("Foo.lean", "error")
      assert_equal 1, doc.version
      refute doc.elaborate.success?
      assert doc.update("fine").elaborate.success?
      assert_equal 2, doc.version
      assert_same doc, s.document("Foo.lean")
      assert_equal [doc], s.documents
      assert_match %r{\Afile:///.*/Foo\.lean\z}, doc.uri
      doc.close
      assert_empty s.documents
      assert_raises(RbLean::ClosedError) { doc.elaborate }
    end
  end

  def test_diagnostics_without_version_belong_to_latest
    open_fake("noversion") do |s|
      assert_equal 1, s.elaborate("error").errors.size
      assert_equal 0, s.elaborate("fine").errors.size
    end
  end

  def test_stale_diagnostics_are_dropped
    open_fake("stale") do |s|
      doc = s.document("A.lean", "fine")
      doc.elaborate
      r = doc.update("still fine").elaborate
      assert_empty r.messages
    end
  end

  def test_requests_from_the_server_are_answered
    open_fake("server_request") do |s|
      r = s.elaborate("fine")
      assert_equal ["client answered"], r.infos.map(&:text)
    end
  end

  def test_crash_raises_server_crashed_with_stderr_and_status
    s = RbLean.open(lean: fake_lean("crash"), timeout: 10)
    err = assert_raises(RbLean::ServerCrashed) { s.elaborate("x") }
    assert_includes err.stderr, "boom"
    assert_equal 3, err.status.exitstatus
    # Later calls raise the same.
    assert_raises(RbLean::ServerCrashed) { s.elaborate("x") }
  ensure
    s&.close
  end

  def test_timeout_cancels_and_replaces_the_scratch_document
    open_fake("slow", timeout: 0.3) do |s|
      first_uri = s.instance_variable_get(:@scratch_pool).pop.tap { |d| s.instance_variable_get(:@scratch_pool).push(d) }.uri
      err = assert_raises(RbLean::TimeoutError) { s.elaborate("x") }
      assert_equal "elaborate", err.method_name
      assert_in_delta 0.3, err.seconds
      second = s.instance_variable_get(:@scratch_pool).pop
      refute_equal first_uri, second.uri
      s.instance_variable_get(:@scratch_pool).push(second)
      # The server keeps working after a timeout.
      assert_raises(RbLean::TimeoutError) { s.elaborate("y", timeout: 0.1) }
    end
  end

  def test_document_timeout_resends_next_time
    open_fake("slow", timeout: 0.2) do |s|
      doc = s.document("D.lean", "x")
      assert_raises(RbLean::TimeoutError) { doc.elaborate }
      assert_equal 1, doc.version
      assert_raises(RbLean::TimeoutError) { doc.elaborate }
      assert_equal 2, doc.version, "the same text is sent again with a new version"
    end
  end

  def test_closed_server
    s = RbLean.open(lean: fake_lean)
    r = s.elaborate("x")
    s.close
    s.close # idempotent
    assert s.closed?
    assert_raises(RbLean::ClosedError) { s.elaborate("x") }
    assert_raises(RbLean::ClosedError) { r.goals(line: 1, column: 0) }
  end

  def test_block_form_closes_on_exception
    server = nil
    assert_raises(RuntimeError) do
      RbLean.open(lean: fake_lean) do |s|
        server = s
        raise "boom"
      end
    end
    assert server.closed?
  end

  def test_parallel_elaborate_with_scratch_pool
    open_fake(scratch: 3) do |s|
      results = 12.times.map do |i|
        Thread.new { s.elaborate(i.even? ? "error #{i}" : "fine #{i}") }
      end.map(&:value)
      results.each_with_index do |r, i|
        assert_equal "#{i.even? ? "error" : "fine"} #{i}", r.source
        assert_equal i.even?, !r.success?
      end
    end
  end

  def test_same_document_from_many_threads_is_serialized
    open_fake do |s|
      doc = s.document("Shared.lean", "")
      results = 20.times.map do |i|
        Thread.new { [i, doc.update(i.even? ? "error" : "fine").elaborate] }
      end.map(&:value)
      results.each do |_, r|
        assert_equal r.source == "error", !r.success?
      end
    end
  end

  def test_fork_is_detected
    skip "fork not available" unless Process.respond_to?(:fork)

    open_fake do |s|
      rd, wr = IO.pipe
      pid = fork do
        rd.close
        begin
          s.elaborate("x")
          wr.write("no error")
        rescue RbLean::ClosedError
          wr.write("closed")
        end
        wr.close
        exit!(0)
      end
      wr.close
      Process.wait(pid)
      assert_equal "closed", rd.read
      assert s.elaborate("fine").success?, "the parent keeps working"
    end
  end
end
