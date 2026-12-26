# frozen_string_literal: true

require_relative "../test_helper"
require_relative "../support/fake_lean"

class FakeServerTest < Minitest::Test
  include RbLeanTestHelper

  def teardown
    assert_no_leftover_processes
    cleanup_fake_dirs
  end

  def start_fake(mode = "normal", **kw, &)
    with_fake_lean(mode) { RbLean.start(timeout: 10, **kw, &) }
  end

  def test_elaborate_and_messages_in_character_columns
    start_fake do |s|
      r = s.elaborate("ok\n𝕜𝕜 error here\n")
      assert_equal 1, r.errors.size
      m = r.errors.first
      assert_equal [2, 3], [m.line, m.column]
      assert_equal RbLean::Position.new(line: 2, column: 8), m.span.stop
      refute r.success?
      assert s.elaborate("fine").success?
    end
  end

  def test_axioms_raises_for_output_it_cannot_read
    start_fake("unknown_axioms") do |s|
      assert_match(/'t' uses sorryAx/, assert_raises(RbLean::Error) { s.axioms("t", "fine") }.message)
    end
  end

  def test_diagnostics_without_version_belong_to_latest
    start_fake("noversion") do |s|
      assert_equal 1, s.elaborate("error").errors.size
      assert_equal 0, s.elaborate("fine").errors.size
    end
  end

  def test_requests_from_the_server_are_answered
    start_fake("server_request") do |s|
      r = s.elaborate("fine")
      assert_equal ["client answered"], r.infos.map(&:text)
    end
  end

  def test_crash_raises_server_crashed_with_stderr_and_status
    s = with_fake_lean("crash") { RbLean.start(timeout: 10) }
    err = assert_raises(RbLean::ServerCrashed) { s.elaborate("x") }
    assert_includes err.stderr, "boom"
    assert_equal 3, err.status.exitstatus
    assert_raises(RbLean::ServerCrashed) { s.elaborate("x") }
  ensure
    s&.close
  end

  def test_next_call_after_a_crash_starts_a_new_lean
    s = with_fake_lean("crash_once") { RbLean.start(timeout: 10) }
    doc = s.document("a.lean")
    assert_raises(RbLean::ServerCrashed) { doc.elaborate("x") }
    assert_equal ["found error"], doc.elaborate("error").errors.map(&:text)
    assert_equal ["found error"], s.elaborate("error").errors.map(&:text)
  ensure
    s&.close
  end

  def test_timeout_cancels_and_replaces_the_scratch_document
    start_fake("slow") do |s|
      first_uri = s.instance_variable_get(:@scratch_pool).pop.tap { |d| s.instance_variable_get(:@scratch_pool).push(d) }.uri
      err = assert_raises(RbLean::TimeoutError) { s.elaborate("x", timeout: 0.3) }
      assert_equal "elaborate", err.method_name
      assert_in_delta 0.3, err.seconds
      second = s.instance_variable_get(:@scratch_pool).pop
      refute_equal first_uri, second.uri
      s.instance_variable_get(:@scratch_pool).push(second)
      assert_raises(RbLean::TimeoutError) { s.elaborate("y", timeout: 0.1) }
    end
  end

  def test_timeout_applies_while_the_server_is_not_reading
    start_fake("deaf") do |s|
      call = Thread.new { s.elaborate("x" * 1_000_000, timeout: 0.3) }
      call.report_on_exception = false
      err = assert_raises(RbLean::TimeoutError) { call.join(1.5)&.value or flunk("elaborate outlived its timeout") }
      assert_equal "elaborate", err.method_name
      assert_in_delta 0.3, err.seconds
    ensure
      call&.kill
    end
  end

  def test_timeout_covers_waiting_for_a_scratch_document
    start_fake("slow") do |s|
      busy = Thread.new { s.elaborate("x", timeout: 3) }
      busy.report_on_exception = false
      sleep 0.2
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      err = assert_raises(RbLean::TimeoutError) { s.elaborate("y", timeout: 0.3) }
      assert_operator Process.clock_gettime(Process::CLOCK_MONOTONIC) - started, :<, 1.0
      assert_equal "elaborate", err.method_name
      assert_in_delta 0.3, err.seconds
    ensure
      begin
        busy&.join
      rescue RbLean::TimeoutError
        nil
      end
    end
  end

  def test_interrupt_while_elaborating_replaces_the_scratch_document
    interrupted = Class.new(StandardError)
    start_fake("slow") do |s|
      pool = s.instance_variable_get(:@scratch_pool)
      first = pool.pop.tap { |d| pool.push(d) }
      call = Thread.new { s.elaborate("x", timeout: 5) }
      call.report_on_exception = false
      sleep 0.2
      call.raise(interrupted)
      assert_raises(interrupted) { call.join }
      assert_equal 1, pool.size
      refute_equal first.uri, pool.pop.tap { |d| pool.push(d) }.uri
      assert_raises(RbLean::TimeoutError) { s.elaborate("y", timeout: 0.2) }
    end
  end

  def test_closed_server
    s = with_fake_lean { RbLean.start }
    s.elaborate("x")
    s.close
    s.close
    assert s.closed?
    assert_raises(RbLean::ClosedError) { s.elaborate("x") }
  end

  def test_block_form_closes_on_exception
    server = nil
    assert_raises(RuntimeError) do
      with_fake_lean do
        RbLean.start do |s|
          server = s
          raise "boom"
        end
      end
    end
    assert server.closed?
  end

  def test_parallel_elaborate_with_scratch_pool
    start_fake(scratch: 3) do |s|
      results = 12.times.map do |i|
        Thread.new { s.elaborate(i.even? ? "error #{i}" : "fine #{i}") }
      end.map(&:value)
      results.each_with_index do |r, i|
        assert_equal "#{i.even? ? "error" : "fine"} #{i}", r.source
        assert_equal i.even?, !r.success?
      end
    end
  end

  def test_fork_is_detected
    skip "fork not available" unless Process.respond_to?(:fork)

    start_fake do |s|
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
