# frozen_string_literal: true

require_relative "../../test_helper"
require "rbconfig"

class ChildProcessTest < Minitest::Test
  class RaisingLogger
    def initialize(error) = @error = error

    def info(_message) = raise(@error)
  end

  def spawn(script, logger: nil)
    RbLean::Internal::ChildProcess.new([RbConfig.ruby, "-e", script], chdir: Dir.pwd, logger:)
  end

  def test_exit_status_and_stderr_tail
    process = spawn('$stderr.write("boom"); exit 3')
    assert_equal 3, process.status(timeout: 5).exitstatus
    assert_equal "boom", process.stderr_tail
  end

  def test_large_stderr_does_not_block_and_keeps_the_tail
    process = spawn('$stderr.write("x" * 200_000 + "end"); exit 0')
    assert process.status(timeout: 5)&.success?
    tail = process.stderr_tail
    assert_equal RbLean::Internal::ChildProcess::STDERR_TAIL, tail.bytesize
    assert tail.end_with?("end")
  end

  def test_terminate_stops_a_process_that_ignores_stdin
    process = spawn("sleep 30")
    process.terminate(grace: 0, term_grace: 1)
    refute_nil process.status(timeout: 0)
  end

  def test_logger_errors_do_not_stop_draining_stderr
    [RuntimeError, IOError].each do |error|
      process = spawn('$stderr.write("x" * 200_000 + "end"); exit 0', logger: RaisingLogger.new(error))
      assert process.status(timeout: 5)&.success?, "child failed when the logger raised #{error}"
      assert process.stderr_tail.end_with?("end"), "tail lost when the logger raised #{error}"
    end
  end

  def test_terminate_lets_a_process_exit_on_stdin_eof
    process = spawn("$stdin.read; exit 0")
    process.terminate(grace: 5, term_grace: 1)
    assert process.status(timeout: 0)&.success?
  end

  def test_runs_a_lone_executable_path_containing_spaces
    Dir.mktmpdir do |dir|
      path = File.join(dir, "with space", "lean")
      FileUtils.mkdir_p(File.dirname(path))
      File.write(path, "#!/bin/sh\nexit 7\n", perm: 0o755)
      process = RbLean::Internal::ChildProcess.new([path], chdir: dir)
      assert_equal 7, process.status(timeout: 5)&.exitstatus
    ensure
      process&.terminate(grace: 1, term_grace: 1)
    end
  end
end
