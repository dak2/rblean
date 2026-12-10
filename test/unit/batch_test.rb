# frozen_string_literal: true

require_relative "../test_helper"

class BatchTest < Minitest::Test
  include RbLeanTestHelper

  def pos(l, c) = RbLean::Position.new(line: l, column: c)
  def span(*a) = RbLean::Span.new(start: pos(a[0], a[1]), stop: pos(a[2], a[3]))

  def setup
    @dir = Dir.mktmpdir("rblean-batch")
  end

  def teardown
    FileUtils.rm_rf(@dir)
  end

  # Runs the block with a fake lean whose body is the given shell script; "$last" is the .lean file.
  def with_lean_script(body, &)
    path = File.join(@dir, "lean")
    File.write(path, "#!/bin/sh\nfor last; do :; done\n#{body}\n")
    File.chmod(0o755, path)
    with_env("PATH" => [@dir, ENV.fetch("PATH", "")].join(File::PATH_SEPARATOR), &)
  end

  def pid_file(name) = File.join(@dir, name)

  def read_pid(name)
    deadline = Time.now + 5
    sleep 0.02 until File.size?(pid_file(name)) || Time.now > deadline
    File.read(pid_file(name)).to_i
  end

  # Not Process.kill(0, pid): an orphan's zombie may linger where nothing reaps it.
  def assert_gone(pid)
    deadline = Time.now + 5
    loop do
      state = `ps -o stat= -p #{pid}`.strip
      return pass if state.empty? || state.start_with?("Z")
      break if Time.now > deadline

      sleep 0.05
    end
    flunk "process #{pid} was left running"
  end

  # Runs the block with Open3.popen3 replaced by hook, which gets the original as its first argument.
  def with_popen3(hook)
    original = Open3.method(:popen3)
    Open3.define_singleton_method(:popen3) { |*args, **opts, &block| hook.(original, *args, **opts, &block) }
    yield
  ensure
    Open3.define_singleton_method(:popen3, original)
  end

  def json(severity, line, column, data, end_pos: nil)
    { "severity" => severity, "pos" => { "line" => line, "column" => column }, "endPos" => end_pos, "data" => data }.to_json
  end

  def test_batch_parse
    out = <<~OUT
      {"severity":"error","pos":{"line":1,"column":22},"endPos":{"line":1,"column":28},"data":"bad"}
      {"severity":"information","pos":{"line":2,"column":0},"endPos":null,"data":"42"}
      not json at all
    OUT
    ms = RbLean::Batch.parse(out)
    assert_equal %i[information error information], ms.map(&:severity)
    assert_equal "not json at all", ms[0].text
    assert_equal span(1, 22, 1, 28), ms[1].span
    assert_equal span(2, 0, 2, 0), ms[2].span
  end

  def test_parse_sorts_like_document
    out = [json("information", 3, 0, "c"), json("error", 1, 4, "a"), json("warning", 1, 4, "b")].join("\n")
    assert_equal %w[a b c], RbLean::Batch.parse(out).map(&:text)
  end

  def test_parse_survives_malformed_json
    out = [
      '{"severity":"error","pos":null,"data":"no pos"}',
      '{"severity":"error","pos":{"line":"1","column":0},"data":"string line"}',
      json("trace", 2, 1, "odd severity"),
      '{"severity":"error","pos":{"line":1',
      "[1, 2]"
    ].join("\n")
    ms = RbLean::Batch.parse(out)
    odd = ms.find { |m| m.text == "odd severity" }
    assert_equal :error, odd.severity
    assert_equal span(2, 1, 2, 1), odd.span
    plain = ms - [odd]
    assert_equal 4, plain.size
    assert(plain.all? { |m| m.severity == :information && m.span == span(1, 0, 1, 0) })
  end

  def test_exception_kills_lean
    with_lean_script("echo $$ > #{pid_file("lean.pid")}\nexec sleep 30") do
      t = Thread.new { RbLean.elaborate("") }
      t.report_on_exception = false
      pid = read_pid("lean.pid")
      t.raise("stop")
      assert_raises(RuntimeError) { assert t.join(5), "elaborate waited for lean" }
      assert_gone pid
    end
  end

  class Interrupted < Exception; end # rubocop:disable Lint/InheritException

  # The interrupt arrives after lean has started and before its output is read: the gap handle_interrupt guards.
  def test_interrupt_right_after_lean_starts_kills_it
    raiser = nil
    hook = lambda do |original, *args, **opts, &block|
      original.(*args, **opts) do |*io|
        target = Thread.current
        read_pid("lean.pid")
        raiser = Thread.new { target.raise(Interrupted) }
        raiser.join
        sleep 0.2
        block.(*io)
      end
    end
    with_lean_script("echo $$ > #{pid_file("lean.pid")}\nexec sleep 30") do
      with_popen3(hook) do
        t = Thread.new { RbLean.elaborate("") }
        t.report_on_exception = false
        assert_raises(Interrupted) { assert t.join(5), "elaborate waited for lean" }
        assert_gone read_pid("lean.pid")
      ensure
        pid = File.size?(pid_file("lean.pid")) && read_pid("lean.pid")
        Process.kill("KILL", pid) if pid&.positive? && `ps -o stat= -p #{pid}`.strip.match?(/\A[^Z]/)
        begin
          t&.join(5)
        rescue Interrupted
          nil
        end
      end
    end
  end

  def test_timeout_kills_the_whole_group
    # Like lake env: the child that runs lean only waits for it.
    with_lean_script("sleep 30 & echo $! > #{pid_file("child.pid")}\nwait") do
      started = RbLean::Internal::Deadline.now
      error = assert_raises(RbLean::TimeoutError) { RbLean.elaborate("", timeout: 0.5) }
      assert_equal "elaborate", error.method_name
      assert_operator RbLean::Internal::Deadline.now - started, :<, 5
      assert_gone read_pid("child.pid")
    end
  end

  def test_timeout_covers_output_held_open_by_a_leftover_process
    # The leftover is outside the group, so only the deadline can end the read.
    stray = pid_file("stray.pid")
    # The pid is written after setsid, so lean exits only once the leftover has left the group.
    with_lean_script("setsid sh -c 'echo $$ > #{stray}; exec sleep 30' &\nuntil [ -s #{stray} ]; do sleep 0.01; done") do
      skip "setsid not available" unless system("command -v setsid >/dev/null 2>&1")
      started = RbLean::Internal::Deadline.now
      assert_raises(RbLean::TimeoutError) { RbLean.elaborate("", timeout: 0.5) }
      assert_operator RbLean::Internal::Deadline.now - started, :<, 5
    ensure
      pid = read_pid("stray.pid") if File.exist?(pid_file("stray.pid"))
      Process.kill("KILL", pid) if pid&.positive?
    end
  end

  def test_leftover_process_in_the_group_does_not_hold_up_the_result
    line = json("information", 1, 0, "42")
    with_lean_script("sleep 30 & echo $! > #{pid_file("stray.pid")}\necho '#{line}'") do
      started = RbLean::Internal::Deadline.now
      assert_equal ["42"], RbLean.elaborate("").infos.map(&:text)
      assert_operator RbLean::Internal::Deadline.now - started, :<, 5
      assert_gone read_pid("stray.pid")
    end
  end

  def test_failed_exit_without_errors_reports_stderr
    with_lean_script("echo 'error: unknown package' >&2\nexit 1") do
      r = RbLean.elaborate("")
      refute r.success?
      assert_equal ["error: unknown package"], r.errors.map(&:text)
    end
  end

  def test_failed_exit_without_stderr_reports_status_not_stdout
    with_lean_script("echo '#{json("warning", 1, 0, "w")}'\nexit 3") do
      r = RbLean.elaborate("")
      assert_equal ["w"], r.warnings.map(&:text)
      assert_equal 1, r.errors.size
      assert_match(/\Alean exited with .*exit 3/, r.errors.first.text)
    end
  end

  def test_failed_exit_with_errors_adds_nothing
    with_lean_script("echo '#{json("error", 1, 0, "bad")}'\necho noise >&2\nexit 1") do
      assert_equal ["bad"], RbLean.elaborate("").errors.map(&:text)
    end
  end

  def test_invalid_utf8_is_rejected_like_document
    assert_raises(ArgumentError) { RbLean.elaborate("bad \xff error") }
    path = File.join(@dir, "Bad.lean")
    File.binwrite(path, "bad \xff error")
    assert_raises(ArgumentError) { RbLean.elaborate_file(path) }
  end

  def test_unconvertible_source_is_rejected_like_document
    assert_raises(ArgumentError) { RbLean.elaborate("\x81".b.force_encoding(Encoding::Windows_1252)) }
  end

  # Under a C locale File.read and string literals tag UTF-8 text as US-ASCII.
  def test_us_ascii_source_is_read_as_utf8
    copy = File.join(@dir, "copy.lean")
    with_lean_script("cp \"$last\" #{copy}") do
      source = "-- 𝕜\n".b.force_encoding(Encoding::US_ASCII)
      assert_equal source, RbLean.elaborate(source).source
      assert_equal "-- 𝕜\n".b, File.binread(copy)
    end
  end

  def test_source_is_written_as_utf8
    copy = File.join(@dir, "copy.lean")
    with_lean_script("cp \"$last\" #{copy}") do
      source = "-- éあ𝕜\n".encode(Encoding::EUC_JP, undef: :replace)
      r = RbLean.elaborate(source)
      assert_equal source.encode(Encoding::UTF_8).b, File.binread(copy)
      assert_equal source, r.source
      RbLean.elaborate("-- 𝕜\n".b)
      assert_equal "-- 𝕜\n".b, File.binread(copy)
    end
  end

  def test_elaborate_file_passes_the_file_and_strict
    path = File.join(@dir, "Mine.lean")
    File.write(path, "#eval 1\n")
    args = File.join(@dir, "args")
    with_lean_script("printf '%s\\n' \"$@\" > #{args}") do
      r = RbLean.elaborate_file(path, strict: true)
      assert r.success?
      assert_equal "#eval 1\n", r.source
      assert_equal ["--json", *RbLean::Server::STRICT_ARGS, path], File.readlines(args, chomp: true)
    end
  end
end
