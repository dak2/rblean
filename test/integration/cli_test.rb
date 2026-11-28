# frozen_string_literal: true

require_relative "../test_helper"
require "rblean/cli"
require "stringio"

class CLITest < Minitest::Test
  include RbLeanTestHelper

  def run_cli(*argv)
    out = StringIO.new
    err = StringIO.new
    code = RbLean::CLI.start(argv, out:, err:)
    [code, out.string, err.string]
  end

  def teardown
    assert_no_leftover_processes
    cleanup_fake_dirs
  end

  def test_usage_errors_exit_2
    assert_equal 2, run_cli.first
    assert_equal 2, run_cli("bogus").first
    assert_equal 2, run_cli("check").first, "check needs -d"
    assert_equal 2, run_cli("goals", "nofile").first
    assert_equal 2, run_cli("--nope").first
    assert_equal 0, run_cli("--help").first
  end

  def test_toolchain_missing_exits_3
    code, _, err = run_cli("version", "--lean", "/nonexistent/lean")
    assert_equal 3, code
    assert_match(/not found/, err)
  end

  def test_check_on_non_project_exits_3
    Dir.mktmpdir { |d| assert_equal 3, run_cli("check", "-d", d).first }
  end

  def test_goals_with_fake_server
    Dir.mktmpdir do |d|
      file = File.join(d, "A.lean")
      File.write(file, "😀 x\n")
      code, out, = run_cli("goals", "--lean", fake_lean, "#{file}:1:1")
      assert_equal 0, code
      assert_equal "x : Nat\n⊢ 0:2\n", out

      File.write(file, "error\n")
      code, out, err = run_cli("goals", "--json", "--lean", fake_lean, "#{file}:1:0")
      assert_equal 1, code
      assert_equal ["x : Nat\n⊢ 0:0"], JSON.parse(out)["goals"]
      assert_empty err
    end
  end

  def test_goals_with_real_lean
    skip "lean not found" unless RealLean.available?

    Dir.mktmpdir do |d|
      file = File.join(d, "T.lean")
      File.write(file, "theorem t (n : Nat) : n + 0 = n := by\n  skip\n  simp\n")
      code, out, = run_cli("goals", "#{file}:2:2")
      assert_equal 0, code
      assert_equal "n : Nat\n⊢ n + 0 = n\n", out
    end
  end

  def test_version
    skip "lean not found" unless RealLean.available?

    code, out, = run_cli("version")
    assert_equal 0, code
    assert_match(/\Arblean #{Regexp.escape(RbLean::VERSION)}\nLean \d/, out)
  end
end
