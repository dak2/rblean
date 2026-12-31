# frozen_string_literal: true

require_relative "../test_helper"
require_relative "../support/fake_lean"
require_relative "../support/lake_project"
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
    assert_equal 2, run_cli("goals", "nofile").first
    assert_equal 2, run_cli("axioms", "nofile", "t").first
    assert_equal 2, run_cli("--nope").first
    assert_equal 0, run_cli("--help").first
  end

  def test_toolchain_missing_exits_3
    code, _, err = with_env("PATH" => "", "HOME" => Dir.tmpdir, "ELAN_HOME" => nil) { run_cli("version") }
    assert_equal 3, code
    assert_match(/not found/, err)
  end

  def test_check_on_non_project_exits_3
    Dir.mktmpdir { |d| assert_equal 3, run_cli("check", "-d", d).first }
  end

  def test_goals_with_fake_server
    Dir.mktmpdir do |d|
      file = File.join(d, "A.lean")
      File.write(file, "𝕜 x\n")
      code, out, = with_fake_lean { run_cli("goals", "#{file}:1:1") }
      assert_equal 0, code
      assert_equal "x : Nat\n⊢ 0:2\n", out

      File.write(file, "error\n")
      code, out, err = with_fake_lean { run_cli("goals", "--json", "#{file}:1:1") }
      assert_equal 1, code
      assert_equal ["x : Nat\n⊢ 0:1"], JSON.parse(out)["goals"]
      assert_empty err
    end
  end

  def test_goals_with_real_lean
    skip "lean not found" unless lean_available?

    Dir.mktmpdir do |d|
      file = File.join(d, "T.lean")
      File.write(file, "theorem t (n : Nat) : n + 0 = n := by\n  skip\n  simp\n")
      code, out, = run_cli("goals", "#{file}:2:2")
      assert_equal 0, code
      assert_equal "n : Nat\n⊢ n + 0 = n\n", out
      assert_equal [0, "no tactic here\n"], run_cli("goals", "#{file}:1:0")[0, 2]
    end
  end

  def test_axioms_with_real_lean
    skip "lean not found" unless lean_available?

    Dir.mktmpdir do |d|
      file = File.join(d, "T.lean")
      File.write(file, "open Classical\ntheorem 𝕜 (p : Prop) : p ∨ ¬p := em p\ntheorem 𝓝 : True := trivial\n")
      code, out, = run_cli("axioms", file, "𝕜")
      assert_equal 0, code
      assert_equal "propext\nClassical.choice\nQuot.sound\n", out

      assert_equal [0, "no axioms\n"], run_cli("axioms", file, "𝓝")[0, 2]

      code, _, err = run_cli("axioms", file, "nope")
      assert_equal 2, code
      assert_includes err, "nope"

      assert_equal [0, "𝕜: propext, Classical.choice, Quot.sound\n𝓝: no axioms\n"], run_cli("axioms", file)[0, 2]
      File.write(file, "theorem 𝕜 : 1 = 2 := sorry\n")
      assert_equal [1, "𝕜: sorryAx\n"], run_cli("axioms", file)[0, 2]
      assert_equal [1, "sorryAx\n"], run_cli("axioms", file, "𝕜")[0, 2]
      File.write(file, "axiom 𝔸 : 1 = 2\ntheorem 𝕜 : 1 = 2 := 𝔸\n")
      assert_equal [1, "𝔸\n"], run_cli("axioms", file, "𝕜")[0, 2]
      assert_equal 1, run_cli("axioms", file).first
      File.write(file, "example : 1 = 2 := sorry\n")
      assert_equal [1, "example: sorryAx\n"], run_cli("axioms", file)[0, 2]
      File.write(file, "theorem 𝕜 : 1 := 1\ntheorem 𝓝 : 2 := 2\n")
      code, _, err = run_cli("axioms", file)
      assert_equal 1, code
      assert_match(/\A#{Regexp.escape(file)}:1:12: error: .*^#{Regexp.escape(file)}:2:12: error: /m, err)
      File.write(file, "")
      assert_equal [0, "no declarations\n"], run_cli("axioms", file)[0, 2]
    end
  end

  def test_axioms_in_a_project_file
    skip "lean not found" unless lean_available?

    dir = File.join(LakeProject.path, "Demo")
    FileUtils.mkdir_p(dir)
    File.write(File.join(dir, "𝕜.lean"), "instance : Inhabited Nat := ⟨sorry⟩\n")
    # Not -d: the project defaults to the working directory.
    code, out, = Dir.chdir(LakeProject.path) { run_cli("axioms", "Demo/𝕜.lean") }
    assert_equal [1, "instInhabitedNat_demo: sorryAx\n"], [code, out]
  ensure
    FileUtils.rm_rf(dir) if dir
  end

  def test_version
    skip "lean not found" unless lean_available?

    %w[version --version -v].each do |arg|
      code, out, = run_cli(arg)
      assert_equal 0, code
      assert_match(/\Arblean #{Regexp.escape(RbLean::VERSION)}\nLean \(version \d/, out)
    end
  end
end
