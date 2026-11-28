# frozen_string_literal: true

require_relative "../test_helper"
require "open3"

class LakeIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  def self.project
    @project ||= begin
      dir = Dir.mktmpdir("rblean-lake")
      File.write(File.join(dir, "lakefile.toml"), <<~TOML)
        name = "demo"
        defaultTargets = ["Demo"]

        [[lean_lib]]
        name = "Demo"
      TOML
      File.write(File.join(dir, "lean-toolchain"), "leanprover/lean4:v#{RealLean.toolchain.version}\n")
      File.write(File.join(dir, "Demo.lean"), "def hello := \"world\"\ntheorem two : 1 + 1 = 2 := rfl\n")
      out, status = Open3.capture2e(RealLean.toolchain.lake || "lake", "build", chdir: dir)
      raise "lake build failed: #{out}" unless status.success?

      Minitest.after_run { FileUtils.rm_rf(dir) }
      dir
    end
  end

  def setup
    skip "lean not found" unless RealLean.available?
    skip "lake not found" unless RealLean.toolchain.lake
  end

  def teardown
    assert_no_leftover_processes if RealLean.available?
  end

  def test_lake_serve_imports_project_modules
    RbLean.open(project: self.class.project) do |l|
      r = l.elaborate("import Demo\n#eval hello")
      assert_equal ["\"world\""], r.infos.map(&:text)
      doc = l.open_file(File.join(self.class.project, "Demo.lean"))
      assert_equal "Demo.lean", doc.name
      assert doc.elaborate.success?
    end
  end

  def test_batch_in_project
    r = RbLean.elaborate("import Demo\n#eval hello", project: self.class.project)
    assert_equal ["\"world\""], r.infos.map(&:text)
  end

  def test_check_not_a_project
    Dir.mktmpdir do |d|
      assert_raises(RbLean::CheckerUnavailable) { RbLean.check(project: d) }
    end
  end

  def test_check_accepts_and_rejects
    skip "set RBLEAN_TEST_CHECK=1 to run lake check" unless ENV["RBLEAN_TEST_CHECK"] == "1"
    skip "lake check needs Linux" unless RUBY_PLATFORM.include?("linux")
    skip "lake check needs bwrap" unless system("command -v bwrap > /dev/null 2>&1")

    help, = Open3.capture2e(RealLean.toolchain.lake, "check", "--help")
    if help.include?("unknown command")
      err = assert_raises(RbLean::CheckerUnavailable) { RbLean.check(project: self.class.project) }
      assert_match(/no `check` command/, err.message)
      return
    end

    report = RbLean.check(project: self.class.project)
    assert report.success?, report.raw.inspect
    if report.raw.key?("report")
      assert report.sandboxed
      assert report.steps["build_report"].success?
    else
      assert_nil report.sandboxed
      assert_empty report.steps
    end

    Dir.mktmpdir("rblean-bad") do |bad|
      FileUtils.cp_r(Dir.glob(File.join(self.class.project, "*")), bad)
      FileUtils.cp(File.join(self.class.project, "lake-manifest.json"), bad) if File.exist?(File.join(self.class.project, "lake-manifest.json"))
      File.write(File.join(bad, "Demo.lean"), "axiom cheat : False\ntheorem bad : 1 = 2 := cheat.elim\n")
      report = RbLean.check(project: bad)
      refute report.success?
      assert_equal "failure", report.judgement
    end
  end
end
