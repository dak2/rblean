# frozen_string_literal: true

require_relative "../test_helper"
require_relative "../support/fake_lean"
require_relative "../support/lake_project"

class CheckIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  def setup
    skip "lean not found" unless RealLean.available?
    skip "lake not found" unless RealLean.lake
  end

  def teardown
    assert_no_leftover_processes if RealLean.available?
  end

  def test_check_not_a_project
    Dir.mktmpdir do |d|
      assert_raises(RbLean::CheckerUnavailable) { RbLean.check(project: d) }
    end
  end

  def test_check_accepts_and_rejects
    skip "lake check needs Linux" unless RUBY_PLATFORM.include?("linux")
    skip "lake check needs bwrap" unless system("command -v bwrap > /dev/null 2>&1")

    begin
      report = RbLean.check(project: LakeProject.path)
    rescue RbLean::CheckerUnavailable => e
      raise unless e.message.include?("unknown command 'check'")

      return pass
    end
    assert report.success?, report.output

    Dir.mktmpdir("rblean-bad") do |bad|
      FileUtils.cp_r(Dir.glob(File.join(LakeProject.path, "*")), bad)
      File.write(File.join(bad, "Demo.lean"), "axiom cheat : False\ntheorem bad : 1 = 2 := cheat.elim\n")
      refute RbLean.check(project: bad).success?
    end
  end
end
