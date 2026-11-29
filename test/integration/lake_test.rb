# frozen_string_literal: true

require_relative "../test_helper"
require_relative "../support/fake_lean"
require_relative "../support/lake_project"

class LakeIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  def setup
    skip "lean not found" unless RealLean.available?
    skip "lake not found" unless RealLean.lake
  end

  def teardown
    assert_no_leftover_processes if RealLean.available?
  end

  def test_document_in_project
    RbLean.open(project: LakeProject.path) do |l|
      assert l.document("Demo.lean").elaborate(File.read(File.join(LakeProject.path, "Demo.lean"))).success?
    end
  end

  def test_lake_serve_imports_project_modules
    RbLean.open(project: LakeProject.path) do |l|
      r = l.elaborate("import Demo\n#eval hello")
      assert_equal ["\"world\""], r.infos.map(&:text)
    end
  end
end
