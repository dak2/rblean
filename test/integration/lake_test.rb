# frozen_string_literal: true

require_relative "../test_helper"
require_relative "../support/lake_project"

class LakeIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  def setup
    skip "lean not found" unless lean_available?
  end

  def teardown
    assert_no_leftover_processes if lean_available?
  end

  def test_lake_serve_imports_project_modules
    RbLean.start(project: LakeProject.path) do |l|
      r = l.elaborate("import Demo\n#eval hello")
      assert_equal ["\"world\""], r.infos.map(&:text)
    end
  end
end
