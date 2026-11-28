# frozen_string_literal: true

require_relative "../test_helper"

class ToolchainTest < Minitest::Test
  def setup
    @dir = Dir.mktmpdir("rblean-tc")
  end

  def teardown
    FileUtils.rm_rf(@dir)
  end

  def exe(*parts)
    path = File.join(@dir, *parts)
    FileUtils.mkdir_p(File.dirname(path))
    File.write(path, "#!/bin/sh\necho 'Lean (version 9.9.9, test)'\n")
    File.chmod(0o755, path)
    path
  end

  def detect(env, **kw) = RbLean::Toolchain.detect(env:, **kw)

  def test_argument_wins_and_lake_is_taken_next_to_it
    lean = exe("arg", "lean")
    lake = exe("arg", "lake")
    exe("env", "lean")
    tc = detect({ "RBLEAN_LEAN" => File.join(@dir, "env", "lean"), "PATH" => "" }, lean:)
    assert_equal lean, tc.lean
    assert_equal lake, tc.lake
  end

  def test_rblean_env_before_plain_env_before_path
    r = exe("r", "lean")
    l = exe("l", "lean")
    exe("p", "lean")
    path = File.join(@dir, "p")
    assert_equal r, detect({ "RBLEAN_LEAN" => r, "LEAN" => l, "PATH" => path }).lean
    assert_equal l, detect({ "LEAN" => l, "PATH" => path }).lean
    assert_equal File.join(path, "lean"), detect({ "PATH" => path }).lean
  end

  def test_lake_env_and_lake_next_to_lean
    lean = exe("a", "lean")
    exe("a", "lake")
    other = exe("b", "lake")
    assert_equal other, detect({ "LEAN" => lean, "RBLEAN_LAKE" => other, "PATH" => "" }).lake
    assert_equal File.join(@dir, "a", "lake"), detect({ "LEAN" => lean, "PATH" => "" }).lake
  end

  def test_elan_bin_is_searched_last
    shim = exe("home", ".elan", "bin", "lean")
    tc = detect({ "PATH" => "", "HOME" => File.join(@dir, "home") })
    assert_equal shim, tc.lean
    assert_equal shim, detect({ "PATH" => "", "ELAN_HOME" => File.join(@dir, "home", ".elan") }).lean
  end

  def test_not_found_lists_searched_places
    err = assert_raises(RbLean::ToolchainNotFound) { detect({ "PATH" => File.join(@dir, "none"), "HOME" => @dir }) }
    assert_includes err.searched, File.join(@dir, "none", "lean")
    assert_includes err.searched, File.join(@dir, ".elan", "bin", "lean")
    assert_includes err.message, "elan-init.sh"
  end

  def test_project_requires_lake
    lean = exe("only", "lean")
    assert_raises(RbLean::ToolchainNotFound) { detect({ "PATH" => "" }, lean:, project: @dir) }
  end

  def test_version_runs_in_the_project_directory
    tc = detect({ "PATH" => "" }, lean: exe("v", "lean"), project: @dir, need_lake: false)
    assert_equal "9.9.9", tc.version
    assert_equal File.expand_path(@dir), tc.chdir
  end
end
