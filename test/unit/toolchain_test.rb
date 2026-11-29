# frozen_string_literal: true

require_relative "../test_helper"

class ToolchainTest < Minitest::Test
  include RbLeanTestHelper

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

  CLEAN = %w[PATH HOME ELAN_HOME].to_h { |k| [k, nil] }

  def path(*names) = names.map { |n| File.join(@dir, n) }.join(File::PATH_SEPARATOR)

  def detect(env, **kw) = with_env(CLEAN.merge(env)) { RbLean::Toolchain.detect(**kw) }

  def test_first_lean_on_path_wins
    first = exe("a", "lean")
    exe("b", "lean")
    assert_equal first, detect({ "PATH" => path("a", "b") }).lean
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
    assert_includes err.message, "https://lean-lang.org/install/"
  end
end
