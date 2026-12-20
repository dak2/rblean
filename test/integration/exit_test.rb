# frozen_string_literal: true

require_relative "../test_helper"
require "open3"
require "rbconfig"

class ExitIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  def setup
    skip "lean not found" unless lean_available?
  end

  # minitest/autorun runs the tests in an at_exit handler, so anything rblean closed at exit would be gone by then.
  def test_server_lives_until_tests_registered_first_run
    script = <<~RUBY
      require "minitest/autorun"
      require "rblean"

      LEAN = RbLean.start(timeout: 60)
      $stdout.puts LEAN.instance_variable_get(:@process).instance_variable_get(:@wait).pid

      class ElaborateTest < Minitest::Test
        def test_elaborate = assert LEAN.elaborate("#eval 1").success?
      end
    RUBY
    out, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../../lib", __dir__), "-e", script)
    assert status.success?, out
    assert_match(/1 runs, 1 assertions, 0 failures, 0 errors/, out)

    pid = out.lines.first.to_i
    deadline = Time.now + 10
    sleep 0.05 while alive?(pid) && Time.now < deadline
    refute alive?(pid), "lean outlived the Ruby process"
  end

  private

  # Not Process.kill(0): an orphan that init has not reaped yet still answers it.
  def alive?(pid)
    state = `ps -o stat= -p #{pid}`.strip
    !state.empty? && !state.start_with?("Z")
  end
end
