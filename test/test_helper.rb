# frozen_string_literal: true

$LOAD_PATH.unshift File.expand_path("../lib", __dir__)
require "rblean"
require "minitest/autorun"
require "tmpdir"
require "fileutils"

module RbLeanTestHelper
  LEAN = begin
    RbLean::Toolchain.detect.lean
  rescue RbLean::ToolchainNotFound
    nil
  end

  def lean_available? = !LEAN.nil?

  def self.descendants(root = Process.pid)
    table = `ps -A -o pid=,ppid=,comm=`.lines.map do |l|
      pid, ppid, comm = l.strip.split(/\s+/, 3)
      [pid.to_i, ppid.to_i, comm.to_s]
    end
    found = []
    frontier = [root]
    until frontier.empty?
      parent = frontier.shift
      table.each do |pid, ppid, comm|
        next unless ppid == parent

        found << [pid, comm]
        frontier << pid
      end
    end
    found
  end

  def assert_no_leftover_processes
    deadline = Time.now + 5
    left = []
    loop do
      left = RbLeanTestHelper.descendants.reject { |_, comm| comm == "ps" }
      left.reject! { |_, comm| !comm.match?(/lean|lake|ruby/) }
      break if left.empty? || Time.now > deadline

      sleep 0.05
    end
    assert_empty left, "processes left behind: #{left.inspect}"
  end

  def with_env(vars)
    saved = vars.keys.to_h { |k| [k, ENV[k]] }
    vars.each { |k, v| ENV[k] = v }
    yield
  ensure
    saved&.each { |k, v| ENV[k] = v }
  end

  # Not real depths: values past the default limit would make tests slow.
  def with_max_nesting(limit)
    saved = RbLean::Server.const_get(:MAX_NESTING)
    swap_max_nesting(limit)
    yield
  ensure
    swap_max_nesting(saved)
  end

  private

  def swap_max_nesting(limit)
    RbLean::Server.send(:remove_const, :MAX_NESTING)
    RbLean::Server.const_set(:MAX_NESTING, limit)
    RbLean::Server.send(:private_constant, :MAX_NESTING)
  end
end
