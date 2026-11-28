# frozen_string_literal: true

$LOAD_PATH.unshift File.expand_path("../lib", __dir__)
require "rblean"
require "minitest/autorun"
require "tmpdir"
require "fileutils"

module RbLeanTestHelper
  FAKE_SERVER = File.expand_path("support/fake_lsp_server.rb", __dir__)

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

  def fake_lean_dir(mode = "normal")
    dir = Dir.mktmpdir("rblean-fake")
    path = File.join(dir, "lean")
    File.write(path, <<~SH)
      #!/bin/sh
      FAKE_LSP_MODE=#{mode} exec #{RbConfig.ruby} #{FAKE_SERVER} "$@"
    SH
    File.chmod(0o755, path)
    @fake_dirs ||= []
    @fake_dirs << dir
    dir
  end

  def fake_lean(mode = "normal") = File.join(fake_lean_dir(mode), "lean")

  def cleanup_fake_dirs
    (@fake_dirs || []).each { |d| FileUtils.rm_rf(d) }
  end
end

module RealLean
  def self.toolchain
    return @toolchain if defined?(@toolchain)

    @toolchain = begin
      RbLean::Toolchain.detect(need_lake: false)
    rescue RbLean::ToolchainNotFound
      nil
    end
  end

  def self.available? = !toolchain.nil?
end
