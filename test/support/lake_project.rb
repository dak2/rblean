# frozen_string_literal: true

require "open3"
require_relative "real_lean"

module LakeProject
  def self.path
    @project ||= begin
      dir = Dir.mktmpdir("rblean-lake")
      File.write(File.join(dir, "lakefile.toml"), <<~TOML)
        name = "demo"
        defaultTargets = ["Demo"]

        [[lean_lib]]
        name = "Demo"
      TOML
      File.write(File.join(dir, "lean-toolchain"), "leanprover/lean4:v#{RealLean.version}\n")
      File.write(File.join(dir, "Demo.lean"), "def hello := \"world\"\ntheorem two : 1 + 1 = 2 := rfl\n")
      out, status = Open3.capture2e(RealLean.lake || "lake", "build", chdir: dir)
      raise "lake build failed: #{out}" unless status.success?

      Minitest.after_run { FileUtils.rm_rf(dir) }
      dir
    end
  end
end
