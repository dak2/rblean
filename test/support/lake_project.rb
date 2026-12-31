# frozen_string_literal: true

require "open3"

module LakeProject
  def self.path
    @path ||= begin
      lean = RbLeanTestHelper::LEAN
      version = IO.popen([lean, "--version"], &:read)[/version (\S+?),?\s/, 1]
      dir = Dir.mktmpdir("rblean-lake")
      File.write(File.join(dir, "lakefile.toml"), <<~TOML)
        name = "demo"
        defaultTargets = ["Demo"]

        [[lean_lib]]
        name = "Demo"
      TOML
      File.write(File.join(dir, "lean-toolchain"), "leanprover/lean4:v#{version}\n")
      File.write(File.join(dir, "Demo.lean"), "def hello := \"world\"\ntheorem two : 1 + 1 = 2 := rfl\nabbrev Byte := UInt8\n")
      out, status = Open3.capture2e(File.join(File.dirname(lean), "lake"), "build", chdir: dir)
      raise "lake build failed: #{out}" unless status.success?

      Minitest.after_run { FileUtils.rm_rf(dir) }
      dir
    end
  end
end
