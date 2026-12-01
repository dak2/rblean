# frozen_string_literal: true

module RealLean
  def self.toolchain
    return @toolchain if defined?(@toolchain)

    @toolchain = begin
      RbLean::Toolchain.detect
    rescue RbLean::ToolchainNotFound
      nil
    end
  end

  def self.available? = !toolchain.nil?

  def self.lake = toolchain && File.join(File.dirname(toolchain.lean), "lake")

  def self.version = IO.popen([toolchain.lean, "--version"], &:read)[/version (\S+?),?\s/, 1]
end
