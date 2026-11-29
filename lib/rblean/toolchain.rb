# frozen_string_literal: true

module RbLean
  class Toolchain
    attr_reader :lean

    def self.detect
      searched = []
      dirs = path_dirs
      lean_path = from_dirs(dirs, "lean", searched)

      raise ToolchainNotFound.new(searched: searched.uniq) unless lean_path

      new(lean: lean_path)
    end

    def self.executable(path)
      path = File.expand_path(path)
      File.file?(path) && File.executable?(path) ? path : nil
    end

    def self.path_dirs
      dirs = ENV.fetch("PATH", "").split(File::PATH_SEPARATOR).reject(&:empty?)
      elan_home = ENV["ELAN_HOME"] || (ENV["HOME"] && File.join(ENV["HOME"], ".elan"))
      dirs << File.join(elan_home, "bin") if elan_home
      dirs.uniq
    end

    def self.from_dirs(dirs, name, searched)
      dirs.each do |dir|
        candidate = File.join(dir, name)
        searched << candidate
        found = executable(candidate)
        return found if found
      end
      nil
    end
    private_class_method :executable, :path_dirs, :from_dirs

    def initialize(lean:)
      @lean = lean
    end
  end
end
