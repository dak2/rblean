# frozen_string_literal: true

require "open3"

module RbLean
  # The lean / lake executables in use and their version.
  #
  # Search order: the lean: argument, RBLEAN_LEAN / RBLEAN_LAKE, LEAN / LAKE,
  # PATH, then elan's bin directory. elan's shims read lean-toolchain in the
  # working directory, so everything is run with chdir: project.
  class Toolchain
    attr_reader :lean, :lake, :project

    # @api private
    def self.detect(project: nil, lean: nil, need_lake: !project.nil?, env: ENV)
      searched = []
      lean_path = nil
      lake_path = nil

      if lean
        searched << lean.to_s
        lean_path = executable(lean.to_s)
        raise ToolchainNotFound.new(searched:) unless lean_path

        candidate = File.join(File.dirname(lean_path), "lake")
        searched << candidate
        lake_path = executable(candidate)
      else
        lean_path = from_env(env, %w[RBLEAN_LEAN LEAN], searched)
        lake_path = from_env(env, %w[RBLEAN_LAKE LAKE], searched)
        dirs = path_dirs(env)
        lean_path ||= from_dirs(dirs, "lean", searched)
        lake_path ||= if lean_path && executable(File.join(File.dirname(lean_path), "lake"))
                        File.join(File.dirname(lean_path), "lake")
                      else
                        from_dirs(dirs, "lake", searched)
                      end
      end

      raise ToolchainNotFound.new(searched: searched.uniq) unless lean_path
      if need_lake && !lake_path
        raise ToolchainNotFound.new("lake not found (searched: #{searched.uniq.join(", ")})", searched: searched.uniq)
      end

      new(lean: lean_path, lake: lake_path, project: project && File.expand_path(project.to_s))
    end

    def self.executable(path)
      path = File.expand_path(path)
      File.file?(path) && File.executable?(path) ? path : nil
    end

    def self.from_env(env, names, searched)
      names.each do |name|
        value = env[name]
        next if value.nil? || value.empty?

        searched << "$#{name}=#{value}"
        found = executable(value)
        return found if found
      end
      nil
    end

    def self.path_dirs(env)
      dirs = env.fetch("PATH", "").split(File::PATH_SEPARATOR).reject(&:empty?)
      elan_home = env["ELAN_HOME"] || (env["HOME"] && File.join(env["HOME"], ".elan"))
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
    private_class_method :executable, :from_env, :path_dirs, :from_dirs

    def initialize(lean:, lake:, project: nil)
      @lean = lean
      @lake = lake
      @project = project
      @version = nil
      @version_lock = Mutex.new
    end

    # Working directory for every command: the project root, or the current directory.
    def chdir = project || Dir.pwd

    # The version string Lean prints, e.g. "4.37.0-rc1".
    def version
      @version_lock.synchronize do
        @version ||= begin
          out, status = Open3.capture2e(lean, "--version", chdir:)
          raise ToolchainNotFound.new("`#{lean} --version` failed: #{out.strip}", searched: [lean]) unless status.success?

          out[/version (\S+?),?\s/, 1] || out.strip
        end
      end
    end

    def lake!
      lake || raise(ToolchainNotFound.new("lake not found next to #{lean}", searched: [lean]))
    end

    def inspect = "#<RbLean::Toolchain lean=#{lean} lake=#{lake.inspect}>"
  end
end
