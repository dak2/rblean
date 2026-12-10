# frozen_string_literal: true

module RbLeanTestHelper
  FAKE_SERVER = File.expand_path("fake_lsp_server.rb", __dir__)

  def fake_lean_dir(mode = "normal")
    dir = Dir.mktmpdir("rblean-fake")
    path = File.join(dir, "lean")
    File.write(path, <<~SH)
      #!/bin/sh
      FAKE_LSP_MODE=#{mode} FAKE_LSP_DIR=#{dir} exec #{RbConfig.ruby} #{FAKE_SERVER} "$@"
    SH
    File.chmod(0o755, path)
    # Not lean alone: the CLI starts lake serve, which RbLean finds next to lean.
    FileUtils.cp(path, File.join(dir, "lake"))
    @fake_dirs ||= []
    @fake_dirs << dir
    dir
  end

  def with_fake_lean(mode = "normal", &)
    with_env("PATH" => [fake_lean_dir(mode), ENV.fetch("PATH", "")].join(File::PATH_SEPARATOR), &)
  end

  def cleanup_fake_dirs
    (@fake_dirs || []).each { |d| FileUtils.rm_rf(d) }
  end
end
