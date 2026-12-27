# frozen_string_literal: true

require_relative "rblean/version"
require_relative "rblean/errors"
require_relative "rblean/message"
require_relative "rblean/goal"
require_relative "rblean/declaration"
require_relative "rblean/result"
require_relative "rblean/internal/positions"
require_relative "rblean/internal/transport"
require_relative "rblean/internal/child_process"
require_relative "rblean/internal/protocol"
require_relative "rblean/internal/deadline"
require_relative "rblean/internal/bindings"
require_relative "rblean/internal/generator"
require_relative "rblean/toolchain"
require_relative "rblean/document"
require_relative "rblean/server"
require_relative "rblean/batch"
require_relative "rblean/check_report"
require_relative "rblean/checker"

module RbLean
  module_function

  def start(project: nil, strict: false, timeout: 60, scratch: 1, logger: nil)
    server = Server.new(project:, strict:, timeout:, scratch:, logger:)
    return server unless block_given?

    begin
      with_server(server) { yield server }
    ensure
      server.close
    end
  end

  def with_server(server)
    outer = Fiber[:rblean_server]
    # Not a global: theorems in another thread must not use this block's server, while threads started in it do.
    Fiber[:rblean_server] = server
    yield
  ensure
    Fiber[:rblean_server] = outer
  end

  def elaborate(source, project: nil, strict: false, timeout: nil)
    Batch.elaborate(source, project:, strict:, timeout:)
  end

  def elaborate_file(path, project: nil, strict: false, timeout: nil)
    Batch.elaborate_file(path, project:, strict:, timeout:)
  end

  def check(project:, paranoid: false)
    Checker.check(project:, paranoid:)
  end

  def toolchain
    Toolchain.detect
  end
end
