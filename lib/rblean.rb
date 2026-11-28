# frozen_string_literal: true

require_relative "rblean/version"
require_relative "rblean/errors"
require_relative "rblean/values"
require_relative "rblean/internal/positions"
require_relative "rblean/internal/transport"
require_relative "rblean/internal/protocol"
require_relative "rblean/toolchain"
require_relative "rblean/document"
require_relative "rblean/server"
require_relative "rblean/batch"
require_relative "rblean/checker"

module RbLean
  module_function

  def open(project: nil, lean: nil, strict: false, timeout: 60, scratch: 1, logger: nil)
    server = Server.new(project:, lean:, strict:, timeout:, scratch:, logger:)
    return server unless block_given?

    begin
      yield server
    ensure
      server.close
    end
  end

  def elaborate(source, project: nil, lean: nil, strict: false, timeout: nil)
    Batch.elaborate(source, project:, lean:, strict:, timeout:)
  end

  def elaborate_file(path, project: nil, lean: nil, strict: false, timeout: nil)
    Batch.elaborate_file(path, project:, lean:, strict:, timeout:)
  end

  def check(project:, paranoid: false, lean: nil, timeout: nil)
    Checker.check(project:, paranoid:, lean:, timeout:)
  end

  def toolchain(project: nil, lean: nil)
    Toolchain.detect(project:, lean:, need_lake: false)
  end
end
