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

# Drive Lean 4 from Ruby through the language server built into Lean.
module RbLean
  module_function

  # Starts a Lean server. With a block, yields it and always closes it
  # afterwards, returning the block's value. Without one, returns the Server.
  def open(project: nil, lean: nil, strict: false, timeout: 60, scratch: 1, logger: nil)
    server = Server.new(project:, lean:, strict:, timeout:, scratch:, logger:)
    return server unless block_given?

    begin
      yield server
    ensure
      server.close
    end
  end

  # One-shot elaboration with `lean --json` (no server). The Result cannot
  # answer goals / hover.
  def elaborate(source, project: nil, lean: nil, strict: false, timeout: nil)
    Batch.elaborate(source, project:, lean:, strict:, timeout:)
  end

  def elaborate_file(path, project: nil, lean: nil, strict: false, timeout: nil)
    Batch.elaborate_file(path, project:, lean:, strict:, timeout:)
  end

  # Runs `lake check` on a Lake project and returns its report.
  def check(project:, paranoid: false, lean: nil, timeout: nil)
    Checker.check(project:, paranoid:, lean:, timeout:)
  end

  # The lean / lake that would be used, and the Lean version.
  def toolchain(project: nil, lean: nil)
    Toolchain.detect(project:, lean:, need_lake: false)
  end
end
