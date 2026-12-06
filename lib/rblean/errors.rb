# frozen_string_literal: true

module RbLean
  class Error < StandardError; end

  class ToolchainNotFound < Error
    INSTALL_HINT = "Install Lean: https://lean-lang.org/install/"

    attr_reader :searched

    def initialize(message = nil, searched: [])
      @searched = searched.freeze
      super("#{message || "Lean toolchain not found (searched: #{searched.join(", ")})"}\n#{INSTALL_HINT}")
    end
  end

  class TimeoutError < Error
    attr_reader :method_name, :seconds

    def initialize(method_name, seconds)
      @method_name = method_name
      @seconds = seconds
      super("#{method_name} timed out after #{seconds}s")
    end
  end

  class ServerError < Error
    attr_reader :code

    def initialize(code, message)
      @code = code
      super(message)
    end
  end

  class ServerCrashed < Error
    attr_reader :status, :stderr, :reason

    def initialize(status, stderr, reason: nil)
      @status = status
      @stderr = stderr
      @reason = reason
      detail = stderr.to_s.strip
      headline = reason ? "Lean server connection failed: #{reason}" : "Lean server exited"
      msg = "#{headline} (#{status ? status.inspect : "unknown status"})"
      msg += "\n#{detail}" unless detail.empty?
      super(msg)
    end
  end

  class ClosedError < Error; end

  class SourceError < Error
    attr_reader :errors

    def initialize(errors, message = nil)
      @errors = errors.freeze
      super(message || errors.map { |m| "#{m.line}:#{m.column}: #{m.text}" }.join("\n"))
    end
  end

  class TermError < Error; end

  class CheckerUnavailable < Error; end
end
