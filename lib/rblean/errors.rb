# frozen_string_literal: true

module RbLean
  # Base class of every error rblean raises. Errors in the Lean code itself are
  # never raised: they come back as messages of a Result.
  class Error < StandardError; end

  # lean / lake could not be found.
  class ToolchainNotFound < Error
    INSTALL_HINT = <<~HINT.chomp
      rblean does not ship Lean. Install it with elan, which also picks the
      version a project's lean-toolchain asks for:
        curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
      (see https://lean-lang.org/install/). Or pass lean: / set RBLEAN_LEAN.
    HINT

    attr_reader :searched

    def initialize(message = nil, searched: [])
      @searched = searched.freeze
      super("#{message || "Lean toolchain not found (searched: #{searched.join(", ")})"}\n#{INSTALL_HINT}")
    end
  end

  # A call took longer than its timeout. The request has already been cancelled.
  class TimeoutError < Error
    attr_reader :method_name, :seconds

    def initialize(method_name, seconds)
      @method_name = method_name
      @seconds = seconds
      super("#{method_name} timed out after #{seconds}s")
    end
  end

  # The server answered a request with an error.
  class ServerError < Error
    attr_reader :code

    def initialize(code, message)
      @code = code
      super(message)
    end
  end

  # The Lean process exited.
  class ServerCrashed < Error
    attr_reader :status, :stderr

    def initialize(status, stderr)
      @status = status
      @stderr = stderr
      detail = stderr.to_s.strip
      msg = "Lean server exited (#{status ? status.inspect : "unknown status"})"
      msg += "\n#{detail}" unless detail.empty?
      super(msg)
    end
  end

  # A call on a server (or document) that has been closed, or from a forked child.
  class ClosedError < Error; end

  # goals / hover were asked of a Result made without a server (RbLean.elaborate).
  class NoServerError < Error
    def initialize(message = "this Result was made without a server; use RbLean.open to query goals or hover")
      super
    end
  end

  # lake check could not start (no bwrap, not Linux, not a Lake project, ...).
  class CheckerUnavailable < Error; end
end
