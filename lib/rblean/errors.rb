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
end
