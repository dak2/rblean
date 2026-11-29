# frozen_string_literal: true

require_relative "rblean/version"
require_relative "rblean/errors"
require_relative "rblean/message"
require_relative "rblean/result"
require_relative "rblean/internal/positions"
require_relative "rblean/internal/transport"
require_relative "rblean/internal/child_process"
require_relative "rblean/internal/protocol"
require_relative "rblean/toolchain"

module RbLean
  module_function

  def toolchain
    Toolchain.detect
  end
end
