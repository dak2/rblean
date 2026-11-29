# frozen_string_literal: true

require_relative "rblean/version"
require_relative "rblean/errors"
require_relative "rblean/message"
require_relative "rblean/result"
require_relative "rblean/toolchain"

module RbLean
  module_function

  def toolchain(project: nil)
    Toolchain.detect(project:, need_lake: false)
  end
end
