# frozen_string_literal: true

module RbLean
  class CheckReport
    attr_reader :output

    def initialize(success:, output:)
      @success = success
      @output = output.dup.freeze
      freeze
    end

    def success? = @success
  end
end
