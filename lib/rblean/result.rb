# frozen_string_literal: true

module RbLean
  class Result
    attr_reader :messages, :source

    def initialize(messages:, source:)
      @messages = messages.dup.freeze
      @source = source.dup.freeze
      freeze
    end

    def errors = messages.select(&:error?)
    def warnings = messages.select(&:warning?)
    def infos = messages.select(&:info?)

    def success? = errors.empty?

    def inspect
      "#<RbLean::Result success=#{success?} errors=#{errors.size} warnings=#{warnings.size} infos=#{infos.size}>"
    end
  end
end
