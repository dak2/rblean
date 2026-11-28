# frozen_string_literal: true

module RbLean
  Position = Data.define(:line, :column) do
    include Comparable

    def <=>(other)
      return nil unless other.is_a?(Position)

      cmp = line <=> other.line
      cmp.zero? ? column <=> other.column : cmp
    end

    def to_s = "#{line}:#{column}"
  end

  Span = Data.define(:start, :stop) do
    def to_s = "#{start}-#{stop}"
  end

  Message = Data.define(:severity, :text, :span) do
    def line = span.start.line
    def column = span.start.column

    def error? = severity == :error
    def warning? = severity == :warning
    def info? = severity == :information

    def to_s
      label = severity == :information ? "info" : severity.to_s
      "#{line}:#{column}: #{label}: #{text}"
    end
  end

  Goal = Data.define(:text) do
    def target
      idx = text.rindex("⊢ ")
      idx ? text[(idx + 2)..] : text
    end

    def to_s = text
  end

  Hover = Data.define(:markdown, :span) do
    def to_s = markdown
  end

  class Result
    include Enumerable

    attr_reader :messages, :source

    def initialize(messages:, source:, document: nil, version: nil)
      @messages = messages.dup.freeze
      @source = source.dup.freeze
      @document = document
      @version = version
      freeze
    end

    def each(&) = messages.each(&)

    def errors = messages.select(&:error?)
    def warnings = messages.select(&:warning?)
    def infos = messages.select(&:info?)

    def success? = errors.empty?

    def goals(line:, column:)
      document!.goals_at(@version, source, line:, column:)
    end

    def hover(line:, column:)
      document!.hover_at(@version, source, line:, column:)
    end

    def ==(other)
      other.is_a?(Result) && messages == other.messages && source == other.source
    end
    alias eql? ==

    def hash = [self.class, messages, source].hash

    def inspect
      "#<RbLean::Result success=#{success?} errors=#{errors.size} warnings=#{warnings.size} infos=#{infos.size}>"
    end

    private

    def document!
      document = @document
      raise NoServerError unless document

      document
    end
  end

  CheckReport = Data.define(:judgement, :sandboxed, :steps, :raw) do
    def success? = judgement == "accepted"
  end

  CheckReport::Step = Data.define(:judgement, :output) do
    def success? = judgement == "success"
    def skipped? = judgement == "skipped"
    def failure? = judgement == "failure"
  end
end
