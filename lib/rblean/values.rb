# frozen_string_literal: true

module RbLean
  # A position in a source. line is 1-based, column is 0-based and counted in
  # characters (code points), the same as Lean's own "line:col" and String#[].
  Position = Data.define(:line, :column) do
    include Comparable

    def <=>(other)
      return nil unless other.is_a?(Position)

      cmp = line <=> other.line
      cmp.zero? ? column <=> other.column : cmp
    end

    def to_s = "#{line}:#{column}"
  end

  # A pair of positions. Not a ::Range.
  Span = Data.define(:start, :stop) do
    def to_s = "#{start}-#{stop}"
  end

  # One message Lean reported.
  Message = Data.define(:severity, :text, :span) do
    # severity: :error | :warning | :information | :hint

    def line = span.start.line
    def column = span.start.column

    def error? = severity == :error
    def warning? = severity == :warning
    def info? = severity == :information

    # gcc style, which editors can read as is: "3:26: error: ..."
    def to_s
      label = severity == :information ? "info" : severity.to_s
      "#{line}:#{column}: #{label}: #{text}"
    end
  end

  # The goal of a tactic, as Lean prints it.
  Goal = Data.define(:text) do
    # The part after the last "⊢ ". A rough guide only: nothing is parsed.
    def target
      idx = text.rindex("⊢ ")
      idx ? text[(idx + 2)..] : text
    end

    def to_s = text
  end

  # The type and docstring at a position.
  Hover = Data.define(:markdown, :span) do
    def to_s = markdown
  end

  # The result of one elaboration. Immutable and Enumerable over its messages.
  # == compares messages and source only.
  class Result
    include Enumerable

    attr_reader :messages, :source

    # @api private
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

    # Lean reported no error (exit status 0 of `lean`). A `sorry` is a warning,
    # so this can be true for an incomplete proof: use RbLean.check for that.
    def success? = errors.empty?

    # Goals at a position, asked of the very source this result was made from.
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

  # The report of `lake check --json`, mirrored as is.
  CheckReport = Data.define(:judgement, :sandboxed, :steps, :raw) do
    # judgement is "accepted" (exit status 0 of `lake check`).
    def success? = judgement == "accepted"
  end

  # One step of a CheckReport.
  CheckReport::Step = Data.define(:judgement, :output) do
    def success? = judgement == "success"
    def skipped? = judgement == "skipped"
    def failure? = judgement == "failure"
  end
end
