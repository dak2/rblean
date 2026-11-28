# frozen_string_literal: true

module RbLean
  Position = Data.define(:line, :column)

  Span = Data.define(:start, :stop)

  Message = Data.define(:severity, :text, :span) do
    def line = span.start.line
    def column = span.start.column

    def error? = severity == :error
    def warning? = severity == :warning
    def info? = severity == :information
  end
end
