# frozen_string_literal: true

module RbLean
  module Internal
    # Converts between rblean positions (1-based lines, 0-based character
    # columns) and LSP positions (0-based lines, 0-based UTF-16 columns).
    module Positions
      module_function

      def lines(text) = text.split("\n", -1)

      # Number of UTF-16 code units in the first +column+ characters of +line+.
      def char_to_utf16(line, column)
        return column if line.nil?

        prefix = line[0, column] || line
        units = prefix.encode("UTF-16LE").bytesize / 2
        # Columns past the end of the line are kept as they are.
        units + [column - prefix.length, 0].max
      end

      # Number of characters covering the first +units+ UTF-16 code units of +line+.
      def utf16_to_char(line, units)
        return units if line.nil?

        count = 0
        chars = 0
        line.each_char do |c|
          break if count >= units

          count += c.ord > 0xFFFF ? 2 : 1
          chars += 1
        end
        chars + [units - count, 0].max
      end

      # rblean (line, column) => LSP {"line", "character"}
      def to_lsp(lines, line, column)
        { "line" => line - 1, "character" => char_to_utf16(lines[line - 1], column) }
      end

      # LSP {"line", "character"} => Position
      def from_lsp(lines, pos)
        l = pos.fetch("line")
        Position.new(line: l + 1, column: utf16_to_char(lines[l], pos.fetch("character")))
      end

      def span_from_lsp(lines, range)
        Span.new(start: from_lsp(lines, range.fetch("start")), stop: from_lsp(lines, range.fetch("end")))
      end
    end
  end
end
