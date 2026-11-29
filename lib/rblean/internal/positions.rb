# frozen_string_literal: true

module RbLean
  module Internal
    module Positions
      module_function

      def lines(text) = utf8(text).split("\n", -1)

      # Not encode for BINARY/US-ASCII: transcoding would turn each UTF-8 byte into U+FFFD.
      def utf8(text)
        case text.encoding
        when Encoding::BINARY, Encoding::US_ASCII
          text.dup.force_encoding(Encoding::UTF_8).scrub
        else
          text.encode(Encoding::UTF_8, invalid: :replace, undef: :replace).scrub
        end
      end

      def char_to_utf16(line, column)
        return column if line.nil?

        prefix = line[0, column] || line
        units = prefix.encode("UTF-16LE").bytesize / 2
        units + [column - prefix.length, 0].max
      end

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

      def to_lsp(lines, line, column)
        { "line" => line - 1, "character" => char_to_utf16(lines[line - 1], column) }
      end

      def from_lsp(lines, pos)
        l = pos.fetch("line")
        Position.new(line: l + 1, column: utf16_to_char(lines[l], pos.fetch("character")))
      end

      def span_from_lsp(lines, range)
        Span.new(start: from_lsp(lines, range.fetch("start")), stop: from_lsp(lines, range.fetch("end")))
      end

      private_class_method :utf8, :char_to_utf16, :utf16_to_char, :from_lsp
    end
  end
end
