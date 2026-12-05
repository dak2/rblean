# frozen_string_literal: true

require "json"

module RbLean
  module Internal
    class Transport
      def initialize(input, output, logger: nil)
        @input = input
        @output = output
        @input.binmode
        @output.binmode
        @write_lock = Mutex.new
        @logger = logger
      end

      def write(message)
        body = JSON.generate(message).b
        # Not a string built for every message: the block runs only when the logger's level is debug.
        @logger&.debug { "rblean --> #{body.dup.force_encoding(Encoding::UTF_8)}" }
        @write_lock.synchronize do
          @output.write("Content-Length: #{body.bytesize}\r\n\r\n", body)
          @output.flush
        end
      end

      def read
        length = nil
        loop do
          line = @input.gets("\r\n")
          return nil if line.nil?

          line = line.chomp("\r\n")
          break if line.empty?

          name, value = line.split(":", 2)
          length = Integer(value.strip) if name.strip.casecmp?("Content-Length")
        end
        raise Error, "missing Content-Length header" unless length

        body = @input.read(length)
        return nil if body.nil? || body.bytesize < length

        body.force_encoding(Encoding::UTF_8)
        @logger&.debug { "rblean <-- #{body}" }
        JSON.parse(body)
      end
    end
  end
end
