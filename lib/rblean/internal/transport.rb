# frozen_string_literal: true

require "json"
require "open3"

module RbLean
  module Internal
    # JSON-RPC messages framed by Content-Length headers over a pair of IOs.
    # Lengths are counted in bytes; bodies are UTF-8.
    class Transport
      def initialize(input, output, logger: nil, debug: false)
        @input = input
        @output = output
        @input.binmode
        @output.binmode
        @write_lock = Mutex.new
        @logger = logger
        @debug = debug
      end

      # Writes one message. Safe to call from several threads.
      def write(message)
        body = JSON.generate(message).b
        @logger&.debug("rblean --> #{body.dup.force_encoding(Encoding::UTF_8)}") if @debug
        @write_lock.synchronize do
          @output.write("Content-Length: #{body.bytesize}\r\n\r\n", body)
          @output.flush
        end
      end

      # Reads one message, or returns nil at the end of the stream.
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
        @logger&.debug("rblean <-- #{body}") if @debug
        JSON.parse(body)
      end

      def close_write
        @write_lock.synchronize { @output.close unless @output.closed? }
      rescue IOError
        nil
      end
    end

    # A child process with stdin/stdout for a Transport and stderr drained by a
    # thread that keeps only the last 64 KiB.
    class ChildProcess
      STDERR_TAIL = 64 * 1024

      attr_reader :pid, :stdin, :stdout

      def initialize(command, chdir:, logger: nil)
        @stdin, @stdout, @stderr, @wait = Open3.popen3(*command, chdir:)
        @pid = @wait.pid
        @tail = +""
        @tail_lock = Mutex.new
        @logger = logger
        @stderr_thread = Thread.new { drain_stderr }
        @stderr_thread.report_on_exception = false
      end

      def stderr_tail
        @stderr_thread.join(0.5)
        @tail_lock.synchronize { @tail.dup.force_encoding(Encoding::UTF_8).scrub }
      end

      def alive? = @wait.alive?

      # Process::Status, waiting up to +timeout+ seconds (nil when still running).
      def status(timeout: 0)
        @wait.join(timeout) ? @wait.value : nil
      end

      def wait(timeout) = !@wait.join(timeout).nil?

      def signal(sig)
        Process.kill(sig, @pid)
      rescue Errno::ESRCH, Errno::EPERM
        nil
      end

      # Waits +grace+ seconds, then TERM, then KILL.
      def terminate(grace: 5, term_grace: 2)
        return if wait(grace)

        signal("TERM")
        return if wait(term_grace)

        signal("KILL")
        wait(5)
      ensure
        [@stdin, @stdout].each { |io| io.close unless io.closed? rescue nil } # rubocop:disable Style/RescueModifier
      end

      private

      def drain_stderr
        @stderr.binmode
        while (chunk = @stderr.readpartial(8192))
          @tail_lock.synchronize do
            @tail << chunk
            @tail = @tail.byteslice(-STDERR_TAIL, STDERR_TAIL) if @tail.bytesize > STDERR_TAIL
          end
          @logger&.info("lean stderr: #{chunk.dup.force_encoding(Encoding::UTF_8).scrub.chomp}")
        end
      rescue EOFError, IOError
        nil
      ensure
        @stderr.close unless @stderr.closed?
      end
    end
  end
end
