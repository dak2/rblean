# frozen_string_literal: true

require "open3"

module RbLean
  module Internal
    class ChildProcess
      STDERR_TAIL = 64 * 1024

      attr_reader :stdin, :stdout

      def initialize(command, chdir:, logger: nil)
        program, *args = command
        # Not popen3(*command): a lone string would be split on spaces or run by the shell.
        # Not Lean's default: a panic's backtrace lists native addresses and buries its message in a TermError.
        env = { "LEAN_BACKTRACE" => ENV.fetch("LEAN_BACKTRACE", "0") }
        @stdin, @stdout, @stderr, @wait = Open3.popen3(env, [program, program], *args, chdir:)
        @tail = +""
        @tail_lock = Mutex.new
        @logger = logger
        # Not left unread: a full stderr pipe would block Lean.
        @stderr_thread = Thread.new { drain_stderr }
        @stderr_thread.report_on_exception = false
      end

      def stderr_tail
        @stderr_thread.join(0.5)
        @tail_lock.synchronize { @tail.dup.force_encoding(Encoding::UTF_8).scrub }
      end

      def status(timeout:)
        @wait.join(timeout) ? @wait.value : nil
      end

      def terminate(grace:, term_grace:)
        close(@stdin)
        return if exited?(grace)

        signal("TERM")
        return if exited?(term_grace)

        signal("KILL")
        exited?(5)
      ensure
        [@stdin, @stdout].each { close(it) }
      end

      private

      def exited?(timeout) = !@wait.join(timeout).nil?

      def close(io)
        io.close
      rescue IOError, Errno::EPIPE
        nil
      end

      def signal(sig)
        Process.kill(sig, @wait.pid)
      rescue Errno::ESRCH, Errno::EPERM
        nil
      end

      def drain_stderr
        @stderr.binmode
        while (chunk = @stderr.readpartial(8192))
          @tail_lock.synchronize do
            @tail << chunk
            @tail = @tail.byteslice(-STDERR_TAIL, STDERR_TAIL) if @tail.bytesize > STDERR_TAIL
          end
          log_stderr(chunk)
        end
      rescue IOError
        nil
      ensure
        @stderr.close unless @stderr.closed?
      end

      def log_stderr(chunk)
        @logger&.info("lean stderr: #{chunk.dup.force_encoding(Encoding::UTF_8).scrub.chomp}")
      rescue StandardError
        # Not propagated: a broken logger must not stop the draining.
        nil
      end
    end
  end
end
