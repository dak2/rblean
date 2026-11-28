# frozen_string_literal: true

module RbLean
  module Internal
    # Matches responses to requests and routes notifications. One reader
    # thread receives everything; each request waits on its own queue.
    class Protocol
      CRASHED = Object.new.freeze
      private_constant :CRASHED

      # +on_notification+ is called on the reader thread with (method, params).
      # +on_eof+ is called once on the reader thread and must return the
      # exception (ServerCrashed) that pending and later calls raise.
      def initialize(transport, on_notification:, on_eof:, logger: nil)
        @transport = transport
        @on_notification = on_notification
        @on_eof = on_eof
        @logger = logger
        @lock = Mutex.new
        @next_id = 0
        @pending = {}
        @failure = nil
        @reader = Thread.new { read_loop }
        @reader.report_on_exception = false
      end

      # Sends a request and waits for its result. On timeout, sends
      # $/cancelRequest and raises TimeoutError.
      def request(method, params, timeout: nil)
        queue = Thread::Queue.new
        id = @lock.synchronize do
          raise @failure if @failure

          @next_id += 1
          @pending[@next_id] = queue
          @next_id
        end
        begin
          @transport.write({ "jsonrpc" => "2.0", "id" => id, "method" => method, "params" => params })
        rescue IOError, SystemCallError
          @lock.synchronize { @pending.delete(id) }
          raise broken_pipe_error
        end

        response = queue.pop(timeout:)
        if response.nil?
          @lock.synchronize { @pending.delete(id) }
          cancel(id)
          raise TimeoutError.new(method, timeout)
        end
        raise @lock.synchronize { @failure } if response.equal?(CRASHED)

        if (error = response["error"])
          raise ServerError.new(error["code"], error["message"].to_s)
        end

        response["result"]
      end

      def notify(method, params)
        raise @lock.synchronize { @failure } if failed?

        @transport.write({ "jsonrpc" => "2.0", "method" => method, "params" => params })
      rescue IOError, SystemCallError
        raise broken_pipe_error
      end

      def failed? = @lock.synchronize { !@failure.nil? }

      def failure = @lock.synchronize { @failure }

      # Waits for the reader thread to end (after the stream closes).
      def join(timeout = nil) = @reader.join(timeout)

      private

      # The pipe broke: the process is gone, so wait for the reader to see EOF.
      def broken_pipe_error
        @reader.join(5)
        @lock.synchronize { @failure } || ServerCrashed.new(nil, "")
      end

      def cancel(id)
        notify("$/cancelRequest", { "id" => id })
      rescue Error
        nil
      end

      def read_loop
        while (message = @transport.read)
          dispatch(message)
        end
      rescue StandardError => e
        @logger&.error("rblean: reader stopped: #{e.class}: #{e.message}")
      ensure
        fail_all
      end

      def dispatch(message)
        if message.key?("id") && !message.key?("method")
          queue = @lock.synchronize { @pending.delete(message["id"]) }
          queue&.push(message)
        elsif message.key?("id")
          # A request from the server (client/registerCapability, ...).
          @transport.write({ "jsonrpc" => "2.0", "id" => message["id"], "result" => nil })
        else
          @on_notification.call(message["method"], message["params"])
        end
      rescue StandardError => e
        @logger&.error("rblean: error while handling #{message["method"] || "response"}: #{e.class}: #{e.message}")
      end

      def fail_all
        failure = begin
          @on_eof.call
        rescue StandardError => e
          ServerCrashed.new(nil, e.message)
        end
        pending = @lock.synchronize do
          @failure ||= failure
          @pending.values.tap { @pending.clear }
        end
        pending.each { |q| q.push(CRASHED) }
      end
    end
  end
end
