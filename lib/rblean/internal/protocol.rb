# frozen_string_literal: true

module RbLean
  module Internal
    class Protocol
      Outgoing = Data.define(:message, :reply, :acknowledge)
      private_constant :Outgoing

      def initialize(transport, on_notification:, on_eof:, logger: nil)
        @transport = transport
        @on_notification = on_notification
        @on_eof = on_eof
        @logger = logger
        @lock = Mutex.new
        @next_id = 0
        @pending = {}
        @failure = nil
        @outbox = Thread::Queue.new
        # Not written by the callers or the reader: a full pipe would block them past any timeout.
        @writer = Thread.new { write_loop }
        @writer.report_on_exception = false
        @reader = Thread.new { read_loop }
        @reader.report_on_exception = false
      end

      def request(method, params, timeout: nil)
        # Not a shared ConditionVariable: one queue per request wakes only its caller.
        queue = Thread::Queue.new
        id = @lock.synchronize do
          raise @failure if @failure

          @next_id += 1
          @pending[@next_id] = queue
          @next_id
        end
        post({ "jsonrpc" => "2.0", "id" => id, "method" => method, "params" => params }, reply: queue)

        response = receive(queue, timeout:)
        if response.nil?
          cancel(id)
          raise TimeoutError.new(method, timeout)
        end

        if (error = response["error"])
          raise ServerError.new(error["code"], error["message"].to_s)
        end

        response["result"]
      ensure
        @lock.synchronize { @pending.delete(id) } if id
      end

      def notify(method, params, timeout: nil)
        queue = Thread::Queue.new
        @lock.synchronize do
          raise @failure if @failure

          @pending[queue] = queue
        end
        post({ "jsonrpc" => "2.0", "method" => method, "params" => params }, reply: queue, acknowledge: true)
        raise TimeoutError.new(method, timeout) if receive(queue, timeout:).nil?

        nil
      ensure
        @lock.synchronize { @pending.delete(queue) } if queue
      end

      def failed? = !failure.nil?

      def failure = @lock.synchronize { @failure }

      private

      def post(message, reply: nil, acknowledge: false)
        @outbox.push(Outgoing.new(message:, reply:, acknowledge:))
      rescue ClosedQueueError
        nil
      end

      def receive(queue, timeout: nil)
        received = queue.pop(timeout:)
        raise received if received.is_a?(Exception)

        received
      end

      def cancel(id)
        post({ "jsonrpc" => "2.0", "method" => "$/cancelRequest", "params" => { "id" => id } })
      end

      def write_loop
        while (outgoing = @outbox.pop)
          write(outgoing) unless failed?
        end
      end

      def write(outgoing)
        @transport.write(outgoing.message)
        outgoing.reply.push(:written) if outgoing.acknowledge
      rescue IOError, SystemCallError => e
        fail_all("write failed: #{e.class}: #{e.message}")
      rescue StandardError => e
        if outgoing.reply
          outgoing.reply.push(e)
        else
          @logger&.error("rblean: could not write a message: #{e.class}: #{e.message}")
        end
      end

      def read_loop
        reason = nil
        while (message = @transport.read)
          dispatch(message)
        end
      rescue StandardError => e
        reason = "reader stopped: #{e.class}: #{e.message}"
        @logger&.error("rblean: #{reason}")
      ensure
        fail_all(reason)
      end

      def dispatch(message)
        if message.key?("id") && !message.key?("method")
          queue = @lock.synchronize { @pending.delete(message["id"]) }
          queue&.push(message)
        elsif message.key?("id")
          post({ "jsonrpc" => "2.0", "id" => message["id"], "result" => nil })
        else
          @on_notification.call(message["method"], message["params"])
        end
      rescue StandardError => e
        @logger&.error("rblean: error while handling #{message["method"] || "response"}: #{e.class}: #{e.message}")
      end

      def fail_all(reason)
        failure = begin
          @on_eof.call
        rescue StandardError => e
          ServerCrashed.new(nil, e.message)
        end
        failure = ServerCrashed.new(failure.status, failure.stderr, reason:) if reason
        pending, recorded = @lock.synchronize do
          @failure ||= failure
          [@pending.values.tap { @pending.clear }, @failure]
        end
        @outbox.close
        pending.each { _1.push(recorded) }
      end
    end
  end
end
