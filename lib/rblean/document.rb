# frozen_string_literal: true

module RbLean
  class Document
    attr_reader :uri

    def initialize(server, uri, timeout)
      @server = server
      @protocol = nil
      @uri = uri
      @timeout = timeout
      # Not a Mutex: waiting for the document must end at the caller's deadline.
      @token = Thread::SizedQueue.new(1)
      @token.push(true)
      @closed = false
      @version = 0
      @opened = false
      @lost = false
      @builds = {}
      @text = nil
      @diag_lock = Mutex.new
      @diagnostics = {}
    end

    def elaborate(source, timeout: nil)
      elaborated("elaborate", source, timeout) { |text, _| build_result(text) }
    end

    def goals(source, line:, column:, timeout: nil)
      at("$/lean/plainGoal", "goals", source, line, column, timeout) do |result|
        # Not [] for null: null means no tactic at the position, while [] means every goal is closed.
        result&.fetch("goals")&.map { |g| Goal.new(text: g) }
      end
    end

    def term_goal(source, line:, column:, timeout: nil)
      at("$/lean/plainTermGoal", "term_goal", source, line, column, timeout) do |result|
        result && Goal.new(text: result.fetch("goal"))
      end
    end

    def axioms(name, source, timeout: nil) = @server.__send__(:axioms_in, self, name, source, timeout)

    def declarations(source, timeout: nil) = @server.__send__(:declarations_in, self, source, timeout)

    def declaration_axioms(source, timeout: nil) = @server.__send__(:declaration_axioms_in, self, source, timeout)

    # Waits for a call already running on this document, so its didClose cannot overtake that call's text.
    def close
      locked(Internal::Deadline.after(nil)) do
        next if @closed

        @closed = true
        close_on_server
        @text = nil
      end
      @server.__send__(:forget, self)
      nil
    end

    def closed? = @closed

    def receive_diagnostics(version, diagnostics)
      @diag_lock.synchronize do
        current = @version
        # Not dropped: a notification without a version is for the newest text.
        version ||= current
        next if version < current

        @diagnostics.delete_if { |v, _| v < version }
        @diagnostics[version] = diagnostics
      end
    end

    SEVERITIES = { 1 => :error, 2 => :warning, 3 => :information, 4 => :hint }.freeze
    private_constant :SEVERITIES

    def self.message_from_lsp(lines, diagnostic)
      Message.new(
        severity: SEVERITIES.fetch(diagnostic["severity"] || 1, :error),
        text: diagnostic["message"].to_s,
        # Not range first: Lean cuts a multi-line range at the next line and keeps the real end in fullRange.
        span: Internal::Positions.span_from_lsp(lines, diagnostic["fullRange"] || diagnostic.fetch("range"))
      )
    end

    private

    def elaborated(name, source, timeout)
      seconds = timeout || @timeout
      deadline = Internal::Deadline.after(seconds)
      text = source.to_s.dup.freeze
      # Not sent as given: the JSON generator refuses non-ASCII bytes tagged US-ASCII.
      utf8 = utf8_text(text)
      locked(deadline) do
        # Not sent once the deadline has passed while waiting: it would replace the text of the call that held the document.
        raise TimeoutError.new(name, seconds) if deadline.remaining&.zero?
        raise ClosedError, "document is closed" if @closed

        @server.__send__(:ensure_open!)
        follow_server!
        follow_builds!
        # Not resent when unchanged: goals after elaborate would otherwise make Lean elaborate the same text again.
        sync!(utf8, deadline) unless @opened && !@lost && utf8 == @text
        @protocol.request("textDocument/waitForDiagnostics",
                          { "uri" => uri, "version" => @version }, timeout: deadline.remaining)
        yield text, deadline
      end
    rescue TimeoutError
      raise TimeoutError.new(name, seconds)
    end

    def at(method, name, source, line, column, timeout)
      raise ArgumentError, "line must be at least 1" if line < 1
      raise ArgumentError, "column must be at least 0" if column.negative?

      elaborated(name, source, timeout) do |text, deadline|
        position = Internal::Positions.to_lsp(Internal::Positions.lines(text), line, column)
        yield @protocol.request(method, { "textDocument" => { "uri" => uri }, "position" => position },
                                timeout: deadline.remaining)
      end
    end

    def locked(deadline, &)
      # Not interruptible between taking and returning the token: a lost token would block the document for good.
      Thread.handle_interrupt(Object => :never) do
        token = Thread.handle_interrupt(Object => :on_blocking) { @token.pop(timeout: deadline.remaining) }
        raise TimeoutError.new("lock", deadline.remaining) unless token

        begin
          Thread.handle_interrupt(Object => :immediate, &)
        ensure
          @token.push(token)
        end
      end
    end

    # Checked like Batch: US-ASCII as UTF-8, and a source that can't become UTF-8 as an ArgumentError.
    def utf8_text(text)
      utf8 = [Encoding::BINARY, Encoding::US_ASCII].include?(text.encoding) ? text.dup.force_encoding(Encoding::UTF_8) : text
      raise ArgumentError, "source is not valid #{utf8.encoding}" unless utf8.valid_encoding?

      utf8.encode(Encoding::UTF_8)
    rescue EncodingError => e
      raise ArgumentError, "source cannot be converted to UTF-8: #{e.message}"
    end

    def sync!(text, deadline)
      # Not interruptible outside notify: the state and what Lean was sent must not drift apart.
      Thread.handle_interrupt(Object => :never) do
        reopen! if @lost
        was_opened = @opened
        @version += 1
        @text = nil
        @diag_lock.synchronize { @diagnostics.delete_if { |v, _| v < @version } }
        notification = text_notification(text)
        # Not set after notify returns: a timed-out didOpen is still delivered by the writer, so close must send didClose.
        @opened = true
        begin
          Thread.handle_interrupt(Object => :immediate) do
            @protocol.notify(*notification, timeout: deadline.remaining)
          end
        rescue TimeoutError
          # Queued: the writer still sends it.
          @text = text
          raise
        rescue StandardError
          # Not sent: the writer refused the message, or the server is gone.
          @opened = was_opened
          raise
        rescue Exception # rubocop:disable Lint/RescueException
          # Not known whether it was queued: the next call starts the document again.
          @lost = true
          raise
        end
        @text = text
      end
    end

    # Not didChange after a restart: the new lean has never seen this document.
    def follow_server!
      current = @server.__send__(:protocol)
      return if current.equal?(@protocol)

      @protocol = current
      @opened = false
      @text = nil
    end

    # Not didChange after `lake build`: Lean keeps the modules it loaded as long as the imports read the same.
    def follow_builds!
      builds = @server.__send__(:builds)
      @lost = true if @opened && builds != @builds
      @builds = builds
    end

    def reopen!
      close_on_server
      @lost = false
    end

    def close_on_server
      if @opened && !@server.closed?
        begin
          # Not waited for: a failure would be ignored anyway, and a stuck pipe must not hold up the caller.
          @protocol.notify("textDocument/didClose", { "textDocument" => { "uri" => uri } }, timeout: 0)
        rescue Error
          nil
        end
      end
      @opened = false
    end

    def text_notification(text)
      # Not incremental changes: Lean reuses the unchanged prefix of the full text.
      if @opened
        ["textDocument/didChange", {
          "textDocument" => { "uri" => uri, "version" => @version },
          "contentChanges" => [{ "text" => text }]
        }]
      else
        ["textDocument/didOpen", {
          "textDocument" => { "uri" => uri, "languageId" => "lean4", "version" => @version, "text" => text }
        }]
      end
    end

    def build_result(text)
      lines = Internal::Positions.lines(text)
      raw = @diag_lock.synchronize { @diagnostics[@version] } || []
      messages = raw.map { |d| self.class.message_from_lsp(lines, d) }
      messages.sort_by! { |m| [m.span.start.line, m.span.start.column] }
      Result.new(messages:, source: text)
    end
  end
end
