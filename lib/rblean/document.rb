# frozen_string_literal: true

module RbLean
  class Document
    attr_reader :name, :uri

    def initialize(server, name, uri, text, scratch: false)
      @server = server
      @name = name
      @uri = uri
      @scratch = scratch
      @lock = Mutex.new
      @diag_lock = Mutex.new
      @text = text.to_s.dup.freeze
      @version = 0
      @sent_text = nil
      @resend = false
      @opened = false
      @closed = false
      @diagnostics = {}
    end

    def text = @lock.synchronize { @text }

    def version = @lock.synchronize { @version }

    def scratch? = @scratch

    def closed? = @closed || @server.closed?

    def update(text)
      @lock.synchronize do
        ensure_usable!
        @text = text.to_s.dup.freeze
        sync!
      end
      self
    end

    def elaborate(timeout: nil)
      @lock.synchronize do
        ensure_usable!
        sync!
        wait!(timeout)
        build_result
      end
    end

    def close
      @lock.synchronize do
        return if @closed

        @closed = true
        begin
          @server.protocol.notify("textDocument/didClose", { "textDocument" => { "uri" => uri } }) if @opened && !@server.closed?
        rescue Error
          nil
        end
      end
      @server.__send__(:forget, self)
      nil
    end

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

    private

    def ensure_usable!
      raise ClosedError, "document #{name} is closed" if @closed

      @server.__send__(:ensure_open!)
    end

    def timeout_for(timeout) = timeout || @server.timeout

    def sync!
      return if @opened && !@resend && @sent_text.equal?(@text)

      protocol = @server.protocol
      @version += 1
      @diag_lock.synchronize { @diagnostics.delete_if { |v, _| v < @version } }
      # Not incremental changes: Lean reuses the unchanged prefix of the full text.
      if @opened
        protocol.notify("textDocument/didChange", {
                          "textDocument" => { "uri" => uri, "version" => @version },
                          "contentChanges" => [{ "text" => @text }]
                        })
      else
        protocol.notify("textDocument/didOpen", {
                          "textDocument" => { "uri" => uri, "languageId" => "lean4", "version" => @version, "text" => @text }
                        })
        @opened = true
      end
      @sent_text = @text
      @resend = false
    end

    def wait!(timeout)
      seconds = timeout_for(timeout)
      @server.protocol.request("textDocument/waitForDiagnostics",
                               { "uri" => uri, "version" => @version }, timeout: seconds)
    rescue TimeoutError
      @resend = true
      raise TimeoutError.new("elaborate", seconds)
    end

    def build_result
      lines = Internal::Positions.lines(@text)
      raw = @diag_lock.synchronize { @diagnostics[@version] } || []
      messages = raw.map { |d| self.class.message_from_lsp(lines, d) }
      messages.sort_by! { |m| [m.span.start.line, m.span.start.column] }
      Result.new(messages:, source: @text)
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
  end
end
