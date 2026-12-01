# frozen_string_literal: true

module RbLean
  class Document
    attr_reader :uri

    def initialize(server, uri)
      @server = server
      @uri = uri
      @version = 0
      @opened = false
      @diag_lock = Mutex.new
      @diagnostics = {}
    end

    def elaborate(source, deadline)
      text = source.to_s.dup.freeze
      sync!(text, deadline)
      @server.protocol.request("textDocument/waitForDiagnostics",
                               { "uri" => uri, "version" => @version }, timeout: deadline.remaining)
      build_result(text)
    end

    def close
      if @opened && !@server.closed?
        begin
          # Not waited for: a failure would be ignored anyway, and a stuck pipe must not hold up the caller.
          @server.protocol.notify("textDocument/didClose", { "textDocument" => { "uri" => uri } }, timeout: 0)
        rescue Error
          nil
        end
      end
      @server.__send__(:forget, self)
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

    def sync!(text, deadline)
      @version += 1
      @diag_lock.synchronize { @diagnostics.delete_if { |v, _| v < @version } }
      notification = text_notification(text)
      # Not set after notify returns: a timed-out didOpen is still delivered by the writer, so close must send didClose.
      @opened = true
      @server.protocol.notify(*notification, timeout: deadline.remaining)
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
