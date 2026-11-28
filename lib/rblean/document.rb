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

    def goals(line:, column:, timeout: nil)
      @lock.synchronize do
        ensure_usable!
        sync!
        wait!(timeout)
        query_goals(line, column, timeout)
      end
    end

    def hover(line:, column:, timeout: nil)
      @lock.synchronize do
        ensure_usable!
        sync!
        wait!(timeout)
        query_hover(line, column, timeout)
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

    def inspect = "#<RbLean::Document #{name} version=#{@version}>"

    def goals_at(version, source, line:, column:)
      @lock.synchronize do
        restore!(version, source)
        query_goals(line, column, nil)
      end
    end

    def hover_at(version, source, line:, column:)
      @lock.synchronize do
        restore!(version, source)
        query_hover(line, column, nil)
      end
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

    def mark_for_resend! = @lock.synchronize { @resend = true }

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

    def restore!(version, source)
      ensure_usable!
      return if @opened && !@resend && @version == version && @sent_text == source

      @text = source
      sync!
      wait!(nil)
    end

    def build_result
      lines = Internal::Positions.lines(@text)
      raw = @diag_lock.synchronize { @diagnostics[@version] } || []
      messages = raw.map { |d| self.class.message_from_lsp(lines, d) }
      messages.sort_by! { |m| [m.span.start.line, m.span.start.column] }
      Result.new(messages:, source: @text, document: self, version: @version)
    end

    def query_goals(line, column, timeout)
      lines = Internal::Positions.lines(@text)
      result = @server.protocol.request("$/lean/plainGoal", {
                                          "textDocument" => { "uri" => uri },
                                          "position" => Internal::Positions.to_lsp(lines, line, column)
                                        }, timeout: timeout_for(timeout))
      return [] unless result

      Array(result["goals"]).map { |g| Goal.new(text: g) }
    rescue TimeoutError => e
      raise TimeoutError.new("goals", e.seconds)
    end

    def query_hover(line, column, timeout)
      lines = Internal::Positions.lines(@text)
      result = @server.protocol.request("textDocument/hover", {
                                          "textDocument" => { "uri" => uri },
                                          "position" => Internal::Positions.to_lsp(lines, line, column)
                                        }, timeout: timeout_for(timeout))
      return nil unless result

      contents = result["contents"]
      markdown = case contents
                 when Hash then contents["value"].to_s
                 when Array then contents.map { |c| c.is_a?(Hash) ? c["value"] : c }.join("\n\n")
                 else contents.to_s
                 end
      span = result["range"] && Internal::Positions.span_from_lsp(lines, result["range"])
      Hover.new(markdown:, span:)
    rescue TimeoutError => e
      raise TimeoutError.new("hover", e.seconds)
    end

    SEVERITIES = { 1 => :error, 2 => :warning, 3 => :information, 4 => :hint }.freeze
    private_constant :SEVERITIES

    def self.message_from_lsp(lines, diagnostic)
      Message.new(
        severity: SEVERITIES.fetch(diagnostic["severity"] || 1, :error),
        text: diagnostic["message"].to_s,
        span: Internal::Positions.span_from_lsp(lines, diagnostic.fetch("range"))
      )
    end
  end
end
