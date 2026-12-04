# frozen_string_literal: true

require "json"
require "uri"
require "logger"

module RbLean
  class Server
    # Not Lean's default 200 ms report delay: it only avoids editor flicker.
    SERVER_ARGS = ["-Dserver.reportDelayMs=0"].freeze
    STRICT_ARGS = ["-DwarningAsError=true"].freeze

    attr_reader :protocol

    @registry = []
    @registry_lock = Mutex.new

    class << self
      def register(server) = @registry_lock.synchronize { @registry << server }

      def unregister(server) = @registry_lock.synchronize { @registry.delete(server) }

      def close_all
        servers = @registry_lock.synchronize { @registry.dup }
        servers.each do |s|
          s.close
        rescue StandardError
          nil
        end
      end
    end

    def initialize(project: nil, strict: false, timeout: 60, scratch: 1, logger: nil)
      raise ArgumentError, "scratch must be at least 1" if scratch < 1

      toolchain = Toolchain.detect
      # Not only for project: elan shims read lean-toolchain from the working directory.
      @root = project ? File.expand_path(project.to_s) : Dir.pwd
      @timeout = timeout
      @debug = ENV["RBLEAN_DEBUG"] == "1"
      @logger = logger || (@debug ? Logger.new($stderr) : nil)
      @lock = Mutex.new
      @closed = false
      @pid = Process.pid
      @documents = {}
      @scratch_seq = 0
      @scratch_pool = Thread::Queue.new

      args = SERVER_ARGS + (strict ? STRICT_ARGS : [])
      command = if project
                  [File.join(File.dirname(toolchain.lean), "lake"), "serve", "--", *args]
                else
                  [toolchain.lean, "--server", *args]
                end
      @process = Internal::ChildProcess.new(command, chdir: @root, logger: @logger)
      Server.register(self)
      transport = Internal::Transport.new(@process.stdout, @process.stdin, logger: @logger, debug: @debug)
      @protocol = Internal::Protocol.new(
        transport,
        on_notification: method(:handle_notification),
        on_eof: method(:crash_error),
        logger: @logger
      )
      start
      scratch.times { @scratch_pool.push(new_scratch_document) }
    rescue StandardError
      @process&.terminate(grace: 0, term_grace: 1)
      Server.unregister(self)
      raise
    end

    def elaborate(source, timeout: nil)
      seconds = timeout || @timeout
      deadline = Internal::Deadline.after(seconds)
      # Not interruptible between taking and returning the document: a lost or closed one would starve the pool.
      Thread.handle_interrupt(Object => :never) do
        doc = Thread.handle_interrupt(Object => :on_blocking) { @scratch_pool.pop(timeout: deadline.remaining) }
        raise TimeoutError.new("elaborate", seconds) unless doc

        reusable = false
        begin
          result = Thread.handle_interrupt(Object => :immediate) { doc.elaborate(source, timeout: deadline.remaining) }
          reusable = true
          result
        rescue TimeoutError
          raise TimeoutError.new("elaborate", seconds)
        rescue Error
          reusable = true
          raise
        ensure
          # Not reused after a timeout or an interrupt: Lean may still be elaborating the old text.
          @scratch_pool.push(reusable ? doc : replace_scratch_document(doc))
        end
      end
    end

    def axioms(name, source, timeout: nil)
      text = "#{source}\n"
      # Not plain #print axioms: open namespaces shorten the names it prints (`open Classical` gives `choice`).
      result = elaborate("#{text}set_option pp.fullNames true in #print axioms #{name}\n", timeout:)
      printed = result.messages.select { |m| m.line == text.count("\n") + 1 }
      error = printed.find(&:error?)
      raise ArgumentError, error.text if error
      # Not merged: under `open`, a name can resolve to several constants and Lean prints each.
      raise ArgumentError, "#print axioms #{name} gave #{printed.size} results" unless printed.size == 1

      printed.first.text[/: \[(.*)\]\z/m, 1].to_s.split(/,\s+/)
    end

    def eval(term, source, timeout: nil)
      # Not left to the caller: Lean.toJson is outside Init, so a bare term would not elaborate.
      text = "import Lean.Data.Json\n#{source}\n"
      # Not plain #eval of the Json: it pretty-prints and wraps long values.
      # Not left to the source: with stderrAsMessages off, a panic's report would not reach the message.
      command = "set_option stderrAsMessages true in #eval IO.println (Lean.toJson (#{term})).compress"
      result = elaborate("#{text}#{command}\n", timeout:)
      printed = result.messages.select { |m| m.line >= text.count("\n") + 1 }
      error = printed.find(&:error?)
      raise ArgumentError, error.text if error

      output = printed.find(&:info?).text
      # Not parsed unless it is only the JSON line: #eval puts stderr, such as a panic's report, in the same message.
      raise ArgumentError, output unless output.count("\n") == 1

      JSON.parse(output)
    end

    def document(name)
      ensure_open!
      uri = uri_for(name.to_s)
      @lock.synchronize { @documents[uri] ||= Document.new(self, uri, @timeout) }
    end

    def close
      @lock.synchronize do
        return if @closed

        @closed = true
      end
      if Process.pid == @pid
        begin
          deadline = Internal::Deadline.after(5)
          @protocol.request("shutdown", nil, timeout: deadline.remaining) unless @protocol.failed?
          @protocol.notify("exit", nil, timeout: deadline.remaining) unless @protocol.failed?
        rescue Error, IOError, SystemCallError
          nil
        end
        @process.terminate(grace: 5, term_grace: 2)
      end
      Server.unregister(self)
      nil
    end

    def closed? = @closed

    private

    def start
      @protocol.request("initialize", {
                          "processId" => Process.pid,
                          "rootUri" => file_uri(@root),
                          "clientInfo" => { "name" => "rblean", "version" => RbLean::VERSION },
                          "capabilities" => {
                            "textDocument" => {
                              "publishDiagnostics" => { "versionSupport" => true }
                            }
                          },
                          "initializationOptions" => { "hasWidgets" => false }
                        }, timeout: @timeout)
      @protocol.notify("initialized", {}, timeout: @timeout)
    end

    def ensure_open!
      raise ClosedError, "server is closed" if @closed
      raise ClosedError, "server was started in another process (fork is not supported)" if Process.pid != @pid

      failure = @protocol.failure
      raise failure if failure
    end

    def new_scratch_document
      n = @lock.synchronize { @scratch_seq += 1 }
      uri = uri_for("RbLeanScratch_#{Process.pid}_#{n}.lean")
      doc = Document.new(self, uri, @timeout)
      @lock.synchronize { @documents[uri] = doc }
      doc
    end

    def replace_scratch_document(doc)
      doc.close
      new_scratch_document
    end

    def forget(doc)
      @lock.synchronize { @documents.delete(doc.uri) if @documents[doc.uri].equal?(doc) }
    end

    def uri_for(name) = file_uri(File.expand_path(name, @root))

    def file_uri(path)
      encoded = path.split("/", -1).map do |segment|
        URI.encode_www_form_component(segment).gsub("+", "%20")
      end.join("/")
      "file://#{encoded}"
    end

    def handle_notification(method, params)
      case method
      when "textDocument/publishDiagnostics"
        doc = @lock.synchronize { @documents[params["uri"]] }
        doc&.receive_diagnostics(params["version"], params["diagnostics"] || [])
      when "window/logMessage", "window/showMessage"
        log_message(params)
      end
    end

    def log_message(params)
      return unless @logger

      text = "lean: #{params["message"]}"
      case params["type"]
      when 1 then @logger.error(text)
      when 2 then @logger.warn(text)
      when 3 then @logger.info(text)
      else @logger.debug(text)
      end
    end

    def crash_error
      status = @process.status(timeout: 2)
      ServerCrashed.new(status, @process.stderr_tail)
    end
  end

  at_exit { Server.close_all }
end
