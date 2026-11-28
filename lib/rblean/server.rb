# frozen_string_literal: true

require "uri"
require "logger"

module RbLean
  # A running Lean language server (`lean --server`, or `lake serve` in a Lake
  # project). Safe to use from several threads: different documents are
  # elaborated in parallel, operations on one document are serialized.
  #
  # Locks are always taken in the order Document -> Server -> Transport.
  class Server
    # Lean waits this long after an edit before reporting, to avoid flicker in
    # editors. rblean has no use for it.
    SERVER_ARGS = ["-Dserver.reportDelayMs=0"].freeze
    STRICT_ARGS = ["-DwarningAsError=true"].freeze

    attr_reader :toolchain, :root, :timeout

    # @api private
    attr_reader :protocol

    @registry = []
    @registry_lock = Mutex.new

    class << self
      # @api private
      def register(server) = @registry_lock.synchronize { @registry << server }

      # @api private
      def unregister(server) = @registry_lock.synchronize { @registry.delete(server) }

      # @api private
      def close_all
        servers = @registry_lock.synchronize { @registry.dup }
        servers.each do |s|
          s.close
        rescue StandardError
          nil
        end
      end
    end

    def initialize(project: nil, lean: nil, strict: false, timeout: 60, scratch: 1, logger: nil)
      raise ArgumentError, "scratch must be at least 1" if scratch < 1

      @toolchain = Toolchain.detect(project:, lean:)
      @root = @toolchain.chdir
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
                  [@toolchain.lake!, "serve", "--", *args]
                else
                  [@toolchain.lean, "--server", *args]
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

    # Elaborates +source+ in an unnamed scratch document. May be called from
    # several threads; at most scratch: elaborations run at once.
    def elaborate(source, timeout: nil)
      ensure_open!
      doc = @scratch_pool.pop
      begin
        doc.update(source).elaborate(timeout:)
      rescue TimeoutError
        # Throw the runaway elaboration away together with its worker.
        doc.close
        doc = new_scratch_document
        raise
      ensure
        @scratch_pool.push(doc) if doc
      end
    end

    # Opens a named document (or returns it when already open). +name+ is
    # relative to the project root.
    def document(name, text = nil)
      ensure_open!
      uri = uri_for(name.to_s)
      @lock.synchronize do
        if (doc = @documents[uri])
          return doc
        end

        @documents[uri] = Document.new(self, name.to_s, uri, text.to_s)
      end.tap { |doc| doc.update(text.to_s) unless text.nil? }
    end

    # Reads a file from disk and opens it.
    def open_file(path)
      full = File.expand_path(path.to_s)
      text = File.read(full, encoding: Encoding::UTF_8)
      name = full.start_with?("#{@root}/") ? full.delete_prefix("#{@root}/") : full
      document(name).update(text)
    end

    # Open named documents.
    def documents = @lock.synchronize { @documents.values.reject(&:scratch?) }

    # shutdown -> exit, then TERM and KILL if Lean does not stop. Idempotent.
    def close
      @lock.synchronize do
        return if @closed

        @closed = true
      end
      if Process.pid == @pid
        begin
          @protocol.request("shutdown", nil, timeout: 5) unless @protocol.failed?
          @protocol.notify("exit", nil) unless @protocol.failed?
        rescue Error, IOError, SystemCallError
          nil
        end
        @process.terminate(grace: 5, term_grace: 2)
        @protocol.join(1)
      end
      Server.unregister(self)
      nil
    end

    def closed? = @closed

    # The Lean version, e.g. "4.37.0-rc1". The initialize response only carries
    # the protocol version ("0.3.0"), so this asks `lean --version` (once).
    def version = @toolchain.version

    def inspect = "#<RbLean::Server root=#{root} version=#{version.inspect}#{" closed" if closed?}>"

    private

    def start
      result = @protocol.request("initialize", {
                                   "processId" => Process.pid,
                                   "rootUri" => file_uri(@root),
                                   "clientInfo" => { "name" => "rblean", "version" => RbLean::VERSION },
                                   "capabilities" => {
                                     "textDocument" => {
                                       "hover" => { "contentFormat" => %w[markdown plaintext] },
                                       "publishDiagnostics" => { "versionSupport" => true }
                                     }
                                   },
                                   "initializationOptions" => { "hasWidgets" => false }
                                 }, timeout: @timeout)
      @server_info = result&.fetch("serverInfo", nil)
      @protocol.notify("initialized", {})
    end

    def ensure_open!
      raise ClosedError, "server is closed" if @closed
      raise ClosedError, "server was started in another process (fork is not supported)" if Process.pid != @pid

      failure = @protocol.failure
      raise failure if failure
    end

    def new_scratch_document
      n = @lock.synchronize { @scratch_seq += 1 }
      name = "RbLeanScratch_#{Process.pid}_#{n}.lean"
      uri = uri_for(name)
      doc = Document.new(self, name, uri, "", scratch: true)
      @lock.synchronize { @documents[uri] = doc }
      doc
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
