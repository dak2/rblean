# frozen_string_literal: true

require "json"
require "open3"
require "tmpdir"

module RbLean
  module Batch
    SEVERITIES = { "error" => :error, "warning" => :warning, "information" => :information }.freeze
    private_constant :SEVERITIES

    module_function

    def elaborate(source, project:, strict:, timeout:)
      deadline = Internal::Deadline.after(timeout)
      text = source.to_s.dup.freeze
      utf8 = utf8_source(text, "source")
      Dir.mktmpdir("rblean") do |dir|
        path = File.join(dir, "RbLeanBatch.lean")
        File.binwrite(path, utf8)
        run(path, text, project:, strict:, deadline:, seconds: timeout, method_name: "elaborate")
      end
    end

    def elaborate_file(path, project:, strict:, timeout:)
      deadline = Internal::Deadline.after(timeout)
      full = File.expand_path(path.to_s)
      text = File.read(full, encoding: Encoding::UTF_8).freeze
      utf8_source(text, full)
      run(full, text, project:, strict:, deadline:, seconds: timeout, method_name: "elaborate_file")
    end

    def run(path, source, project:, strict:, deadline:, seconds:, method_name:)
      lean = Toolchain.detect.lean
      args = ["--json", *(strict ? Server::STRICT_ARGS : []), path]
      command = project ? [File.join(File.dirname(lean), "lake"), "env", lean, *args] : [lean, *args]
      chdir = project ? File.expand_path(project.to_s) : Dir.pwd
      captured = capture(command, chdir:, deadline:)
      raise TimeoutError.new(method_name, seconds) unless captured

      stdout, stderr, status = captured
      messages = parse(stdout)
      if !status.success? && messages.none?(&:error?)
        # Not stdout: its lines are already messages, and the JSON ones would come back as raw JSON.
        detail = stderr.strip
        text = detail.empty? ? "lean exited with #{status.inspect}" : detail
        messages << Message.new(severity: :error, text:, span: origin_span)
      end
      Result.new(messages:, source:)
    end

    def parse(stdout)
      messages = stdout.each_line.filter_map do |line|
        line = line.chomp
        next if line.strip.empty?

        json = begin
          JSON.parse(line)
        rescue JSON::ParserError
          nil
        end
        from_json(json) || Message.new(severity: :information, text: line, span: origin_span)
      end
      # Sorted like Document#elaborate, so both entry points order the same messages the same way.
      messages.each_with_index.sort_by { |m, i| [m.line, m.column, i] }.map(&:first)
    end

    def from_json(json)
      return unless json.is_a?(Hash) && json.key?("severity")

      start = position(json["pos"])
      return unless start

      Message.new(
        # Not fetch without a default: Document reads an unknown severity as an error too.
        severity: SEVERITIES.fetch(json["severity"], :error),
        text: json["data"].to_s,
        span: Span.new(start:, stop: position(json["endPos"]) || start)
      )
    end

    def position(pos)
      return unless pos.is_a?(Hash) && pos["line"].is_a?(Integer) && pos["column"].is_a?(Integer)

      Position.new(line: pos["line"], column: pos["column"])
    end

    def origin_span
      origin = Position.new(line: 1, column: 0)
      Span.new(start: origin, stop: origin)
    end

    # Checked like Document#elaborate; lean reads the file as UTF-8, so other encodings are transcoded.
    def utf8_source(text, name)
      # US-ASCII too: under a C locale, File.read and literals hand UTF-8 text over tagged so.
      utf8 = [Encoding::BINARY, Encoding::US_ASCII].include?(text.encoding) ? text.dup.force_encoding(Encoding::UTF_8) : text
      raise ArgumentError, "#{name} is not valid #{utf8.encoding}" unless utf8.valid_encoding?

      utf8.encode(Encoding::UTF_8)
    rescue EncodingError => e
      # Not left as an EncodingError: callers rescue ArgumentError for a bad source, as Document raises.
      raise ArgumentError, "#{name} cannot be converted to UTF-8: #{e.message}"
    end

    # Returns nil when the deadline passes.
    def capture(command, chdir:, deadline:)
      # Not interruptible while starting or killing lean: an interrupt there would leave lean running,
      # and popen3 would then wait for it.
      Thread.handle_interrupt(Object => :never) do
        # Not the child alone: lake env runs lean as its own child, which would outlive a killed lake.
        Open3.popen3(*command, chdir:, pgroup: true) do |stdin, stdout, stderr, wait|
          Thread.handle_interrupt(Object => :immediate) { collect(stdin, stdout, stderr, wait, deadline) }
        ensure
          # Not only on timeout: in its own process group lean misses Ctrl-C, and popen3 would wait for it.
          kill_group(wait.pid)
        end
      end
    end

    def collect(stdin, stdout, stderr, wait, deadline)
      stdin.close
      readers = [stdout, stderr].map do |io|
        Thread.new { io.read.force_encoding(Encoding::UTF_8).scrub }
      end
      # Not reported: on timeout popen3 closes the pipes under the readers, and their output is dropped anyway.
      readers.each { |t| t.report_on_exception = false }
      return unless wait.join(deadline.remaining)

      # Not left to end by itself: a process lean started keeps the pipes open, and the readers would wait for it.
      kill_group(wait.pid)
      return unless readers.all? { |t| t.join(deadline.remaining) }

      [*readers.map(&:value), wait.value]
    end

    def kill_group(pid)
      Process.kill("KILL", -pid)
    rescue Errno::ESRCH, Errno::EPERM
      # EPERM: macOS answers so for a group left with only zombies.
      nil
    end
    private_class_method :run, :from_json, :position, :origin_span, :utf8_source, :capture, :collect, :kill_group
  end
end
