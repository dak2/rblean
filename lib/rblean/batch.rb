# frozen_string_literal: true

require "json"
require "open3"
require "tempfile"
require "tmpdir"

module RbLean
  # One-shot elaboration without a server: `lean --json FILE`, or
  # `lake env lean --json FILE` at the root of a Lake project.
  module Batch
    SEVERITIES = { "error" => :error, "warning" => :warning, "information" => :information, "info" => :information }.freeze
    private_constant :SEVERITIES

    module_function

    def elaborate(source, project: nil, lean: nil, strict: false, timeout: nil)
      Dir.mktmpdir("rblean") do |dir|
        path = File.join(dir, "RbLeanBatch.lean")
        File.write(path, source)
        run(path, source, project:, lean:, strict:, timeout:)
      end
    end

    def elaborate_file(path, project: nil, lean: nil, strict: false, timeout: nil)
      full = File.expand_path(path.to_s)
      run(full, File.read(full, encoding: Encoding::UTF_8), project:, lean:, strict:, timeout:)
    end

    def run(path, source, project:, lean:, strict:, timeout:)
      toolchain = Toolchain.detect(project:, lean:)
      args = ["--json", *(strict ? Server::STRICT_ARGS : []), path]
      command = project ? [toolchain.lake!, "env", toolchain.lean, *args] : [toolchain.lean, *args]
      stdout, stderr, status = capture(command, chdir: toolchain.chdir, timeout:)
      messages = parse(stdout)
      if !status.success? && messages.none?(&:error?)
        text = [stderr, stdout].map(&:strip).reject(&:empty?).first || "lean exited with #{status.inspect}"
        messages << Message.new(severity: :error, text:, span: origin_span)
      end
      Result.new(messages:, source:)
    end

    # One JSON object per line; anything else becomes an :information message.
    def parse(stdout)
      stdout.each_line.filter_map do |line|
        line = line.chomp
        next if line.strip.empty?

        json = begin
          JSON.parse(line)
        rescue JSON::ParserError
          nil
        end
        if json.is_a?(Hash) && json.key?("severity")
          from_json(json)
        else
          Message.new(severity: :information, text: line, span: origin_span)
        end
      end
    end

    def from_json(json)
      start = position(json["pos"]) || Position.new(line: 1, column: 0)
      stop = position(json["endPos"]) || start
      Message.new(
        severity: SEVERITIES.fetch(json["severity"], :information),
        text: json["data"].to_s,
        span: Span.new(start:, stop:)
      )
    end

    def position(pos)
      return nil unless pos.is_a?(Hash)

      Position.new(line: pos.fetch("line"), column: pos.fetch("column"))
    end

    def origin_span
      origin = Position.new(line: 1, column: 0)
      Span.new(start: origin, stop: origin)
    end

    # Like Open3.capture3, but KILLs the process and raises TimeoutError after +timeout+ seconds.
    def capture(command, chdir:, timeout:, method_name: "elaborate")
      Open3.popen3(*command, chdir:) do |stdin, stdout, stderr, wait|
        stdin.close
        out_reader = Thread.new { stdout.read }
        err_reader = Thread.new { stderr.read }
        unless wait.join(timeout)
          begin
            Process.kill("KILL", wait.pid)
          rescue Errno::ESRCH
            nil
          end
          wait.join
          raise TimeoutError.new(method_name, timeout)
        end
        [out_reader.value.to_s.force_encoding(Encoding::UTF_8).scrub,
         err_reader.value.to_s.force_encoding(Encoding::UTF_8).scrub,
         wait.value]
      end
    end
  end
end
