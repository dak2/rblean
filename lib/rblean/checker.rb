# frozen_string_literal: true

require "json"

module RbLean
  # Runs `lake check --json` at the project root. Every judgement is Lake's:
  # rblean only runs it and mirrors the report.
  module Checker
    module_function

    def check(project:, paranoid: false, lean: nil, timeout: nil)
      root = File.expand_path(project.to_s)
      unless %w[lakefile.lean lakefile.toml].any? { |f| File.file?(File.join(root, f)) }
        raise CheckerUnavailable, "#{root} is not a Lake project (no lakefile.lean or lakefile.toml)"
      end

      toolchain = Toolchain.detect(project: root, lean:)
      command = [toolchain.lake!, "check", "--json", *("--paranoid" if paranoid)]
      stdout, stderr, status = Batch.capture(command, chdir: root, timeout:, method_name: "check")

      if status.exitstatus == 2
        raise CheckerUnavailable, (stderr.strip.empty? ? stdout.strip : stderr.strip)
      end

      raw = parse_report(stdout)
      unless raw
        detail = [stderr, stdout].map(&:strip).reject(&:empty?).join("\n")
        raise CheckerUnavailable, "lake check printed no JSON report (exit #{status.exitstatus}): #{detail}"
      end

      report(raw)
    end

    # The report is the last JSON object on stdout.
    def parse_report(stdout)
      text = stdout.strip
      candidates = [text]
      idx = text.rindex(/^\{/)
      candidates << text[idx..] if idx
      candidates.each do |c|
        json = JSON.parse(c)
        return json if json.is_a?(Hash) && json.key?("judgement")
      rescue JSON::ParserError
        next
      end
      nil
    end

    def report(raw)
      steps = (raw["report"] || {}).to_h do |key, value|
        [key, key == "kernel_reports" ? value.to_h { |k, v| [k, step(v)] } : step(value)]
      end
      CheckReport.new(judgement: raw["judgement"].to_s, sandboxed: raw["sandboxed"] == true, steps:, raw:)
    end

    def step(value)
      return value unless value.is_a?(Hash) && value.key?("judgement")

      CheckReport::Step.new(judgement: value["judgement"].to_s, output: output_text(value["output"]))
    end

    # Output is {"str": ...} or {"proc": {"stdout": ..., "stderr": ...}} in Lake's JSON.
    def output_text(output)
      case output
      when String then output
      when Hash
        if output.key?("str")
          v = output["str"]
          v.is_a?(Hash) ? v.values.join : v.to_s
        elsif output.key?("proc")
          v = output["proc"]
          v.is_a?(Hash) ? [v["stdout"], v["stderr"]].compact.join : Array(v).join
        else
          output.values.map(&:to_s).join
        end
      else output.to_s
      end
    end
  end
end
