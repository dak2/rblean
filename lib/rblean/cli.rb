# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../rblean"

module RbLean
  class CLI
    EXIT_OK = 0
    EXIT_FAILED = 1
    EXIT_USAGE = 2
    EXIT_TOOLCHAIN = 3

    USAGE = <<~TEXT
      Usage:
        rblean check                       verify with lake check that the proofs are really correct
        rblean goals FILE:LINE:COL         print the goals at a position
        rblean version                     print the rblean and Lean versions

      Options:
        -d, --dir DIR         root of the Lake project (same name as lake's option)
            --lean PATH       the lean executable
            --json            print JSON (same name as lean's / lake's option)
            --paranoid        with check, also verify with the external checkers bundled with Lean
    TEXT

    class UsageError < StandardError; end

    def self.start(argv = ARGV, out: $stdout, err: $stderr) = new(out:, err:).run(argv)

    def initialize(out: $stdout, err: $stderr)
      @out = out
      @err = err
      @options = { dir: nil, lean: nil, json: false, paranoid: false }
    end

    def run(argv) = catch(:rblean_exit) { dispatch(argv) }

    private

    def dispatch(argv)
      args = parser.parse(argv)
      command = args.shift
      case command
      when "check" then run_check(args)
      when "goals" then run_goals(args)
      when "version" then run_version(args)
      when "axioms" then usage_error("axioms is planned for rblean 0.2")
      when nil, "help" then @out.puts(USAGE).then { command ? EXIT_OK : EXIT_USAGE }
      else usage_error("unknown command: #{command}")
      end
    rescue OptionParser::ParseError, UsageError => e
      usage_error(e.message)
    rescue ToolchainNotFound, ServerCrashed, CheckerUnavailable => e
      @err.puts("rblean: #{e.message}")
      EXIT_TOOLCHAIN
    rescue Error => e
      @err.puts("rblean: #{e.message}")
      EXIT_TOOLCHAIN
    end

    def parser
      OptionParser.new do |o|
        o.banner = USAGE
        o.on("-d", "--dir DIR") { |v| @options[:dir] = v }
        o.on("--lean PATH") { |v| @options[:lean] = v }
        o.on("--json") { @options[:json] = true }
        o.on("--paranoid") { @options[:paranoid] = true }
        o.on("-h", "--help") do
          @out.puts(USAGE)
          throw :rblean_exit, EXIT_OK
        end
      end
    end

    def usage_error(message)
      @err.puts("rblean: #{message}")
      @err.puts(USAGE)
      EXIT_USAGE
    end

    def run_check(args)
      raise UsageError, "check takes no arguments (it checks the whole project)" unless args.empty?
      raise UsageError, "check needs -d DIR (the Lake project root)" unless @options[:dir]

      report = RbLean.check(project: @options[:dir], paranoid: @options[:paranoid], lean: @options[:lean])
      if @options[:json]
        @out.puts(JSON.pretty_generate(report.raw))
      else
        print_report(report)
      end
      report.success? ? EXIT_OK : EXIT_FAILED
    end

    def print_report(report)
      @out.puts("judgement: #{report.judgement}#{" (not sandboxed)" if report.sandboxed == false}")
      if report.steps.empty?
        @out.puts([report.raw["stdout"], report.raw["stderr"]].compact.join.strip)
        return
      end
      report.steps.each do |name, step|
        if step.is_a?(Hash)
          step.each { |kernel, s| print_step("#{name}/#{kernel}", s) }
        else
          print_step(name, step)
        end
      end
    end

    def print_step(name, step)
      return unless step.is_a?(CheckReport::Step)

      @out.puts("  #{name}: #{step.judgement}")
      return if step.success? || step.output.to_s.strip.empty?

      step.output.to_s.each_line { |l| @out.puts("    #{l.chomp}") }
    end

    def run_goals(args)
      raise UsageError, "goals takes FILE:LINE:COL" unless args.size == 1

      file, line, column = parse_location(args.first)
      raise UsageError, "no such file: #{file}" unless File.file?(file)

      RbLean.open(project: @options[:dir], lean: @options[:lean]) do |lean|
        doc = lean.open_file(file)
        result = doc.elaborate
        goals = doc.goals(line:, column:)
        if @options[:json]
          @out.puts(JSON.generate({
                                    "goals" => goals.map(&:text),
                                    "messages" => result.errors.map { |m| message_json(m) }
                                  }))
        else
          result.errors.each { |m| @err.puts("#{file}:#{m}") }
          @out.puts(goals.empty? ? "no goals" : goals.map(&:text).join("\n\n"))
        end
        result.success? ? EXIT_OK : EXIT_FAILED
      end
    end

    def parse_location(arg)
      m = arg.match(/\A(.+):(\d+):(\d+)\z/)
      raise UsageError, "expected FILE:LINE:COL, got #{arg}" unless m

      line = Integer(m[2], 10)
      raise UsageError, "LINE starts at 1" if line < 1

      [m[1], line, Integer(m[3], 10)]
    end

    def message_json(m)
      {
        "severity" => m.severity.to_s,
        "pos" => { "line" => m.span.start.line, "column" => m.span.start.column },
        "endPos" => { "line" => m.span.stop.line, "column" => m.span.stop.column },
        "data" => m.text
      }
    end

    def run_version(args)
      raise UsageError, "version takes no arguments" unless args.empty?

      @out.puts("rblean #{RbLean::VERSION}")
      tc = RbLean.toolchain(project: @options[:dir], lean: @options[:lean])
      @out.puts("Lean #{tc.version} (#{tc.lean})")
      EXIT_OK
    end
  end
end
