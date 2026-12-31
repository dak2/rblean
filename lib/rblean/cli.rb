# frozen_string_literal: true

require "json"
require "open3"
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
        rblean axioms FILE [NAME]          print the axioms NAME (or each declaration in FILE) depends on
        rblean version                     print the rblean and Lean versions

      Options:
        -d, --dir DIR         root of the Lake project, default . (same name as lake's option)
            --json            with goals, print JSON (same name as lean's option)
    TEXT

    class UsageError < StandardError; end

    def self.start(argv, out: $stdout, err: $stderr) = new(out:, err:).run(argv)

    def initialize(out:, err:)
      @out = out
      @err = err
      @options = {}
    end

    def run(argv) = catch(:rblean_exit) { dispatch(argv) }

    private

    def dispatch(argv)
      args = parser.parse(argv)
      return run_version(args) if @options[:version]

      command = args.shift
      case command
      when "check" then run_check(args)
      when "goals" then run_goals(args)
      when "axioms" then run_axioms(args)
      when "version" then run_version(args)
      when nil then usage_error("no command")
      else usage_error("unknown command: #{command}")
      end
    rescue OptionParser::ParseError, UsageError => e
      usage_error(e.message)
    rescue Error => e
      @err.puts("rblean: #{e.message}")
      EXIT_TOOLCHAIN
    end

    def parser
      OptionParser.new do |o|
        o.on("-d", "--dir DIR") { |v| @options[:dir] = v }
        o.on("--json") { @options[:json] = true }
        # Not OptionParser's own --version: it exits with "version unknown".
        o.on("-v", "--version") { @options[:version] = true }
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

      report = RbLean.check(project: @options[:dir] || Dir.pwd)
      @out.print(report.output)
      report.success? ? EXIT_OK : EXIT_FAILED
    end

    def run_goals(args)
      raise UsageError, "goals takes FILE:LINE:COL" unless args.size == 1

      file, line, column = parse_location(args.first)
      raise UsageError, "no such file: #{file}" unless File.file?(file)

      source = File.read(file, encoding: Encoding::UTF_8)
      RbLean.start(project: @options[:dir] || Dir.pwd) do |lean|
        # Not a scratch name: in a Lake project the file's own path decides its module.
        doc = lean.document(File.expand_path(file))
        result = doc.elaborate(source)
        goals = doc.goals(source, line:, column:)
        if @options[:json]
          @out.puts(JSON.generate({
                                    "goals" => goals&.map(&:text),
                                    "messages" => result.errors.map { |m| message_json(m) }
                                  }))
        else
          result.errors.each { |m| @err.puts("#{file}:#{m.line}:#{m.column}: error: #{m.text}") }
          text = if goals.nil? then "no tactic here"
                 elsif goals.empty? then "no goals"
                 else goals.map(&:text).join("\n\n")
                 end
          @out.puts(text)
        end
        result.success? ? EXIT_OK : EXIT_FAILED
      end
    end

    def run_axioms(args)
      raise UsageError, "axioms takes FILE [NAME]" unless [1, 2].include?(args.size)

      file, name = args
      raise UsageError, "no such file: #{file}" unless File.file?(file)

      source = File.read(file, encoding: Encoding::UTF_8)
      RbLean.start(project: @options[:dir] || Dir.pwd) do |lean|
        # Not a scratch name: the module name, which the file's path decides, goes into generated names.
        doc = lean.document(File.expand_path(file))
        name ? print_axioms(doc, name, source) : print_declaration_axioms(doc, file, source)
      end
    end

    def print_axioms(doc, name, source)
      axioms = doc.axioms(name, source)
      @out.puts(axioms.empty? ? "no axioms" : axioms)
      exit_code(axioms)
    rescue TermError => e
      raise UsageError, e.message
    end

    def print_declaration_axioms(doc, file, source)
      axioms = doc.declaration_axioms(source)
      @out.puts("no declarations") if axioms.empty?
      axioms.each { |decl, list| @out.puts("#{decl}: #{list.empty? ? "no axioms" : list.join(", ")}") }
      exit_code(axioms.values.flatten)
    rescue SourceError => e
      e.errors.each { |m| @err.puts("#{file}:#{m.line}:#{m.column}: error: #{m.text}") }
      EXIT_FAILED
    end

    # Not sorryAx alone: a proof from an axiom of the file's own shows no more than one by sorry.
    def exit_code(axioms) = (axioms - Internal::STANDARD_AXIOMS).empty? ? EXIT_OK : EXIT_FAILED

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
      out, = Open3.capture2e(RbLean.toolchain.lean, "--version", chdir: @options[:dir] || Dir.pwd)
      @out.print(out)
      EXIT_OK
    end
  end
end
