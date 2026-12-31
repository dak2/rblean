# frozen_string_literal: true

require "json"
require "strscan"
require "uri"

module RbLean
  module Internal
    # The axioms of Lean itself, which most proofs use
    STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
  end

  class Server
    # Not Lean's default 200 ms report delay: it only avoids editor flicker.
    SERVER_ARGS = ["-Dserver.reportDelayMs=0"].freeze
    STRICT_ARGS = ["-DwarningAsError=true"].freeze
    # Not JSON's default of 100: a recursive value nests a level or two per constructor.
    # Not unlimited: Bindings recurses on Ruby's stack, so a deeper value would end in SystemStackError.
    MAX_NESTING = 500
    private_constant :MAX_NESTING
    SORRY_ABORT = "depends on the 'sorry' axiom"
    private_constant :SORRY_ABORT
    BIND = File.read(File.join(__dir__, "bind.lean"), encoding: Encoding::UTF_8).freeze
    private_constant :BIND
    PRELUDE = %w[float.lean subtype.lean core.lean].map { File.read(File.join(__dir__, it), encoding: Encoding::UTF_8) }.join("\n").freeze
    private_constant :PRELUDE
    IDENT = /(?:«[^»]*»|[\p{L}\p{N}_'!?]+)/
    SCRATCH_MODULE = /«external:[^»]*RbLeanScratch_\d+_\d+\.lean»/
    private_constant :IDENT
    SHRINK_CASES = 100
    SHRINK_ROUNDS = 50
    DISCARD_ROUNDS = 10
    LITERALS_TIMEOUT = 5
    private_constant :SHRINK_CASES, :SHRINK_ROUNDS, :DISCARD_ROUNDS, :LITERALS_TIMEOUT
    AXIOMS = File.read(File.join(__dir__, "axioms.lean"), encoding: Encoding::UTF_8).freeze
    private_constant :AXIOMS

    def initialize(project: nil, strict: false, timeout: 60, scratch: 1, logger: nil)
      raise ArgumentError, "scratch must be at least 1" if scratch < 1

      toolchain = Toolchain.detect
      # Not only for project: elan shims read lean-toolchain from the working directory.
      @root = project ? File.expand_path(project.to_s) : Dir.pwd
      @build_dir = File.join(@root, ".lake", "build", "lib") if project
      @timeout = timeout
      @logger = logger
      @lock = Mutex.new
      @closed = false
      @pid = Process.pid
      @documents = {}
      # Not a Hash: an entry for every source ever bound would stay for the server's life.
      @bindings = ObjectSpace::WeakMap.new
      @bind_lock = Mutex.new
      @launch_lock = Mutex.new
      @scratch_seq = 0
      @scratch_pool = Thread::Queue.new

      args = SERVER_ARGS + (strict ? STRICT_ARGS : [])
      @command = if project
                   [File.join(File.dirname(toolchain.lean), "lake"), "serve", "--", *args]
                 else
                   [toolchain.lean, "--server", *args]
                 end
      launch
      scratch.times { @scratch_pool.push(new_scratch_document) }
    rescue StandardError
      @process&.terminate(grace: 0, term_grace: 1)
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

    def axioms(name, source, timeout: nil) = axioms_in(self, name, source, timeout)

    def declarations(source, timeout: nil) = declarations_in(self, source, timeout)

    def declaration_axioms(source, timeout: nil) = declaration_axioms_in(self, source, timeout)

    def eval(term, source, timeout: nil)
      # Not plain #eval of the Json: it pretty-prints and wraps long values.
      output = timed("eval") { evaluate(source, "IO.println (RbLeanFloat.render (Lean.toJson (#{term})))", timeout:) }
      JSON.parse(output, max_nesting: MAX_NESTING)
    end

    def bind(name, source, timeout: nil)
      bindings, info = describe(name, source, "bind", timeout)
      return bindings[info["type"]] if info["type"]

      params = info["params"]
      inputs = params.reject { it.key?("proof") }
      lambda do |*args|
        raise ArgumentError, "wrong number of arguments (given #{args.size}, expected #{inputs.size})" if args.size != inputs.size

        # Not Lean syntax built in Ruby: FromJson decodes each argument at the type Lean infers for it.
        values = args.zip(inputs).map do |a, type|
          json = JSON.generate(bindings.encode(a, type), max_nesting: MAX_NESTING)
          "IO.ofExcept (Lean.Json.parse #{lean_string(json)} >>= Lean.fromJson?)"
        end.each
        lets = params.each_index.filter_map { |i| "let x#{i} ← #{values.next}" unless params[i].key?("proof") }
        call = premised(params, ->(type) { "throw (IO.userError #{lean_string("#{type["proof"]} does not hold")})" }) { "pure #{it}" }
        # Not the name in the call: a local such as `x0` would shadow a function of that name.
        action = ["do", "let f := #{name}", *lets, "IO.println (RbLeanFloat.render (Lean.toJson (← #{call})))"].join("\n  ")
        json = timed(name.to_s) { evaluate(source, action, timeout:, commands: bindings.derived) }
        bindings.decode(JSON.parse(json, max_nesting: MAX_NESTING), info["result"])
      end
    end

    def counterexample(name, source, count: 100, random: Random.new, timeout: nil, &block)
      bindings, info = describe(name, source, "counterexample", timeout)
      params = info["params"]
      output = params.last
      raise TermError, "#{name} is not a function that returns Bool" unless output && !output.key?("proof") && info["result"]["const"] == "Bool"

      inputs = params[...-1].reject { it.key?("proof") }
      generator = Internal::Generator.new(info["types"], random)
      search = ->(g, limit) { search(name, source, bindings, params, g, count, limit, &block) }
      found, tested = search.(generator, timeout)
      literals = { numbers: Internal::Generator.numbers(source.to_s), strings: Internal::Generator.strings(source.to_s) }
      unless found || inputs.empty? || literals.values.all?(&:empty?)
        begin
          found, more = search.(Internal::Generator.new(info["types"], random, **literals), [timeout || @timeout, LITERALS_TIMEOUT].min)
          tested += more
        rescue TimeoutError, ServerError
          # Not raised: a function such as fib is fine on the small values, but may never end near these numbers.
          raise if tested.zero?
        end
      end
      if tested.zero?
        conditions = [*params.filter_map { it["proof"] }, *("a subtype's condition" if inputs.any? { generator.subtype?(it) })]
        raise TermError, "no generated inputs satisfy #{conditions.join(", ")}"
      end

      # Not lost when the block raises on a smaller value: the counterexample found so far still holds.
      guarded = lambda do |*values|
        block.(*values)
      rescue StandardError
        throw :raised
      end
      # Not until none fails: each round calls Lean twice, each call with its own timeout.
      SHRINK_ROUNDS.times do
        break unless found

        cases = holding(source, bindings, name, params, generator, generator.shrink_case(found[0]).first(SHRINK_CASES), timeout)
        smaller = cases.empty? ? nil : catch(:raised) { first_failure(name, source, bindings, params, generator, cases, timeout, &guarded) }
        break unless smaller

        found = smaller
      end
      found&.drop(1)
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
        # Not without the lock: a restart running now would leave the lean it starts behind.
        @launch_lock.synchronize do
          begin
            deadline = Internal::Deadline.after(5)
            @protocol.request("shutdown", nil, timeout: deadline.remaining) unless @protocol.failed?
            @protocol.notify("exit", nil, timeout: deadline.remaining) unless @protocol.failed?
          rescue Error, IOError, SystemCallError
            nil
          end
          @process.terminate(grace: 5, term_grace: 2)
        end
      end
      nil
    end

    def closed? = @closed

    private

    attr_reader :protocol

    def axioms_in(target, name, source, timeout) = timed("axioms") { print_axioms(target, name, source, timeout) }

    def declaration_axioms_in(target, source, timeout)
      # Not one entry per name: a macro used twice declares the same name in two scopes.
      timed("declaration_axioms") { find_declarations(target, source, timeout) }
        .each_with_object({}) { |d, h| h[d.name] = h.fetch(d.name, []) | d.axioms }
    end

    def declarations_in(target, source, timeout)
      timed("declarations") { find_declarations(target, source, timeout, hypotheses: true) }
    end

    def describe(name, source, method_name, timeout)
      action = "show Lean.Elab.Command.CommandElabM Unit from Lean.Elab.Command.liftTermElabM do " \
               "IO.println (← RbLeanBind.run (String.toName #{lean_string(name.to_s)})).compress"
      # Not @lock: elaborating takes it to replace a timed-out scratch document.
      @bind_lock.synchronize do
        # Not source.to_s as the key: WeakMap compares keys by identity, and -source gives one string per text.
        key = -source.to_s
        bindings = @bindings[key] ||= Internal::Bindings.new(key)
        info = JSON.parse(timed(method_name) { evaluate(source, action, timeout:, commands: "#{bindings.derived}\n#{BIND}") })
        # Not kept when Lean rejects a deriving: every later bind on this source would fail on it.
        failures = bindings.define(info["types"]) do |derived, defaults|
          action = "show Lean.Meta.MetaM Unit from do " \
                   "IO.println (RbLeanFloat.render (← RbLeanBind.defaults #[#{defaults.map { "`#{it}" }.join(", ")}]))"
          JSON.parse(timed(method_name) { evaluate(source, action, timeout:, commands: "#{derived}\n#{BIND}") }, max_nesting: MAX_NESTING)
        end
        raise failures[info["type"]] if failures.key?(info["type"])

        [bindings, info]
      end
    end

    # The first failure, and how many of the generated cases could be tested.
    def search(name, source, bindings, params, generator, count, timeout, &)
      inputs = params[...-1].reject { it.key?("proof") }
      found = nil
      tested = 0
      # Not one batch: a case whose proof arguments do not hold is dropped, so more batches make up for it.
      DISCARD_ROUNDS.times do
        break if found || tested >= count

        # Not count cases with no inputs: they would all be the same one.
        batch = inputs.empty? ? [[]] : Array.new(count) { |i| inputs.map { generator.value(it, 1 + (i * 5 / count)) } }
        holding = holding(source, bindings, name, params, generator, batch, timeout)
        tested += holding.size
        found = first_failure(name, source, bindings, params, generator, holding, timeout, &) unless holding.empty?
        break if inputs.empty?
      end
      [found, tested]
    end

    def first_failure(name, source, bindings, params, generator, holding, timeout)
      inputs = params[...-1].reject { it.key?("proof") }
      output = params.last
      # Not the values the block got: it may change them in place, and Lean must judge the ones it was given.
      snapshot = JSON.generate(holding.map(&:last), max_nesting: MAX_NESTING)
      # Not kept as they are: the block may return one object each time, changed in place.
      results = holding.each_with_index.map do |(_, row), i|
        copy(yield(*decode_row(bindings, row, inputs)))
      rescue StandardError => e
        values = decode_row(bindings, JSON.parse(snapshot, max_nesting: MAX_NESTING)[i], inputs)
        # Not an error of another class: the caller may rescue the block's own.
        raise e.exception("#{e.message} (for the arguments #{values.map(&:inspect).join(", ")})"), cause: e.cause
      end
      rows = JSON.parse(snapshot, max_nesting: MAX_NESTING)
      # Not one call per case: each call elaborates the whole source again.
      rows_json = rows.zip(results).map { |row, r| [*row, bindings.encode(r, output)] }
      indexes = params.each_index.reject { params[it].key?("proof") }
      # Not types written by Ruby: a subtype's condition is left out of its tree, so Lean infers each type from the call.
      decoded = indexes.each_with_index.map do |i, k|
        value = "(Lean.fromJson? row[#{k}]! : Except String _)"
        # Not an error for a result outside the subtype: the block broke the property's condition, so the case fails.
        next "let some x#{i} := #{value}.toOption | (pure false)" if i == params.size - 1 && generator.subtype?(output)

        "let x#{i} ← #{value}"
      end
      # Not `false` for a proof argument that does not hold: holding has already dropped those cases.
      call = premised(params, ->(_) { "pure true" }) { "pure #{it}" }
      action = ["do", "let f := #{name}",
                "let rows ← IO.ofExcept (Lean.Json.parse #{lean_string(JSON.generate(rows_json, max_nesting: MAX_NESTING))} >>= " \
                "Lean.fromJson? : Except String (List (Array Lean.Json)))",
                "let judged ← IO.ofExcept (rows.mapM fun row => (do\n    #{[*decoded, call].join("\n    ")}) : Except String (List Bool))",
                "IO.println (Lean.toJson judged).compress"].join("\n  ")
      json = timed("counterexample") { evaluate(source, action, timeout:, commands: bindings.derived) }
      i = JSON.parse(json).index(false)
      i && [holding[i][0], decode_row(bindings, rows[i], inputs), results[i]]
    end

    # Not through JSON: a result of the wrong shape for its type must stay as the block returned it.
    def copy(value)
      case value
      when String then value.dup
      when Array then value.map { copy(it) }
      when Set then value.to_set { copy(it) }
      when Hash then value.to_h { |k, v| [copy(k), copy(v)] }
      when Data then value.with(**value.to_h.transform_values { copy(it) })
      when ExceptError then ExceptError.new(copy(value.value))
      else value
      end
    end

    # Not values built in Ruby: a type with its own FromJson has a JSON that only Lean can make.
    # Not every case: the property says nothing about inputs its proof arguments rule out.
    def holding(source, bindings, name, params, generator, cases, timeout)
      inputs = params[...-1].reject { it.key?("proof") }
      # Not asked of Lean: no proof argument can rule out the one case with no inputs.
      return cases.map { [it, []] } if inputs.empty? && params.none? { it.key?("proof") }

      indexes = params[...-1].each_index.reject { params[it].key?("proof") }
      # Not a check per case: Lean would elaborate the `dite` and find its Decidable again for each one.
      tuple = inputs.empty? ? "Unit" : Internal::Generator.type(inputs.reverse.reduce { |acc, t| { "const" => "Prod", "args" => [t, acc] } })
      pattern = indexes.empty? ? "_" : "(#{indexes.map { "y#{it}" }.join(", ")})"
      # Not the generated values: the block and the property get them back through FromJson, which may differ, so Lean checks those.
      # Not types written by Ruby: a subtype's condition is left out of its tree, so Lean infers each type from the call.
      decoded = indexes.zip(inputs).map do |i, t|
        value = "(Lean.fromJson? (Lean.toJson y#{i}) : Except String _)"
        # Not an error for a value outside a subtype: generated from the underlying type, it is dropped like a failed precondition.
        next "let some x#{i} := #{value}.toOption | (pure none)" if generator.subtype?(t)

        "let x#{i} ← #{value}"
      end
      check = premised(params[...-1], ->(_) { "false" }) { "(fun _ => true) #{it}" }
      keep = "pure (if #{check} then some ([#{indexes.map { "Lean.toJson y#{it}" }.join(", ")}] : List Lean.Json) else none)"
      # Not `;` between the steps: on one line, `let some … | alt` takes the rest of the block as its alternative.
      keep = "(do\n    #{[*decoded, keep].join("\n    ")})" unless decoded.empty?
      cases.each_slice(100).flat_map do |chunk|
        list = chunk.map { |c| c.empty? ? "()" : "(#{c.map { generator.lean(it) }.join(", ")})" }
        # Not a plain list: a subtype field's value is recast in Except, and a case whose value fails it is dropped.
        action = ["do", "let f := #{name}", "let rows : List (Except String #{tuple}) := [#{list.map { "(do pure #{it})" }.join(", ")}]",
                  "let kept ← IO.ofExcept (rows.mapM (fun (row : Except String #{tuple}) => " \
                  "match row with | .error _ => pure none | .ok #{pattern} => #{keep}) : Except String (List (Option (List Lean.Json))))",
                  "IO.println (RbLeanFloat.render (Lean.toJson kept))"].join("\n  ")
        json = timed("counterexample") { evaluate(source, action, timeout:, commands: bindings.derived) }
        chunk.zip(JSON.parse(json, max_nesting: MAX_NESTING)).select(&:last)
      end
    end

    # Not `by decide`: the arguments are known only when the term runs, so `dite` decides each proposition then.
    def premised(params, otherwise)
      refs = params.each_index.map { params[it].key?("proof") ? "h#{it}" : "x#{it}" }
      params.each_with_index.reverse_each.reduce(yield("(f #{refs.join(" ")})")) do |inner, (type, i)|
        next inner unless type.key?("proof")

        "(dite _ (fun h#{i} => #{inner}) (fun _ => #{otherwise.(type)}))"
      end
    end

    def decode_row(bindings, row, types) = row.zip(types).map { |j, t| bindings.decode(j, t, raising: false) }

    # Not left to elaborate: its TimeoutError names elaborate, which the caller never called.
    def timed(method_name)
      yield
    rescue TimeoutError => e
      raise TimeoutError.new(method_name, e.seconds)
    end

    def print_axioms(target, name, source, timeout)
      text = "#{source}\n"
      # Not plain #print axioms: open namespaces shorten the names it prints (`open Classical` gives `choice`).
      result = target.elaborate("#{text}set_option pp.fullNames true in #print axioms #{name}\n", timeout:)
      printed = result.messages.select { |m| m.line == text.count("\n") + 1 }
      error = printed.find(&:error?)
      raise TermError, error.text if error
      # Not merged: under `open`, a name can resolve to several constants and Lean prints each.
      raise TermError, "#print axioms #{name} gave #{printed.size} results" unless printed.size == 1

      output = printed.first.text
      return [] if output.end_with?("does not depend on any axioms")

      # Not [] for any other text: a proof by sorry would pass as one without axioms.
      list = output[/depends on axioms: \[(.*)\]\z/m, 1] || raise(Error, "cannot read the axioms of #{name} from Lean's output: #{output}")
      list.split(/,\s+/)
    end

    def find_declarations(target, source, timeout, hypotheses: false)
      # Not import Lean before the whole source: Lean rejects the source's own imports after any other line.
      header, body = split_header(source.to_s)
      # Not under warningAsError: strict would turn the sorry warning this looks for into an error.
      before = "import Lean\n#{header}\n#{AXIOMS}\nset_option warningAsError false\n"
      text = "#{before}#{body}\n"
      # Not checked in the run with the helper: an unfinished last command would report the helper's first token.
      checked = target.elaborate(text, timeout:)
      errors = checked.errors
      # Not a Hash with the rest: Lean drops a declaration it cannot parse, so its sorry would go unseen.
      raise(SourceError, errors.map { |m| to_source(m, header, before.count("\n") + 1) }) unless errors.empty?

      lines = "#{before.count("\n") + 1} #{text.count("\n")}"
      result = target.elaborate("#{text}#eval show Lean.Elab.Command.CommandElabM Unit from " \
                                "do IO.println (← _root_.RbLeanAxioms.run #{lines} #{hypotheses}).compress\n", timeout:)
      last = result.source.count("\n")
      error = result.errors.first
      output = result.infos.find { |m| m.line == last }
      raise Error, "axioms helper failed: #{error ? error.text : "no output"}" if error || output.nil?

      JSON.parse(output.text).map { |name, axioms, proof, vacuous| Declaration.new(name:, axioms:, proof:, vacuous:) }
    end

    def evaluate(source, action, timeout:, commands: "")
      # Not Lean.Data.Json alone, though eval needs no more: a document whose imports change restarts its worker.
      header, body = split_header(source.to_s)
      # Not after the source: a ToJson the source derives would already hold Lean's Float instance.
      text = "import Lean\n#{header}\n#{PRELUDE}\n#{body}\n"
      # Not under strict's warningAsError: a warning in RbLean's own commands, such as a newer Lean's deprecation, is not the caller's.
      commands = "section\nset_option warningAsError false\n#{commands}\nend"
      # Not left to the source: with stderrAsMessages off, a panic's report would not reach the message.
      result = elaborate("#{text}#{commands}\nset_option stderrAsMessages true in #eval #{action}\n", timeout:)
      first = text.count("\n") + 1
      printed = result.messages.select { |m| m.line >= first }
      body_line = "import Lean\n#{header}\n#{PRELUDE}\n".count("\n") + 1
      errors = result.errors.select { |m| m.line < first }.map { |m| to_source(m, header, body_line) }
      error = printed.find(&:error?)
      if error
        # Not TermError: Lean puts sorry in place of what the source failed to elaborate, so the term only reports sorry.
        raise SourceError, errors if error.text.include?(SORRY_ABORT) && !errors.empty?

        raise TermError, panic_in_source(error.text, header, body_line, first)
      end

      output = printed.find(&:info?)&.text
      unless output
        # Not TermError: the term never ran, as the source stopped Lean, such as with a misplaced import or #exit.
        raise SourceError.new(errors, errors.empty? ? "Lean stopped before the #eval" : nil)
      end
      # Not parsed unless it is only one line: #eval puts stderr, such as a panic's report, in the same message.
      raise TermError, panic_in_source(output, header, body_line, first) unless output.count("\n") == 1

      output
    end

    def split_header(source)
      scanner = StringScanner.new(source)
      stop = 0
      loop do
        skip_blank(scanner)
        break unless scanner.skip(/import(?![\p{L}\p{N}_'!?])/)

        skip_blank(scanner)
        break unless scanner.skip(/#{IDENT}(?:\.#{IDENT})*/o)

        stop = scanner.pos
      end
      [source.byteslice(0, stop), source.byteslice(stop..)]
    end

    def skip_blank(scanner)
      loop do
        scanner.skip(/\s+/)
        if scanner.skip(/--[^\n]*/) then next
        # Not a doc comment: `/--` and `/-!` start a command, so the header ends before them.
        elsif scanner.skip(%r{/-(?![-!])}) then skip_comment(scanner)
        else break
        end
      end
    end

    def skip_comment(scanner)
      depth = 1
      while depth.positive?
        # Not left where it stopped: what follows an unclosed comment is still inside it.
        return scanner.terminate unless scanner.scan_until(%r{/-|-/})

        depth += scanner.matched == "/-" ? 1 : -1
      end
    end

    def to_source(message, header, body_line)
      map = ->(pos) { source_position(pos, header, body_line) }
      message.with(span: Span.new(map.(message.span.start), map.(message.span.stop)))
    end

    def source_position(pos, header, body_line)
      last = header.count("\n") + 2
      if pos.line >= body_line
        # Not the column as is on the body's first line: in the source it follows the header's last line.
        width = header.split("\n", -1).last.to_s.length
        Position.new(pos.line - body_line + last - 1, pos.line == body_line ? pos.column + width : pos.column)
      elsif pos.line.between?(2, last) then pos.with(line: pos.line - 1)
      else
        Position.new(1, 0)
      end
    end

    # Not Lean's text as is: a panic names RbLean's scratch file and its line, which the caller never wrote.
    def panic_in_source(text, header, body_line, first)
      text.gsub(/ #{SCRATCH_MODULE}:(\d+):(\d+)/o) do
        line = Regexp.last_match(1).to_i
        next "" unless line.between?(body_line, first - 1)

        pos = source_position(Position.new(line, Regexp.last_match(2).to_i), header, body_line)
        " #{pos.line}:#{pos.column}"
      end.gsub(/_private\.#{SCRATCH_MODULE}\.0\./o, "")
    end

    def lean_string(text) = "\"#{text.gsub(/[\\"]/) { |c| "\\#{c}" }}\""

    def launch
      process = Internal::ChildProcess.new(@command, chdir: @root, logger: @logger)
      transport = Internal::Transport.new(process.stdout, process.stdin, logger: @logger)
      protocol = Internal::Protocol.new(
        transport,
        on_notification: method(:handle_notification),
        on_eof: -> { crash_error(process) },
        logger: @logger
      )
      start(protocol)
      @process = process
      @protocol = protocol
    rescue StandardError
      process&.terminate(grace: 0, term_grace: 1)
      raise
    end

    # Not raising the crash again: the call that met it already raised ServerCrashed, so the next one gets a new lean.
    def restart
      @launch_lock.synchronize do
        next if @closed || !@protocol.failed?

        @process.terminate(grace: 0, term_grace: 1)
        launch
      end
    end

    def start(protocol)
      protocol.request("initialize", {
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
      protocol.notify("initialized", {}, timeout: @timeout)
    end

    def ensure_open!
      raise ClosedError, "server is closed" if @closed
      raise ClosedError, "server was started in another process (fork is not supported)" if Process.pid != @pid

      restart if @protocol.failed?
    end

    # When each compiled module of the project was built.
    # Not those of its dependencies: they change only with `lake update`, and Mathlib has thousands.
    def builds
      return {} unless @build_dir

      Dir.glob("**/*.olean", base: @build_dir).to_h do |path|
        [path, File.mtime(File.join(@build_dir, path))]
      rescue Errno::ENOENT
        # Not an error: a build may be replacing it now.
        [path, nil]
      end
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

    def crash_error(process)
      ServerCrashed.new(process.status(timeout: 2), process.stderr_tail)
    end
  end
end
