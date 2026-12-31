# frozen_string_literal: true

require_relative "../rblean"
require_relative "internal/translator"

module RbLean
  Theorem = Data.define(:source, :name, :variables, :hypotheses, :conclusion, :functions, :tactics) do
    def where(&block)
      raise ArgumentError, "where needs a block" unless block

      translator = Internal::Translator.new(block, names: variables.keys)
      names = (1..).lazy.map { :"h#{it}" }.reject { variables.key?(it) || hypotheses.key?(it) }
      added = translator.conditions.to_h { [names.next, it] }
      with(hypotheses: hypotheses.merge(added), functions: functions | translator.functions)
    end

    def by(tactics = nil, &block)
      raise ArgumentError, "give either Lean text or a block" if tactics.nil? == block.nil?

      with(tactics: tactics || Internal::Translator.new(block, names: variables.keys, bare_names: true).tactics)
    end

    def to_lean = declaration([])

    alias_method :to_s, :to_lean

    # Not through prove!: looking for the reason takes a second or more, which false does not tell.
    def prove(lemma: nil, timeout: nil)
      attempt(lemma, timeout, explain: false)
    rescue ProofError
      false
    end

    def prove!(lemma: nil, timeout: nil) = attempt(lemma, timeout, explain: true)

    def counterexample(count: 100, random: Random.new, timeout: nil)
      RbLean.__send__(:theorem_server).__send__(:theorem_counterexample, self, count:, random:, timeout:)
    end

    protected

    # Not `List.twice` as is: Lean reads a theorem of that name inside List, where `reverse` is List.reverse and not the source's.
    def lean_name = name.include?(".") ? root_name : quoted_name

    def root_name = "_root_.#{quoted_name.delete_prefix("_root_.")}"

    # Not a part that has its quotes: `«a.b»` holds a dot.
    def quoted_name = name.gsub(/«[^»]*»|[^.«]+/) { it.start_with?("«") ? it : quote(it) }

    # Not left to Lean: in an open namespace, a lemma named `max` changes what `max n m` means here, and could make it true.
    def reject_name_of(lemma)
      used = lemma.name.delete("«»").split(".").last
      raise ArgumentError, "rename the lemma #{lemma.name}: #{name} uses #{used} for something else" if word?(used, "#{binders} #{conclusion}")
    end

    private

    def attempt(lemma, timeout, explain:)
      # Not Array(): it would take a Hash for a list of pairs.
      lemmas = (lemma.is_a?(Array) ? lemma : [lemma].compact).map { usable(it) }
      theorems = [*lemmas, self]
      lemmas.each_with_index { |t, i| theorems.drop(i + 1).each { it.reject_name_of(t) } }
      RbLean.__send__(:theorem_server).__send__(:prove_theorem, theorems, timeout, explain:)
    end

    def usable(lemma)
      raise ArgumentError, "lemma needs a theorem, not #{lemma.class}" unless lemma.is_a?(Theorem)
      # Not both sources: two that define the same function would clash, or give the lemma another meaning.
      raise ArgumentError, "give #{lemma.name} the Lean source of #{name}, or none" unless ["", source].include?(lemma.source)

      lemma.with(source:)
    end

    # Not default_tactics: most conditions are possible, and trying every induction would take longer than the proof.
    def impossible
      grind = ["grind", *("grind [#{functions.join(", ")}]" if functions.any?), "(simp_all; done)"]
      with(name: "_root_.rblean_impossible", conclusion: "_root_.False", tactics: "first\n| #{grind.join("\n| ")}")
    end

    def declaration(lemmas)
      "theorem #{lean_name}#{binders} :\n    #{conclusion} := by\n#{(tactics || default_tactics(lemmas)).gsub(/^(?=.)/, "  ").chomp}\n"
    end

    def quote(name) = Internal::Translator.quote(name.to_s)

    def binders = [*variables, *hypotheses].map { |n, type| " (#{quote(n)} : #{type})" }.join

    # Not only the proofs with the lemmas: one that grind searches too long would lose a theorem proved without it.
    def default_tactics(lemmas)
      # Not in grind's list: it rejects the whole list for a lemma it finds no pattern in, such as `n + 0 = n`.
      # Not the bare name alone: it is ambiguous when the source opens a namespace that has the same name.
      given = lemmas.map { "(first | have := #{it.lean_name} | have := #{it.root_name}); " }.join
      proofs = [*default_proofs, *(default_proofs { "(#{given}#{it})" } unless lemmas.empty?)]
      proofs.one? ? proofs.first : "first\n| #{proofs.join("\n| ")}"
    end

    # Not one of these alone: each proves theorems that the others miss.
    def default_proofs(&with_lemmas)
      named = "grind [#{functions.join(", ")}]" if functions.any?
      # Not only the named functions: a method on a value, such as `a.deposit(n)`, is one only Lean can name.
      # Not only +locals: it leaves out the definitions of an import.
      searches = source.empty? ? [named || "grind"] : [*named, "grind +locals", "(simp_all +locals; done)"]
      # Not around the induction: grind then fails on proofs that it finds without the lemma.
      plain, simp, *searches = ["grind", "(simp_all; done)", *searches].map { with_lemmas ? with_lemmas.(it) : it }
      # Not only named: grind rejects the whole list for one constructor in it, such as Nat.succ.
      unfold = [*functions.map { "try simp only [#{it}] at *" }, "all_goals #{plain}"].join("\n  ") if functions.size > 1
      [plain, simp, *unfold, *searches.flat_map { |search| [search, *inductions.map { "(#{it} <;> #{search})" }] }].uniq
    end

    # Not only one kind: induction on a variable misses `fib n`, and fun_induction calls whose arguments are not variables.
    def inductions = [*variables.keys.map { "induction #{quote(it)}#{generalizing(it)}" }, *functions.map { "fun_induction #{it}" }]

    def generalizing(name)
      # Not a variable that the type names, such as the `a` of `List a`: Lean rejects it.
      others = variables.keys.reject { it == name || word?(it, variables[name]) }
      " generalizing #{others.map { quote(it) }.join(" ")}" unless others.empty?
    end

    def word?(name, text) = text.match?(/(?<![\p{L}\p{N}_])#{Regexp.escape(name)}(?![\p{L}\p{N}_'!?])/)
  end

  class ProofError < Error
    attr_reader :errors, :axioms, :counterexample

    def initialize(name, errors: [], axioms: [], counterexample: nil, reason: errors.map(&:text).join("\n"))
      @errors = errors.freeze
      @axioms = axioms.freeze
      @counterexample = counterexample
      values = counterexample&.map { |k, v| "#{k} = #{v.inspect}" }&.join(", ")
      super(if axioms.any? then "#{name} is proved only by assuming #{axioms.join(", ")}"
            elsif values then ["#{name} is false", *(values unless values.empty?)].join(" for ")
            else "#{name} is not proved: #{reason}"
            end)
    end
  end

  class Server
    STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    # Not Lean's default: a misspelled name or a Ruby constant would become a variable that stands for any value.
    NO_AUTO_IMPLICIT = "set_option autoImplicit false"
    LITERALS = File.read(File.join(__dir__, "literals.lean"), encoding: Encoding::UTF_8).freeze
    NUMBER_TYPES = { "pp.fullNames" => true, "pp.numericTypes" => true, "pp.deepTerms" => true, "pp.maxSteps" => 1_000_000 }
                   .map { |name, value| "set_option #{name} #{value} in " }.join.freeze
    MAY_WRAP = /\(-?\d++\s*+:\s*+(?!(?:Nat|Int|Float)\))/
    # What lets a source change how Lean prints a number, and so hide its type
    PRINTING = /\bpp\.|notation|delab|unexpander/
    private_constant :STANDARD_AXIOMS, :NO_AUTO_IMPLICIT, :LITERALS, :NUMBER_TYPES, :MAY_WRAP, :PRINTING

    private

    def prove_theorem(theorems, timeout, explain:)
      reject_added_hypotheses(theorems.last.source, timeout)
      # Not only the last: its error would not name the lemma that is not proved.
      theorems.each_index.map { prove_last(theorems.take(it + 1), timeout, explain:) }.last
    end

    # Not left to the proof: Lean adds what the source's open section includes, such as `variable (h : False)`, to each theorem.
    def reject_added_hypotheses(source, timeout)
      return unless source.match?(/\bvariable\b/)

      probe = "_root_.rblean_probe"
      errors = timed("prove") { elaborate("#{source}\ntheorem #{probe} : True := trivial\nexample : True := @#{probe}", timeout:) }.errors
      added = errors.filter_map { it.text[/has type\n\s*(.*) True\nbut is expected/m, 1] }.first
      raise TermError, "the source adds a hypothesis to every theorem: `#{added.sub(/ →\z|,\z/, "")}`. End its section, or omit it" if added
    end

    def prove_last(theorems, timeout, explain:)
      theorem = theorems.last
      text = theorem_text(theorems)
      errors = timed("prove") { elaborate(text, timeout:) }.errors
      unless errors.empty?
        timed("prove") { check_statement(theorems, timeout) }
        timed("prove") { reject_wrapped_numbers(theorem, timeout) }
        raise ProofError.new(theorem.name, errors:, **(explain ? failure(theorems, timeout) : {}))
      end

      timed("prove") { reject_wrapped_numbers(theorem, timeout) }
      timed("prove") { reject_impossible_conditions(theorem, timeout) }
      # Not success? alone: Lean accepts a proof by sorry, or from any axiom the source declares.
      axioms = timed("prove") { theorem_axioms(theorem.__send__(:lean_name), text, timeout) } - STANDARD_AXIOMS
      axioms.empty? || raise(ProofError.new(theorem.name, axioms:))
    end

    # Not true for these: a mistake in `where` would make any theorem hold.
    def reject_impossible_conditions(theorem, timeout)
      # Not a theorem that concludes `false`: it is the way to say that the conditions never hold.
      return if theorem.hypotheses.empty? || theorem.conclusion == "false"

      impossible = theorem.__send__(:impossible)
      text = theorem_text([impossible])
      return unless elaborate(text, timeout:).errors.empty?
      # Not when the proof assumes more: from `theorem bad : False := sorry`, any condition would be impossible.
      return unless (theorem_axioms(impossible.name, text, timeout) - STANDARD_AXIOMS).empty?

      raise TermError, "no values satisfy the conditions of #{theorem.name}: #{theorem.hypotheses.values.join(", ")}"
    rescue TimeoutError
      # Not raised: the theorem itself is proved.
      nil
    end

    def failure(theorems, timeout)
      theorem = theorems.last
      counterexample = attempted { theorem_counterexample(theorem, count: 100, random: Random.new, timeout:) }
      return { counterexample: } if counterexample
      return {} if theorem.tactics

      # Not grind's error: it says only that grind failed.
      left = attempted { goal_left(theorems, timeout) }
      return { reason: "the default tactics are not enough. Give it a lemma, or tactics with `by`" } unless left

      { reason: "Lean cannot show this step, which may be the lemma it needs\n#{left}" }
    end

    # Not raised: the failed proof is the error to report, not the search for its reason.
    def attempted
      yield
    rescue Error
      nil
    end

    # The shortest, as each induction leaves its own.
    def goal_left(theorems, timeout)
      *lemmas, theorem = theorems
      # Not without a definition: the step then only repeats the theorem for `n + 1`.
      return if theorem.source.empty?

      goals = theorem.__send__(:inductions).flat_map do |induction|
        elaborate(theorem_text([*lemmas, theorem.by("#{induction} <;> simp_all +locals")]), timeout:).errors.map(&:text)
      end
      # Not the names' daggers: they mark a name that a tactic cannot use, not a part of it.
      goals.filter_map { it[/\Aunsolved goals\n(.*)/m, 1]&.delete("✝") }.min_by(&:size)
    end

    # Not strict's warningAsError: an unused variable of the theorem would count as a failed proof.
    def theorem_text(theorems)
      stated = theorems.each_with_index.map { |t, i| t.__send__(:declaration, theorems.take(i)) }
      "#{theorems.last.source}\nset_option warningAsError false\n#{NO_AUTO_IMPLICIT}\n#{stated.join("\n")}"
    end

    # Not false for these: a misspelled function would look like a theorem that does not hold.
    def check_statement(theorems, timeout)
      errors = elaborate(theorem_text(theorems.map { it.by("sorry") }), timeout:).errors
      return if errors.empty?

      in_source = elaborate(theorems.last.source, timeout:).errors
      raise SourceError, in_source unless in_source.empty?

      raise TermError, errors.map(&:text).join("\n")
    end

    # Not left as Lean reads them: `x >= 256` for a UInt8 is `x >= 0` there, which is true.
    def reject_wrapped_numbers(theorem, timeout)
      stated = theorem.with(name: "_root_.rblean_statement", tactics: "sorry")
      return unless stated.to_lean.match?(/\d/)

      # Not checked in every theorem: that needs `import Lean`, which takes longer than most proofs.
      # Not by the text: `n.toUInt8 >= 256`, and an alias from an import, do not name the number's type.
      unless theorem.source.match?(PRINTING)
        typed = elaborate("#{theorem_text([stated])}\n#{NUMBER_TYPES}#check @_root_.rblean_statement", timeout:).infos.last&.text
        return unless typed&.match?(MAY_WRAP)
      end

      action = "show Lean.Meta.MetaM Unit from do IO.println (Lean.toJson (← RbLeanLiterals.wrapped `rblean_statement)).compress"
      wrapped = JSON.parse(evaluate(theorem_text([stated]), action, timeout:, commands: LITERALS))
      raise TermError, "#{wrapped.uniq.join(", ")}: Lean would take another number for it" unless wrapped.empty?
    end

    def theorem_axioms(name, text, timeout)
      axioms(name, text, timeout:)
    rescue TermError
      # Not _root_ first: in a namespace the source leaves open, it could name another theorem.
      axioms("_root_.#{name}", text, timeout:)
    end

    def theorem_counterexample(theorem, count:, random:, timeout:)
      source = theorem.source
      timed("counterexample") { reject_wrapped_numbers(theorem, timeout) }
      # Not the theorem's own name: under `open Classical`, em would also be Classical.em.
      # Not in the theorem's namespace, for the reason that lean_name gives.
      name = "#{theorem.__send__(:root_name)}.counterexample"
      # Not without the last argument: counterexample gives it the block's result, which a theorem has no use for.
      binders = "#{theorem.__send__(:binders)} (_ : Bool)"
      text = -"#{source}\n#{NO_AUTO_IMPLICIT}\ndef #{name}#{binders} : Bool :=\n  decide (#{theorem.conclusion})"
      # Not bindings of its own: the values found must be of the classes bind gives for the caller's source.
      key = -source
      @bind_lock.synchronize { @bindings[text] = @bindings[key] ||= Internal::Bindings.new(key) }
      found = counterexample(name, text, count:, random:, timeout:) { true }
      return unless found

      # Not only the theorem's variables: Lean puts those of the source's `variable` before them.
      _, info = describe(name, text, "counterexample", timeout)
      # Not every one: one whose type is a proposition, such as `h: "n > 0"`, has no value.
      names = info["names"].zip(info["params"])[...-1].filter_map { |n, type| n.to_sym unless type.key?("proof") }
      names.zip(found.first).to_h
    rescue SourceError => e
      # Not a SourceError for the theorem's own lines: the caller's source does not have them.
      raise if e.errors.any? { it.line <= source.count("\n") + 1 }

      raise TermError, e.errors.map(&:text).join("\n")
    rescue TermError
      # Not bind's error alone: an unknown type in the statement reads there as one that has no JSON.
      timed("counterexample") { check_statement([theorem], timeout) }
      raise
    end
  end

  def self.theorem(name, source = "", &block)
    raise ArgumentError, "a theorem needs a block" unless block

    translator = Internal::Translator.new(block)
    variables, conclusion = translator.statement
    Theorem.new(source: source.to_s, name: name.to_s, variables:, hypotheses: {}, conclusion:,
                functions: translator.functions.uniq, tactics: nil)
  end

  @shared_lock = Mutex.new

  # Not a server per call: starting Lean takes most of a second, and a proof on a running one about 10 ms.
  # Not closed at exit: Lean ends when its stdin closes, and tests registered with at_exit may still prove.
  def self.theorem_server
    Fiber[:rblean_server] || @shared_lock.synchronize do
      # Not the parent's after a fork: its pipes belong to the parent.
      @shared = [Process.pid, Server.new] if @shared&.first != Process.pid
      @shared.last
    end
  end
  private_class_method :theorem_server
end
