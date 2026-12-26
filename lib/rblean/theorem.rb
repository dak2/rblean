# frozen_string_literal: true

require_relative "../rblean"
require_relative "internal/translator"

module RbLean
  Theorem = Data.define(:source, :name, :variables, :hypotheses, :conclusion, :functions, :tactics, :lemmas) do
    def where(&block)
      raise ArgumentError, "where needs a block" unless block

      translator = Internal::Translator.new(block, names: variables.keys)
      names = (1..).lazy.map { :"h#{it}" }.reject { variables.key?(it) || hypotheses.key?(it) }
      added = translator.conditions.to_h { [names.next, it] }
      with(hypotheses: hypotheses.merge(added), functions: functions | translator.functions)
    end

    def using(*theorems)
      theorems.each do |t|
        raise ArgumentError, "using needs theorems, not #{t.inspect}" unless t.is_a?(Theorem)
        # Not both sources: two that define the same function would clash, or give the lemma another meaning.
        raise ArgumentError, "#{t.name} has another Lean source than #{name}" unless [*t.dependencies, t].all? { ["", source].include?(it.source) }
      end
      with(lemmas: lemmas + theorems)
    end

    def by(tactics = nil, &block)
      raise ArgumentError, "give either Lean text or a block" if tactics.nil? == block.nil?

      with(tactics: tactics || Internal::Translator.new(block, bare_names: true).tactics)
    end

    # Not &:declaration: it cannot call a protected method.
    def to_lean = [*dependencies, self].map { it.declaration }.join("\n") # rubocop:disable Style/SymbolProc

    alias_method :to_s, :to_lean

    def prove(timeout: nil)
      prove!(timeout:)
    rescue ProofError
      false
    end

    def prove!(timeout: nil) = RbLean.__send__(:theorem_server).__send__(:prove_theorem, self, timeout)

    def counterexample(count: 100, random: Random.new, timeout: nil)
      RbLean.__send__(:theorem_server).__send__(:theorem_counterexample, self, count:, random:, timeout:)
    end

    protected

    # Each once, after the ones it uses itself.
    # Not flat_map and uniq: theorems that share lemmas would be walked once per path between them.
    def dependencies(found = [])
      lemmas.each do |t|
        next if found.include?(t)

        t.dependencies(found)
        found << t
      end
      found
    end

    def declaration
      "theorem #{name}#{binders} :\n    #{conclusion} := by\n#{(tactics || default_tactics).gsub(/^(?=.)/, "  ").chomp}\n"
    end

    private

    def binders = [*variables, *hypotheses].map { |n, type| " (#{n} : #{type})" }.join

    # Not plain grind alone: it does not look inside a definition of the source unless told to.
    def default_tactics
      known = functions | lemmas.map(&:name)
      return "grind" if known.empty?

      given = "grind [#{known.join(", ")}]"
      # Not only given: grind rejects the whole list for one constructor in it, such as Nat.succ.
      unfold = [*functions.map { "try simp only [#{it}] at *" }, "all_goals grind"].join("\n  ") if functions.size > 1
      # Not only one kind: induction on a variable misses `fib n`, and fun_induction calls whose arguments are not variables.
      inductions = [*variables.keys.map { "induction #{it}#{generalizing(it)}" }, *functions.map { "fun_induction #{it}" }]
      "first\n| #{["grind", given, unfold, *inductions.map { "(#{it} <;> #{given})" }].compact.join("\n| ")}"
    end

    def generalizing(name)
      # Not a variable that the type names, such as the `a` of `List a`: Lean rejects it.
      others = variables.keys.reject { it == name || variables[name].match?(/(?<![\p{L}\p{N}_])#{it}(?![\p{L}\p{N}_])/) }
      " generalizing #{others.join(" ")}" unless others.empty?
    end
  end

  class ProofError < Error
    attr_reader :errors, :axioms

    def initialize(name, errors: [], axioms: [])
      @errors = errors.freeze
      @axioms = axioms.freeze
      super(axioms.empty? ? "#{name} is not proved: #{errors.map(&:text).join("\n")}" : "#{name} is proved only by assuming #{axioms.join(", ")}")
    end
  end

  class Server
    STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    # Not Lean's default: a misspelled name or a Ruby constant would become a variable that stands for any value.
    NO_AUTO_IMPLICIT = "set_option autoImplicit false"
    private_constant :STANDARD_AXIOMS, :NO_AUTO_IMPLICIT

    private

    def prove_theorem(theorem, timeout)
      # Not only the theorem: its error would not name the lemma that is not proved.
      theorem.__send__(:dependencies).each { prove_alone(it, timeout) }
      prove_alone(theorem, timeout)
    end

    def prove_alone(theorem, timeout)
      text = theorem_text(theorem)
      errors = timed("prove") { elaborate(text, timeout:) }.errors
      unless errors.empty?
        timed("prove") { check_statement(theorem, timeout) }
        raise ProofError.new(theorem.name, errors:)
      end

      # Not success? alone: Lean accepts a proof by sorry, or from any axiom the source declares.
      axioms = timed("prove") { theorem_axioms(theorem.name, text, timeout) } - STANDARD_AXIOMS
      axioms.empty? || raise(ProofError.new(theorem.name, axioms:))
    end

    # Not strict's warningAsError: an unused variable of the theorem would count as a failed proof.
    def theorem_text(theorem) = "#{theorem.source}\nset_option warningAsError false\n#{NO_AUTO_IMPLICIT}\n#{theorem.to_lean}"

    # Not false for these: a misspelled function would look like a theorem that does not hold.
    def check_statement(theorem, timeout)
      assumed = theorem.__send__(:dependencies).map { it.with(tactics: "sorry", lemmas: []) }
      errors = elaborate(theorem_text(theorem.with(tactics: "sorry", lemmas: assumed)), timeout:).errors
      return if errors.empty?

      in_source = elaborate(theorem.source, timeout:).errors
      raise SourceError, in_source unless in_source.empty?

      raise TermError, errors.map(&:text).join("\n")
    end

    def theorem_axioms(name, text, timeout)
      axioms(name, text, timeout:)
    rescue TermError
      # Not _root_ first: in a namespace the source leaves open, it could name another theorem.
      axioms("_root_.#{name}", text, timeout:)
    end

    def theorem_counterexample(theorem, count:, random:, timeout:)
      source = theorem.source
      # Not the theorem's own name: under `open Classical`, em would also be Classical.em.
      name = "#{theorem.name}.counterexample"
      # Not without the last argument: counterexample gives it the block's result, which a theorem has no use for.
      binders = "#{theorem.__send__(:binders)} (_ : Bool)"
      text = -"#{source}\n#{NO_AUTO_IMPLICIT}\ndef #{name}#{binders} : Bool :=\n  decide (#{theorem.conclusion})"
      # Not bindings of its own: the values found must be of the classes bind gives for the caller's source.
      key = -source
      @bind_lock.synchronize { @bindings[text] = @bindings[key] ||= Internal::Bindings.new(key) }
      found = counterexample(name, text, count:, random:, timeout:) { true }
      return unless found

      # Not every variable: one whose type is a proposition, such as `h: "n > 0"`, has no value.
      _, info = describe(name, text, "counterexample", timeout)
      theorem.variables.keys.zip(info["params"]).reject { _2.key?("proof") }.map(&:first).zip(found.first).to_h
    rescue SourceError => e
      # Not a SourceError for the theorem's own lines: the caller's source does not have them.
      raise if e.errors.any? { it.line <= source.count("\n") + 1 }

      raise TermError, e.errors.map(&:text).join("\n")
    rescue TermError
      # Not bind's error alone: an unknown type in the statement reads there as one that has no JSON.
      timed("counterexample") { check_statement(theorem, timeout) }
      raise
    end
  end

  def self.theorem(name, source = "", &block)
    raise ArgumentError, "a theorem needs a block" unless block

    translator = Internal::Translator.new(block)
    variables, conclusion = translator.statement
    Theorem.new(source: source.to_s, name: name.to_s, variables:, hypotheses: {}, conclusion:,
                functions: translator.functions.uniq, tactics: nil, lemmas: [])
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
