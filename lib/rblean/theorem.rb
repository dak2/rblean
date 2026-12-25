# frozen_string_literal: true

require_relative "../rblean"
require_relative "internal/translator"

module RbLean
  Theorem = Data.define(:name, :variables, :hypotheses, :conclusion, :functions, :tactics) do
    def where(&block)
      raise ArgumentError, "where needs a block" unless block

      translator = Internal::Translator.new(block, names: variables.keys)
      names = (1..).lazy.map { :"h#{it}" }.reject { variables.key?(it) || hypotheses.key?(it) }
      added = translator.conditions.to_h { [names.next, it] }
      with(hypotheses: hypotheses.merge(added), functions: functions | translator.functions)
    end

    def by(tactics = nil, &block)
      raise ArgumentError, "give either Lean text or a block" if tactics.nil? == block.nil?

      with(tactics: tactics || Internal::Translator.new(block, bare_names: true).tactics)
    end

    def to_lean
      "theorem #{name}#{binders} :\n    #{conclusion} := by\n#{(tactics || default_tactics).gsub(/^(?=.)/, "  ").chomp}\n"
    end

    alias_method :to_s, :to_lean

    private

    def binders = [*variables, *hypotheses].map { |n, type| " (#{n} : #{type})" }.join

    # Not plain grind alone: it does not look inside a definition of the source unless told to.
    def default_tactics
      return "grind" if functions.empty?

      given = "grind [#{functions.join(", ")}]"
      return "first | grind | #{given}" if functions.size == 1

      # Not only given: grind rejects the whole list for one constructor in it, such as Nat.succ.
      unfolds = functions.map { "try simp only [#{it}] at *" }
      "first\n| grind\n| #{given}\n| #{[*unfolds, "all_goals grind"].join("\n  ")}"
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
    private_constant :STANDARD_AXIOMS

    def prove(theorem, source = "", timeout: nil)
      prove!(theorem, source, timeout:)
    rescue ProofError
      false
    end

    def prove!(theorem, source = "", timeout: nil)
      text = theorem_text(theorem, source)
      errors = timed("prove") { elaborate(text, timeout:) }.errors
      unless errors.empty?
        timed("prove") { check_statement(theorem, source, timeout) }
        raise ProofError.new(theorem.name, errors:)
      end

      # Not success? alone: Lean accepts a proof by sorry, or from any axiom the source declares.
      axioms = timed("prove") { theorem_axioms(theorem.name, text, timeout) } - STANDARD_AXIOMS
      axioms.empty? || raise(ProofError.new(theorem.name, axioms:))
    end

    # Not in server.rb: only who requires rblean/theorem has theorems.
    prepend(Module.new do
      def counterexample(target, *source, **, &block)
        return super unless target.is_a?(Theorem)
        raise ArgumentError, "a theorem takes no block" if block

        theorem_counterexample(target, *source, **)
      end
    end)

    private

    # Not strict's warningAsError: an unused variable of the theorem would count as a failed proof.
    def theorem_text(theorem, source) = "#{source}\nset_option warningAsError false\n#{theorem.to_lean}"

    # Not false for these: a misspelled function would look like a theorem that does not hold.
    def check_statement(theorem, source, timeout)
      errors = elaborate(theorem_text(theorem.by("sorry"), source), timeout:).errors
      return if errors.empty?

      in_source = elaborate(source, timeout:).errors
      raise SourceError, in_source unless in_source.empty?

      raise TermError, errors.map(&:text).join("\n")
    end

    def theorem_axioms(name, text, timeout)
      axioms(name, text, timeout:)
    rescue TermError
      # Not _root_ first: in a namespace the source leaves open, it could name another theorem.
      axioms("_root_.#{name}", text, timeout:)
    end

    def theorem_counterexample(theorem, source = "", timeout: nil, **)
      # Not the theorem's own name: under `open Classical`, em would also be Classical.em.
      name = "#{theorem.name}.counterexample"
      # Not without the last argument: counterexample gives it the block's result, which a theorem has no use for.
      binders = "#{theorem.__send__(:binders)} (_ : Bool)"
      text = -"#{source}\ndef #{name}#{binders} : Bool :=\n  decide (#{theorem.conclusion})"
      # Not bindings of its own: the values found must be of the classes bind gives for the caller's source.
      key = -source.to_s
      @bind_lock.synchronize { @bindings[text] = @bindings[key] ||= Internal::Bindings.new(key) }
      found = counterexample(name, text, timeout:, **) { true }
      return unless found

      # Not every variable: one whose type is a proposition, such as `h: "n > 0"`, has no value.
      _, info = describe(name, text, "counterexample", timeout)
      theorem.variables.keys.zip(info["params"]).reject { _2.key?("proof") }.map(&:first).zip(found.first).to_h
    rescue SourceError => e
      # Not a SourceError for the theorem's own lines: the caller's source does not have them.
      raise if e.errors.any? { it.line <= source.to_s.count("\n") + 1 }

      raise TermError, e.errors.map(&:text).join("\n")
    end
  end

  def self.theorem(name, &block)
    raise ArgumentError, "a theorem needs a block" unless block

    translator = Internal::Translator.new(block)
    variables, conclusion = translator.statement
    Theorem.new(name: name.to_s, variables:, hypotheses: {}, conclusion:, functions: translator.functions.uniq, tactics: nil)
  end
end
