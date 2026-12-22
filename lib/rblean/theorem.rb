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
      binders = [*variables, *hypotheses].map { |n, type| " (#{n} : #{type})" }.join
      "theorem #{name}#{binders} :\n    #{conclusion} := by\n#{(tactics || default_tactics).gsub(/^(?=.)/, "  ").chomp}\n"
    end

    alias_method :to_s, :to_lean

    private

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

  def self.theorem(name, &block)
    raise ArgumentError, "a theorem needs a block" unless block

    translator = Internal::Translator.new(block)
    variables, conclusion = translator.statement
    Theorem.new(name: name.to_s, variables:, hypotheses: {}, conclusion:, functions: translator.functions.uniq, tactics: nil)
  end
end
