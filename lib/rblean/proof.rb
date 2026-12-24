# frozen_string_literal: true

module RbLean
  Proof = Data.define(:result, :axioms) do
    # Not success? alone: Lean accepts a proof by sorry, or from any axiom the source declares.
    def proved? = result.success? && (axioms - Proof::STANDARD_AXIOMS).empty?
  end

  Proof::STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
end
