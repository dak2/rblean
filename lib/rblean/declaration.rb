# frozen_string_literal: true

module RbLean
  Declaration = Data.define(:name, :axioms, :proof, :vacuous) do
    def initialize(vacuous: false, **) = super

    def proof? = proof
    def vacuous? = vacuous
  end
end
