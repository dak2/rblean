# frozen_string_literal: true

module RbLean
  Declaration = Data.define(:name, :axioms, :proof) do
    def proof? = proof
  end
end
