# frozen_string_literal: true

module RbLean
  CheckReport = Data.define(:judgement, :sandboxed, :steps, :raw) do
    def success? = judgement == "accepted"
  end

  CheckReport::Step = Data.define(:judgement, :output) do
    def success? = judgement == "success"
    def skipped? = judgement == "skipped"
    def failure? = judgement == "failure"
  end
end
