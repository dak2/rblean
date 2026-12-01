# frozen_string_literal: true

module RbLean
  module Internal
    Deadline = Data.define(:at) do
      def self.after(seconds) = new(at: seconds && (now + seconds))

      def self.now = Process.clock_gettime(Process::CLOCK_MONOTONIC)

      def remaining = at && [at - Deadline.now, 0].max
    end
  end
end
