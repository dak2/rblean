# frozen_string_literal: true

require "open3"

module RbLean
  module Checker
    module_function

    def check(project:, paranoid:)
      lake = File.join(File.dirname(Toolchain.detect.lean), "lake")
      output, status = Open3.capture2e(lake, "check", *("--paranoid" if paranoid), chdir: project.to_s)
      # Not a failed check: exit status 2 and an unknown command mean lake check never ran.
      raise CheckerUnavailable, output.strip if status.exitstatus == 2 || output.include?("unknown command 'check'")

      CheckReport.new(success: status.success?, output:)
    end
  end
end
