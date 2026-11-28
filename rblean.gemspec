# frozen_string_literal: true

require_relative "lib/rblean/version"

Gem::Specification.new do |spec|
  spec.name = "rblean"
  spec.version = RbLean::VERSION
  spec.authors = ["dak2"]
  spec.summary = "Drive Lean 4 from Ruby through the language server built into Lean"
  spec.description = <<~DESC
    rblean talks LSP to the language server that ships with Lean 4 (lean --server,
    or lake serve in a Lake project) and returns messages, tactic goals and hover
    information as Ruby objects. It can also verify a Lake project with lake check.
    Runtime dependencies: the Ruby standard library only.
  DESC
  spec.homepage = "https://github.com/dak2/rblean"
  spec.license = "MIT"
  spec.required_ruby_version = ">= 4.0"

  spec.metadata["source_code_uri"] = spec.homepage
  spec.metadata["rubygems_mfa_required"] = "true"

  spec.files = Dir["lib/**/*.rb", "sig/**/*.rbs", "exe/*", "README.md", "LICENSE.txt"]
  spec.bindir = "exe"
  spec.executables = ["rblean"]
  spec.require_paths = ["lib"]
end
