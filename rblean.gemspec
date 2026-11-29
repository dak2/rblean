# frozen_string_literal: true

require_relative "lib/rblean/version"

Gem::Specification.new do |spec|
  spec.name = "rblean"
  spec.version = RbLean::VERSION
  spec.authors = ["dak2"]
  spec.summary = "Drive Lean from Ruby through the language server built into Lean"
  spec.homepage = "https://github.com/dak2/rblean"
  spec.license = "MIT"
  spec.required_ruby_version = ">= 4.0"

  spec.metadata["source_code_uri"] = spec.homepage
  spec.metadata["rubygems_mfa_required"] = "true"

  spec.files = Dir["lib/**/*.rb", "exe/*", "README.md", "LICENSE.txt"]
  spec.bindir = "exe"
  spec.executables = Dir["exe/*"].map { |f| File.basename(f) }
  spec.require_paths = ["lib"]
  spec.add_dependency "logger"
end
