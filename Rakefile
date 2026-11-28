# frozen_string_literal: true

require "rake/testtask"

Rake::TestTask.new(:test) do |t|
  t.libs << "lib" << "test"
  t.test_files = FileList["test/unit/**/*_test.rb", "test/integration/**/*_test.rb"]
  t.warning = true
end

Rake::TestTask.new("test:unit") do |t|
  t.libs << "lib" << "test"
  t.test_files = FileList["test/unit/**/*_test.rb"]
  t.warning = true
end

Rake::TestTask.new("test:integration") do |t|
  t.libs << "lib" << "test"
  t.test_files = FileList["test/integration/**/*_test.rb"]
  t.warning = true
end

desc "Type-check the gem with Steep"
task :steep do
  sh "bundle exec steep check"
end

task default: :test
