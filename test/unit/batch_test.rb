# frozen_string_literal: true

require_relative "../test_helper"

class BatchTest < Minitest::Test
  include RbLeanTestHelper

  def pos(l, c) = RbLean::Position.new(line: l, column: c)
  def span(*a) = RbLean::Span.new(start: pos(a[0], a[1]), stop: pos(a[2], a[3]))

  def test_batch_parse
    out = <<~OUT
      {"severity":"error","pos":{"line":1,"column":22},"endPos":{"line":1,"column":28},"data":"bad"}
      {"severity":"information","pos":{"line":2,"column":0},"endPos":null,"data":"42"}
      not json at all
    OUT
    ms = RbLean::Batch.parse(out)
    assert_equal [:error, :information, :information], ms.map(&:severity)
    assert_equal span(1, 22, 1, 28), ms[0].span
    assert_equal span(2, 0, 2, 0), ms[1].span
    assert_equal "not json at all", ms[2].text
  end

  def test_exception_kills_lean
    Dir.mktmpdir do |dir|
      File.write(File.join(dir, "lean"), "#!/bin/sh\nexec sleep 30\n")
      File.chmod(0o755, File.join(dir, "lean"))
      with_env("PATH" => [dir, ENV.fetch("PATH", "")].join(File::PATH_SEPARATOR)) do
        t = Thread.new { RbLean.elaborate("") }
        t.report_on_exception = false
        sleep 0.5
        t.raise("stop")
        assert_raises(RuntimeError) { assert t.join(5), "elaborate waited for lean" }
      end
    end
  end
end
