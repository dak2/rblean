# frozen_string_literal: true

require_relative "../test_helper"

class BatchParseTest < Minitest::Test
  def pos(l, c) = RbLean::Position.new(line: l, column: c)
  def span(*a) = RbLean::Span.new(start: pos(a[0], a[1]), stop: pos(a[2], a[3]))

  def msg(severity, text, l = 1, c = 0)
    RbLean::Message.new(severity:, text:, span: span(l, c, l, c + 1))
  end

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
end
