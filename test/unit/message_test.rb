# frozen_string_literal: true

require_relative "../test_helper"

class MessageTest < Minitest::Test
  def pos(l, c) = RbLean::Position.new(line: l, column: c)
  def span(*a) = RbLean::Span.new(start: pos(a[0], a[1]), stop: pos(a[2], a[3]))

  def msg(severity, text, l = 1, c = 0)
    RbLean::Message.new(severity:, text:, span: span(l, c, l, c + 1))
  end

  def test_message_predicates_and_position
    m = msg(:warning, "w", 2, 4)
    assert m.warning?
    refute m.error?
    assert_equal [2, 4], [m.line, m.column]
  end
end
