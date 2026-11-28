# frozen_string_literal: true

require_relative "../test_helper"

class ResultTest < Minitest::Test
  def pos(l, c) = RbLean::Position.new(line: l, column: c)
  def span(*a) = RbLean::Span.new(start: pos(a[0], a[1]), stop: pos(a[2], a[3]))

  def msg(severity, text, l = 1, c = 0)
    RbLean::Message.new(severity:, text:, span: span(l, c, l, c + 1))
  end

  def test_result_filters_and_success
    r = RbLean::Result.new(messages: [msg(:warning, "w"), msg(:information, "i")], source: "x")
    assert r.success?
    assert_equal ["w"], r.warnings.map(&:text)
    assert_equal ["i"], r.infos.map(&:text)
    assert_equal %w[w i], r.messages.map(&:text)
    refute RbLean::Result.new(messages: [msg(:error, "e")], source: "x").success?
  end

  def test_result_is_immutable
    r = RbLean::Result.new(messages: [msg(:error, "e")], source: "x")
    assert r.frozen?
    assert r.messages.frozen?
  end
end
