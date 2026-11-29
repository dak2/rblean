# frozen_string_literal: true

require_relative "../test_helper"

class DocumentValuesTest < Minitest::Test
  def pos(l, c) = RbLean::Position.new(line: l, column: c)
  def span(*a) = RbLean::Span.new(start: pos(a[0], a[1]), stop: pos(a[2], a[3]))

  def msg(severity, text, l = 1, c = 0)
    RbLean::Message.new(severity:, text:, span: span(l, c, l, c + 1))
  end

  def test_message_from_lsp_converts_utf16
    lines = ["𝕜𝓝 bad"]
    d = { "range" => { "start" => { "line" => 0, "character" => 5 }, "end" => { "line" => 0, "character" => 8 } },
          "severity" => 2, "message" => "hm" }
    m = RbLean::Document.message_from_lsp(lines, d)
    assert_equal :warning, m.severity
    assert_equal span(1, 3, 1, 6), m.span
  end

  def test_message_from_lsp_prefers_full_range
    lines = ["have h : p := by", "  skip"]
    d = { "range" => { "start" => { "line" => 0, "character" => 14 }, "end" => { "line" => 1, "character" => 0 } },
          "fullRange" => { "start" => { "line" => 0, "character" => 14 }, "end" => { "line" => 1, "character" => 6 } },
          "message" => "unsolved goals" }
    assert_equal span(1, 14, 2, 6), RbLean::Document.message_from_lsp(lines, d).span
  end
end
