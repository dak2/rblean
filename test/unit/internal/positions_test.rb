# frozen_string_literal: true

require_relative "../../test_helper"

class PositionsTest < Minitest::Test
  P = RbLean::Internal::Positions

  def utf16_column(source, column) = P.to_lsp(P.lines(source), 1, column).fetch("character")

  def char_column(source, units)
    position = { "line" => 0, "character" => units }
    P.span_from_lsp(P.lines(source), { "start" => position, "end" => position }).start.column
  end

  def test_only_line_splitting_and_lsp_conversions_are_public
    assert_equal %i[lines span_from_lsp to_lsp], P.singleton_methods.sort
  end

  def test_ascii_is_unchanged
    assert_equal 5, utf16_column("hello world", 5)
    assert_equal 5, char_column("hello world", 5)
  end

  def test_bmp_symbols_are_one_unit
    line = "ℕ ⊢ ∀"
    assert_equal 4, utf16_column(line, 4)
    assert_equal 4, char_column(line, 4)
  end

  def test_math_alphanumerics_are_two_units
    line = "𝕜𝓝 x"
    assert_equal 4, utf16_column(line, 2)
    assert_equal 6, utf16_column(line, 4)
    assert_equal 2, char_column(line, 4)
    assert_equal 4, char_column(line, 6)
  end

  def test_mathlib_style_line
    line = "theorem t {𝕜 : Type*} [NontriviallyNormedField 𝕜] (x : 𝕜) : x = x := rfl"
    col = line.index("rfl")
    assert_equal col + 3, utf16_column(line, col)
    assert_equal col, char_column(line, col + 3)
  end

  def test_round_trip_on_every_column
    line = "a𝕜b⊢c𝓝𝔼d"
    (0..line.length).each do |col|
      assert_equal col, char_column(line, utf16_column(line, col))
    end
  end

  def test_columns_past_the_end_are_kept
    assert_equal 12, utf16_column("𝕜", 11)
    assert_equal 11, char_column("𝕜", 12)
  end

  def test_to_lsp_counts_lines_from_zero
    lines = P.lines("first\n𝓝 second")
    assert_equal({ "line" => 1, "character" => 3 }, P.to_lsp(lines, 2, 2))
  end

  def test_span_from_lsp_converts_both_ends
    lines = P.lines("𝕜 a\n𝓝𝓝 b")
    range = { "start" => { "line" => 0, "character" => 3 }, "end" => { "line" => 1, "character" => 5 } }
    expected = RbLean::Span.new(start: RbLean::Position.new(line: 1, column: 2),
                                stop: RbLean::Position.new(line: 2, column: 3))
    assert_equal expected, P.span_from_lsp(lines, range)
  end

  def test_missing_line_falls_back_to_raw_column
    position = { "line" => 4, "character" => 7 }
    span = P.span_from_lsp([], { "start" => position, "end" => position })
    assert_equal RbLean::Position.new(line: 5, column: 7), span.start
    assert_equal({ "line" => 4, "character" => 7 }, P.to_lsp([], 5, 7))
  end

  def test_binary_source_is_read_as_utf8
    source = "𝕜 x".b
    assert_equal 2, utf16_column(source, 1)
    assert_equal 1, char_column(source, 2)
  end

  def test_us_ascii_source_is_read_as_utf8
    source = "𝕜 x".b.force_encoding(Encoding::US_ASCII)
    assert_equal 2, utf16_column(source, 1)
    assert_equal 1, char_column(source, 2)
  end

  def test_other_encodings_are_converted_to_utf8
    source = "éé x".encode(Encoding::EUC_JP)
    assert_equal 2, utf16_column(source, 2)
    assert_equal 2, char_column(source, 2)
  end

  def test_invalid_bytes_count_as_one_unit
    assert_equal 2, utf16_column("\xFFa", 2)
    assert_equal 1, char_column("\xFFa", 1)
  end

  def test_lines_are_normalized_to_utf8
    assert_equal ["\u{FFFD}", "𝕜"], P.lines("\xFF\n𝕜".b)
    assert_equal ["a", "あ"], P.lines("a\nあ".encode(Encoding::UTF_16LE))
  end

  def test_normalizing_leaves_the_source_untouched
    source = "𝕜".b
    P.lines(source)
    assert_equal Encoding::BINARY, source.encoding
  end
end
