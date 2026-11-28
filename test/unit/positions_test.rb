# frozen_string_literal: true

require_relative "../test_helper"

class PositionsTest < Minitest::Test
  P = RbLean::Internal::Positions

  def test_ascii_is_unchanged
    assert_equal 5, P.char_to_utf16("hello world", 5)
    assert_equal 5, P.utf16_to_char("hello world", 5)
  end

  def test_bmp_symbols_are_one_unit
    line = "Γ ⊢ x"
    assert_equal 4, P.char_to_utf16(line, 4)
    assert_equal 4, P.utf16_to_char(line, 4)
  end

  def test_surrogate_pairs_are_two_units
    line = "😀😀 x"
    assert_equal 4, P.char_to_utf16(line, 2)
    assert_equal 6, P.char_to_utf16(line, 4)
    assert_equal 2, P.utf16_to_char(line, 4)
    assert_equal 4, P.utf16_to_char(line, 6)
  end

  # The measurement in the design doc (Lean 4.37.0-rc1): an error behind two
  # emoji is at column 34 in `lean --json` (characters) and 36 over LSP (UTF-16).
  def test_measured_line_from_the_design
    line = %(example : "😀😀" = "a" ++ "b" := by exact rfl)
    col = 34
    assert_equal 36, P.char_to_utf16(line, col)
    assert_equal col, P.utf16_to_char(line, 36)
  end

  def test_round_trip_on_every_column
    line = "a😀b⊢c😀😀d"
    (0..line.length).each do |col|
      assert_equal col, P.utf16_to_char(line, P.char_to_utf16(line, col))
    end
  end

  def test_columns_past_the_end_are_kept
    assert_equal 12, P.char_to_utf16("😀", 11)
    assert_equal 11, P.utf16_to_char("😀", 12)
  end

  def test_to_and_from_lsp
    lines = P.lines("first\n😀 second")
    assert_equal({ "line" => 1, "character" => 3 }, P.to_lsp(lines, 2, 2))
    assert_equal RbLean::Position.new(line: 2, column: 2), P.from_lsp(lines, { "line" => 1, "character" => 3 })
  end

  def test_missing_line_falls_back_to_raw_column
    assert_equal RbLean::Position.new(line: 5, column: 7), P.from_lsp([], { "line" => 4, "character" => 7 })
  end
end
