# frozen_string_literal: true

require_relative "../test_helper"
require_relative "../support/fake_lean"

class FakeDocumentTest < Minitest::Test
  include RbLeanTestHelper

  def teardown
    assert_no_leftover_processes
    cleanup_fake_dirs
  end

  def start_fake(mode = "normal", &) = with_fake_lean(mode) { RbLean.start(timeout: 10, &) }

  # What the fake server received for the document: [method, version] pairs.
  def sent(server, doc)
    server.instance_variable_get(:@protocol).request("$/fake/sent", { "uri" => doc.uri }, timeout: 5).map { |n| [n["method"], n["version"]] }
  end

  def test_goals_convert_columns_to_utf16
    start_fake do |s|
      goals = s.document("𝕜.lean").goals("𝕜𝓝 x\n", line: 1, column: 3)
      assert_equal [RbLean::Goal.new(text: "x : Nat\n⊢ 0:5")], goals
    end
  end

  def test_no_tactic_is_nil_and_no_goals_is_empty
    start_fake do |s|
      doc = s.document("A.lean")
      assert_nil doc.goals("done\n", line: 1, column: 0)
      assert_equal [], doc.goals("done\n", line: 1, column: 1)
    end
  end

  def test_document_is_reused_and_elaborated_again
    start_fake do |s|
      doc = s.document("A.lean")
      assert_same doc, s.document("A.lean")
      assert_equal 1, doc.elaborate("error").errors.size
      assert doc.elaborate("fine").success?
    end
  end

  def test_bad_position
    start_fake do |s|
      doc = s.document("A.lean")
      assert_raises(ArgumentError) { doc.goals("x", line: 0, column: 0) }
      assert_raises(ArgumentError) { doc.goals("x", line: 1, column: -1) }
    end
  end

  def test_unchanged_text_is_not_resent
    start_fake do |s|
      doc = s.document("A.lean")
      doc.elaborate("x")
      doc.goals("x", line: 1, column: 1)
      doc.elaborate("y")
      assert_equal [["textDocument/didOpen", 1], ["textDocument/didChange", 2]], sent(s, doc)
    end
  end

  def test_closed_document_raises_and_closes_once
    start_fake do |s|
      doc = s.document("A.lean")
      doc.elaborate("error")
      doc.close
      doc.close
      assert doc.closed?
      assert_raises(RbLean::ClosedError) { doc.elaborate("error error") }
      assert_raises(RbLean::ClosedError) { doc.goals("x", line: 1, column: 1) }
      assert_equal [["textDocument/didOpen", 1], ["textDocument/didClose", nil]], sent(s, doc)

      fresh = s.document("A.lean")
      refute_same doc, fresh
      assert_equal 2, fresh.elaborate("error\nerror").errors.size
    end
  end

  def test_closed_server
    start_fake do |s|
      doc = s.document("A.lean")
      s.close
      assert_raises(RbLean::ClosedError) { doc.elaborate("x") }
      assert_raises(RbLean::ClosedError) { s.document("B.lean") }
    end
  end

  def test_timeout_names_the_method
    start_fake("slow") do |s|
      doc = s.document("A.lean")
      assert_equal "elaborate", assert_raises(RbLean::TimeoutError) { doc.elaborate("x", timeout: 0.2) }.method_name
      assert_equal "goals", assert_raises(RbLean::TimeoutError) { doc.goals("x", line: 1, column: 1, timeout: 0.2) }.method_name
    end
  end

  def test_timeout_covers_waiting_for_another_call
    start_fake("slow") do |s|
      doc = s.document("A.lean")
      first = Thread.new do
        doc.elaborate("x", timeout: 3)
      rescue StandardError => e
        e
      end
      sleep 0.3
      started = RbLean::Internal::Deadline.now
      err = assert_raises(RbLean::TimeoutError) { doc.goals("y", line: 1, column: 1, timeout: 0.3) }
      assert_equal "goals", err.method_name
      assert_operator RbLean::Internal::Deadline.now - started, :<, 1.5
      assert_kind_of RbLean::TimeoutError, first.value
      # Not sent: the call that timed out while waiting must not replace the text of the call that held the document.
      assert_equal [["textDocument/didOpen", 1]], sent(s, doc)
    end
  end

  def test_source_must_be_valid_utf8
    start_fake do |s|
      doc = s.document("A.lean")
      assert_raises(ArgumentError) { doc.elaborate("bad \xff error") }
      assert_equal 1, doc.elaborate("error").errors.size
      assert_equal [["textDocument/didOpen", 1]], sent(s, doc)
    end
  end

  def test_us_ascii_source_is_read_as_utf8_and_unconvertible_is_rejected
    start_fake do |s|
      doc = s.document("A.lean")
      assert doc.elaborate("-- 𝕜\n".b.force_encoding(Encoding::US_ASCII)).success?
      assert_raises(ArgumentError) { doc.elaborate("\x81".b.force_encoding(Encoding::Windows_1252)) }
      assert_equal [["textDocument/didOpen", 1]], sent(s, doc)
    end
  end

  class Interrupted < Exception; end # rubocop:disable Lint/InheritException

  def test_interrupted_change_is_sent_again
    start_fake do |s|
      doc = s.document("A.lean")
      assert doc.elaborate("fine").success?
      s.instance_variable_get(:@protocol).singleton_class.define_method(:notify) do |*_args, **_kw|
        singleton_class.remove_method(:notify)
        raise Interrupted
      end
      assert_raises(Interrupted) { doc.elaborate("error") }
      assert_equal 1, doc.elaborate("error").errors.size
      assert_equal [["textDocument/didOpen", 1], ["textDocument/didClose", nil], ["textDocument/didOpen", 3]], sent(s, doc)
    end
  end
end
