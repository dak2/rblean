# frozen_string_literal: true

require_relative "../test_helper"

class ValuesTest < Minitest::Test
  def pos(l, c) = RbLean::Position.new(line: l, column: c)
  def span(*a) = RbLean::Span.new(start: pos(a[0], a[1]), stop: pos(a[2], a[3]))

  def msg(severity, text, l = 1, c = 0)
    RbLean::Message.new(severity:, text:, span: span(l, c, l, c + 1))
  end

  def test_message_to_s_is_gcc_style
    assert_equal "3:26: error: oops", msg(:error, "oops", 3, 26).to_s
    assert_equal "1:0: info: 42", msg(:information, "42").to_s
    assert_equal "1:0: warning: declaration uses `sorry`", msg(:warning, "declaration uses `sorry`").to_s
  end

  def test_message_predicates_and_position
    m = msg(:warning, "w", 2, 4)
    assert m.warning?
    refute m.error?
    assert_equal [2, 4], [m.line, m.column]
  end

  def test_positions_compare
    assert_operator pos(1, 5), :<, pos(2, 0)
    assert_operator pos(2, 3), :>, pos(2, 1)
  end

  def test_result_filters_and_success
    r = RbLean::Result.new(messages: [msg(:warning, "w"), msg(:information, "i")], source: "x")
    assert r.success?
    assert_equal ["w"], r.warnings.map(&:text)
    assert_equal ["i"], r.infos.map(&:text)
    assert_equal %w[w i], r.map(&:text)
    refute RbLean::Result.new(messages: [msg(:error, "e")], source: "x").success?
  end

  def test_result_is_immutable_and_compares_messages_and_source
    a = RbLean::Result.new(messages: [msg(:error, "e")], source: "x")
    b = RbLean::Result.new(messages: [msg(:error, "e")], source: "x", document: Object.new, version: 3)
    assert a.frozen?
    assert a.messages.frozen?
    assert_equal a, b
    assert_equal a.hash, b.hash
    refute_equal a, RbLean::Result.new(messages: [], source: "x")
  end

  def test_result_without_server_raises_no_server_error
    r = RbLean::Result.new(messages: [], source: "x")
    assert_raises(RbLean::NoServerError) { r.goals(line: 1, column: 0) }
    assert_raises(RbLean::NoServerError) { r.hover(line: 1, column: 0) }
  end

  def test_goal_target
    assert_equal "n + 0 = n", RbLean::Goal.new(text: "n : Nat\n⊢ n + 0 = n").target
    assert_equal "p", RbLean::Goal.new(text: "p").target
  end

  def test_message_from_lsp_converts_utf16
    lines = ["😀😀 bad"]
    d = { "range" => { "start" => { "line" => 0, "character" => 5 }, "end" => { "line" => 0, "character" => 8 } },
          "severity" => 2, "message" => "hm" }
    m = RbLean::Document.message_from_lsp(lines, d)
    assert_equal :warning, m.severity
    assert_equal span(1, 3, 1, 6), m.span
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

  def test_check_report_mapping
    raw = {
      "version" => "0.1.0", "sandboxed" => true, "judgement" => "failure",
      "report" => {
        "resolve_dependencies" => { "output" => { "proc" => { "stdout" => "", "stderr" => "" } }, "judgement" => "success" },
        "build_report" => { "output" => { "proc" => { "stdout" => "out", "stderr" => "err" } }, "judgement" => "failure" },
        "check_axioms" => { "output" => { "str" => { "string" => "Uses axioms: propext" } }, "judgement" => "skipped" },
        "kernel_reports" => { "Lean default" => { "output" => { "str" => { "string" => "" } }, "judgement" => "skipped" } }
      }
    }
    r = RbLean::Checker.report(raw)
    refute r.success?
    assert r.sandboxed
    assert_equal "outerr", r.steps["build_report"].output
    assert r.steps["build_report"].failure?
    assert_equal "Uses axioms: propext", r.steps["check_axioms"].output
    assert r.steps["kernel_reports"]["Lean default"].skipped?
    assert_same raw, r.raw
  end

  def test_text_report_for_lake_check_without_json
    ok = RbLean::Checker.text_report(0, "Lean default kernel accepts the solution\n", "")
    assert ok.success?
    assert_nil ok.sandboxed
    assert_empty ok.steps
    refute RbLean::Checker.text_report(1, "", "error").success?
    assert_raises(RbLean::CheckerUnavailable) { RbLean::Checker.text_report(2, "", "no bwrap") }
  end

  def test_check_report_parse_finds_last_object
    assert_equal "accepted", RbLean::Checker.parse_report(%(noise\n{"judgement": "accepted",\n "report": {}}\n))["judgement"]
    assert_nil RbLean::Checker.parse_report("nothing")
  end
end
