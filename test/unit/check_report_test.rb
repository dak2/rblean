# frozen_string_literal: true

require_relative "../test_helper"

class CheckReportTest < Minitest::Test
  def pos(l, c) = RbLean::Position.new(line: l, column: c)
  def span(*a) = RbLean::Span.new(start: pos(a[0], a[1]), stop: pos(a[2], a[3]))

  def msg(severity, text, l = 1, c = 0)
    RbLean::Message.new(severity:, text:, span: span(l, c, l, c + 1))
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
