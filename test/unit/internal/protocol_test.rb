# frozen_string_literal: true

require_relative "../../test_helper"

class ProtocolTest < Minitest::Test
  def setup
    @report = Thread.report_on_exception
    Thread.report_on_exception = false
    @server_in, @client_out = IO.pipe
    @client_in, server_out = IO.pipe
    @server = RbLean::Internal::Transport.new(@server_in, server_out)
    @notifications = Thread::Queue.new
    @protocol = RbLean::Internal::Protocol.new(
      RbLean::Internal::Transport.new(@client_in, @client_out),
      on_notification: ->(method, params) { @notifications << [method, params] },
      on_eof: -> { RbLean::ServerCrashed.new(nil, "gone") }
    )
    @server_out = server_out
  end

  def teardown
    Thread.report_on_exception = @report
    [@client_out, @server_out].each { |io| io.close unless io.closed? }
  end

  def answer
    request = @server.read
    yield request
  end

  def test_responses_reach_their_own_callers
    a = Thread.new { @protocol.request("a", {}, timeout: 5) }
    b = Thread.new { @protocol.request("b", {}, timeout: 5) }
    first = @server.read
    second = @server.read
    [second, first].each { |r| @server.write({ "id" => r["id"], "result" => r["method"] }) }
    assert_equal %w[a b], [a.value, b.value]
  end

  def test_error_response_raises_server_error
    t = Thread.new { @protocol.request("x", {}, timeout: 5) }
    answer { |r| @server.write({ "id" => r["id"], "error" => { "code" => -32_601, "message" => "nope" } }) }
    err = assert_raises(RbLean::ServerError) { t.value }
    assert_equal(-32_601, err.code)
  end

  def test_timeout_sends_cancel
    err = assert_raises(RbLean::TimeoutError) { @protocol.request("slow", {}, timeout: 0.1) }
    assert_equal "slow", err.method_name
    request = @server.read
    cancel = @server.read
    assert_equal "$/cancelRequest", cancel["method"]
    assert_equal request["id"], cancel.dig("params", "id")
  end

  def test_notifications_and_server_requests
    @server.write({ "method" => "window/logMessage", "params" => { "message" => "hi" } })
    assert_equal ["window/logMessage", { "message" => "hi" }], @notifications.pop(timeout: 5)
    @server.write({ "id" => "s1", "method" => "client/registerCapability", "params" => {} })
    assert_equal({ "id" => "s1", "jsonrpc" => "2.0", "result" => nil }, @server.read)
  end

  def test_eof_fails_pending_and_later_calls
    t = Thread.new { @protocol.request("x", {}, timeout: 5) }
    @server.read
    @server_out.close
    assert_raises(RbLean::ServerCrashed) { t.value }
    assert_raises(RbLean::ServerCrashed) { @protocol.request("y", {}, timeout: 5) }
    assert @protocol.failed?
  end

  def test_write_failure_fails_every_caller_while_the_output_stays_open
    pending = Thread.new { @protocol.request("a", {}) }
    @server.read
    @server_in.close
    assert_raises(RbLean::ServerCrashed) { @protocol.request("b", {}, timeout: 5) }
    assert @protocol.failed?
    assert_raises(RbLean::ServerCrashed) { pending.join(2)&.value or flunk("pending request was not woken") }
  ensure
    pending&.kill
  end

  def test_timeout_applies_while_the_server_is_not_reading
    call = Thread.new { @protocol.request("big", { "text" => "x" * 1_000_000 }, timeout: 0.2) }
    assert_raises(RbLean::TimeoutError) { call.join(3)&.value or flunk("request outlived its timeout") }
  ensure
    call&.kill
  end

  def test_notify_timeout_applies_while_the_server_is_not_reading
    call = Thread.new { @protocol.notify("big", { "text" => "x" * 1_000_000 }, timeout: 0.2) }
    err = assert_raises(RbLean::TimeoutError) { call.join(3)&.value or flunk("notify outlived its timeout") }
    assert_equal "big", err.method_name
  ensure
    call&.kill
  end

  def test_keeps_reading_while_a_write_is_blocked
    call = Thread.new { @protocol.request("big", { "text" => "x" * 1_000_000 }) }
    assert IO.select([@server_in], nil, nil, 2)
    @server.write({ "id" => "s1", "method" => "client/registerCapability", "params" => {} })
    @server.write({ "method" => "window/logMessage", "params" => {} })
    assert_equal ["window/logMessage", {}], @notifications.pop(timeout: 2)
  ensure
    call&.kill
  end

  def test_crash_reports_why_the_output_could_not_be_decoded
    pending = Thread.new { @protocol.request("x", {}, timeout: 5) }
    @server.read
    @server_out.write("Content-Length: 3\r\n\r\n{{{")
    err = assert_raises(RbLean::ServerCrashed) { pending.value }
    assert_includes err.message, "JSON::ParserError"
    assert_includes err.message, "gone"
  end

  def test_unserializable_params_raise_to_the_caller_only
    assert_raises(JSON::GeneratorError) { @protocol.request("x", { "n" => Float::NAN }, timeout: 5) }
    assert_raises(JSON::GeneratorError) { @protocol.notify("x", { "n" => Float::NAN }) }
    refute @protocol.failed?
  end
end
