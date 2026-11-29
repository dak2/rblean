# frozen_string_literal: true

require_relative "../../test_helper"
require "stringio"

class TransportTest < Minitest::Test
  def transport_for(bytes)
    input = StringIO.new(bytes.b)
    RbLean::Internal::Transport.new(input, StringIO.new)
  end

  def frame(json)
    body = json.b
    "Content-Length: #{body.bytesize}\r\n\r\n".b + body
  end

  def test_write_counts_bytes_not_characters
    out = StringIO.new
    t = RbLean::Internal::Transport.new(StringIO.new, out)
    t.write({ "text" => "⊢ 𝕜" })
    data = out.string.b
    header, body = data.split("\r\n\r\n".b, 2)
    assert_equal "Content-Length: #{body.bytesize}", header
    assert_equal({ "text" => "⊢ 𝕜" }, JSON.parse(body.force_encoding("UTF-8")))
    assert_operator body.bytesize, :>, body.force_encoding("UTF-8").length
  end

  def test_reads_consecutive_messages_with_multibyte_bodies
    t = transport_for(frame('{"a":"Γ ⊢ 𝕜"}') + frame('{"b":2}'))
    assert_equal({ "a" => "Γ ⊢ 𝕜" }, t.read)
    assert_equal({ "b" => 2 }, t.read)
    assert_nil t.read
  end

  def test_extra_headers_and_case_are_accepted
    body = '{"ok":true}'
    data = "content-length: #{body.bytesize}\r\nContent-Type: application/vscode-jsonrpc; charset=utf-8\r\n\r\n#{body}"
    assert_equal({ "ok" => true }, transport_for(data).read)
  end

  def test_header_split_across_pipe_writes
    r, w = IO.pipe
    t = RbLean::Internal::Transport.new(r, StringIO.new)
    data = frame('{"x":"€"}')
    writer = Thread.new do
      data.each_char.each_slice(3) do |chunk|
        w.write(chunk.join)
        w.flush
        sleep 0.001
      end
      w.close
    end
    assert_equal({ "x" => "€" }, t.read)
    writer.join
    assert_nil t.read
  ensure
    r&.close
  end

  def test_truncated_body_is_eof
    assert_nil transport_for("Content-Length: 10\r\n\r\n{}").read
  end

  def test_missing_length_raises
    assert_raises(RbLean::Error) { transport_for("X: 1\r\n\r\n{}").read }
  end

  def test_concurrent_writes_do_not_interleave
    r, w = IO.pipe
    writer = RbLean::Internal::Transport.new(StringIO.new, w)
    reader = RbLean::Internal::Transport.new(r, StringIO.new)
    threads = 8.times.map do |i|
      Thread.new { 50.times { |j| writer.write({ "i" => i, "j" => j, "pad" => "𝕜" * 100 }) } }
    end
    received = []
    reading = Thread.new { 400.times { received << reader.read } }
    threads.each(&:join)
    reading.join
    assert_equal 400, received.size
    assert(received.all? { |m| m["pad"] == "𝕜" * 100 })
  ensure
    w&.close
    r&.close
  end
end
