# frozen_string_literal: true

require_relative "../../lib/rblean/errors"
require_relative "../../lib/rblean/internal/transport"

MODE = ENV.fetch("FAKE_LSP_MODE", "normal")
$stdout.sync = true
transport = RbLean::Internal::Transport.new($stdin, $stdout)
docs = {}
# Each didOpen, didChange and didClose, for tests that check what was sent.
sent = []
pending_waits = {}
got_response = false

publish = lambda do |uri|
  doc = docs[uri]
  diagnostics = doc[:text].split("\n", -1).each_with_index.filter_map do |line, i|
    col = line.index("error")
    next unless col

    units = line[0, col].encode("UTF-16LE").bytesize / 2
    { "range" => { "start" => { "line" => i, "character" => units },
                   "end" => { "line" => i, "character" => units + 5 } },
      "severity" => 1, "message" => "found error" }
  end
  if MODE == "server_request" && got_response
    diagnostics << { "range" => { "start" => { "line" => 0, "character" => 0 }, "end" => { "line" => 0, "character" => 0 } },
                     "severity" => 3, "message" => "client answered" }
  end
  if MODE == "unknown_axioms"
    last = doc[:text].count("\n") - 1
    diagnostics << { "range" => { "start" => { "line" => last, "character" => 0 }, "end" => { "line" => last, "character" => 0 } },
                     "severity" => 3, "message" => "'t' uses sorryAx" }
  end
  params = { "uri" => uri, "diagnostics" => diagnostics }
  params["version"] = doc[:version] unless MODE == "noversion"
  transport.write({ "jsonrpc" => "2.0", "method" => "textDocument/publishDiagnostics", "params" => params })
end

while (msg = transport.read)
  method = msg["method"]
  id = msg["id"]
  params = msg["params"]

  if method.nil?
    if id == "s1"
      got_response = true
      pending_waits.each do |wid, uri|
        publish.(uri)
        transport.write({ "jsonrpc" => "2.0", "id" => wid, "result" => {} })
      end
      pending_waits.clear
    end
    next
  end

  case method
  when "initialize"
    transport.write({ "jsonrpc" => "2.0", "id" => id,
                      "result" => { "capabilities" => {}, "serverInfo" => { "name" => "fake", "version" => "0.3.0" } } })
  when "initialized"
    sleep 2 if MODE == "deaf"
  when "textDocument/didOpen"
    crashed = File.join(ENV.fetch("FAKE_LSP_DIR"), "crashed")
    if MODE == "crash" || (MODE == "crash_once" && !File.exist?(crashed))
      File.write(crashed, "")
      warn "boom: fake server crashed"
      exit 3
    end
    td = params["textDocument"]
    docs[td["uri"]] = { text: td["text"], version: td["version"] }
    sent << { "method" => method, "uri" => td["uri"], "version" => td["version"] }
    if MODE == "server_request"
      transport.write({ "jsonrpc" => "2.0", "id" => "s1", "method" => "client/registerCapability",
                        "params" => { "registrations" => [] } })
    end
  when "textDocument/didChange"
    td = params["textDocument"]
    docs[td["uri"]] = { text: params["contentChanges"].last["text"], version: td["version"] }
    sent << { "method" => method, "uri" => td["uri"], "version" => td["version"] }
  when "textDocument/didClose"
    docs.delete(params["textDocument"]["uri"])
    sent << { "method" => method, "uri" => params["textDocument"]["uri"] }
  when "$/fake/sent"
    transport.write({ "jsonrpc" => "2.0", "id" => id, "result" => sent.select { |n| n["uri"] == params["uri"] } })
  when "textDocument/waitForDiagnostics"
    if MODE == "slow"
      pending_waits[id] = true
    elsif MODE == "server_request" && !got_response
      pending_waits[id] = params["uri"]
    else
      publish.(params["uri"])
      transport.write({ "jsonrpc" => "2.0", "id" => id, "result" => {} })
    end
  when "$/cancelRequest"
    cid = params["id"]
    transport.write({ "jsonrpc" => "2.0", "id" => cid, "error" => { "code" => -32_800, "message" => "cancelled" } }) if pending_waits.delete(cid)
  when "$/lean/plainGoal"
    pos = params["position"]
    line = docs.dig(params.dig("textDocument", "uri"), :text).to_s.split("\n")[pos["line"]].to_s
    goals = line.include?("done") ? [] : ["x : Nat\n⊢ #{pos["line"]}:#{pos["character"]}"]
    result = pos["character"].zero? ? nil : { "goals" => goals, "rendered" => "" }
    transport.write({ "jsonrpc" => "2.0", "id" => id, "result" => result })
  when "shutdown"
    transport.write({ "jsonrpc" => "2.0", "id" => id, "result" => nil })
  when "exit"
    exit 0
  else
    transport.write({ "jsonrpc" => "2.0", "id" => id, "error" => { "code" => -32_601, "message" => "unknown #{method}" } }) if id
  end
end
