# frozen_string_literal: true

# A tiny LSP server standing in for `lean --server`, to try cases that are
# hard to reproduce with the real Lean. FAKE_LSP_MODE picks the behaviour:
#
#   normal          diagnostics: one error per line containing "error"
#   crash           exits with status 3 (and a line on stderr) on didOpen
#   slow            never answers waitForDiagnostics until it is cancelled
#   noversion       publishes diagnostics without a version
#   server_request  sends client/registerCapability before diagnostics
#   stale           publishes a stale (older version) diagnostic last

require_relative "../../lib/rblean/errors"
require_relative "../../lib/rblean/internal/transport"

MODE = ENV.fetch("FAKE_LSP_MODE", "normal")
$stdout.sync = true
transport = RbLean::Internal::Transport.new($stdin, $stdout)
docs = {}
pending_waits = {}
got_response = false

publish = lambda do |uri|
  doc = docs[uri]
  diagnostics = doc[:text].split("\n", -1).each_with_index.filter_map do |line, i|
    col = line.index("error")
    next unless col

    # Columns in UTF-16 units, like Lean.
    units = line[0, col].encode("UTF-16LE").bytesize / 2
    { "range" => { "start" => { "line" => i, "character" => units },
                   "end" => { "line" => i, "character" => units + 5 } },
      "severity" => 1, "message" => "found error" }
  end
  if MODE == "server_request" && got_response
    diagnostics << { "range" => { "start" => { "line" => 0, "character" => 0 }, "end" => { "line" => 0, "character" => 0 } },
                     "severity" => 3, "message" => "client answered" }
  end
  params = { "uri" => uri, "diagnostics" => diagnostics }
  params["version"] = doc[:version] unless MODE == "noversion"
  transport.write({ "jsonrpc" => "2.0", "method" => "textDocument/publishDiagnostics", "params" => params })
  if MODE == "stale" && doc[:version] > 1
    stale = { "uri" => uri, "version" => doc[:version] - 1,
              "diagnostics" => [{ "range" => { "start" => { "line" => 0, "character" => 0 },
                                               "end" => { "line" => 0, "character" => 1 } },
                                  "severity" => 1, "message" => "stale" }] }
    transport.write({ "jsonrpc" => "2.0", "method" => "textDocument/publishDiagnostics", "params" => stale })
  end
end

while (msg = transport.read)
  method = msg["method"]
  id = msg["id"]
  params = msg["params"]

  if method.nil?
    if id == "s1"
      got_response = true
      # Answer the waits that were held until the client replied.
      pending_waits.each do |wid, uri|
        publish.call(uri)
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
    nil
  when "textDocument/didOpen"
    if MODE == "crash"
      warn "boom: fake server crashed"
      exit 3
    end
    td = params["textDocument"]
    docs[td["uri"]] = { text: td["text"], version: td["version"] }
    if MODE == "server_request"
      transport.write({ "jsonrpc" => "2.0", "id" => "s1", "method" => "client/registerCapability",
                        "params" => { "registrations" => [] } })
    end
  when "textDocument/didChange"
    td = params["textDocument"]
    docs[td["uri"]] = { text: params["contentChanges"].last["text"], version: td["version"] }
  when "textDocument/didClose"
    docs.delete(params["textDocument"]["uri"])
  when "textDocument/waitForDiagnostics"
    if MODE == "slow"
      pending_waits[id] = true
    elsif MODE == "server_request" && !got_response
      pending_waits[id] = params["uri"]
    else
      publish.call(params["uri"])
      transport.write({ "jsonrpc" => "2.0", "id" => id, "result" => {} })
    end
  when "$/cancelRequest"
    cid = params["id"]
    if pending_waits.delete(cid)
      transport.write({ "jsonrpc" => "2.0", "id" => cid, "error" => { "code" => -32_800, "message" => "cancelled" } })
    end
  when "$/lean/plainGoal"
    pos = params["position"]
    transport.write({ "jsonrpc" => "2.0", "id" => id,
                      "result" => { "goals" => ["x : Nat\n⊢ #{pos["line"]}:#{pos["character"]}"], "rendered" => "" } })
  when "textDocument/hover"
    pos = params["position"]
    transport.write({ "jsonrpc" => "2.0", "id" => id,
                      "result" => { "contents" => { "kind" => "markdown", "value" => "at #{pos["line"]}:#{pos["character"]}" },
                                    "range" => { "start" => pos, "end" => { "line" => pos["line"], "character" => pos["character"] + 1 } } } })
  when "shutdown"
    transport.write({ "jsonrpc" => "2.0", "id" => id, "result" => nil })
  when "exit"
    exit 0
  else
    transport.write({ "jsonrpc" => "2.0", "id" => id, "error" => { "code" => -32_601, "message" => "unknown #{method}" } }) if id
  end
end
