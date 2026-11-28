# frozen_string_literal: true

D = Steep::Diagnostic

target :lib do
  signature "sig"
  check "lib"

  library "json", "open3", "uri", "tempfile", "tmpdir", "logger", "optparse", "stringio"

  configure_code_diagnostics(D::Ruby.lenient)
end
