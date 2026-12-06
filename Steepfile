# frozen_string_literal: true

target :lib do
  signature "sig"
  check "lib"

  library "open3"
  library "json"
  library "strscan"
  library "tmpdir"
  library "optparse"

  configure_code_diagnostics(Steep::Diagnostic::Ruby.lenient)
end
