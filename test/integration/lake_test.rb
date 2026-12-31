# frozen_string_literal: true

require_relative "../test_helper"
require_relative "../support/lake_project"
require "rblean/theorem"

class LakeIntegrationTest < Minitest::Test
  include RbLeanTestHelper

  def setup
    skip "lean not found" unless lean_available?
  end

  def teardown
    assert_no_leftover_processes if lean_available?
  end

  def test_lake_serve_imports_project_modules
    RbLean.start(project: LakeProject.path) do |l|
      r = l.elaborate("import Demo\n#eval hello")
      assert_equal ["\"world\""], r.infos.map(&:text)
    end
  end

  def test_theorem_rejects_a_number_too_large_for_an_imported_alias
    RbLean.start(project: LakeProject.path) do
      theorem = RbLean.theorem(:t, "import Demo") { |x: Byte| x >= 256 }
      assert_equal "256 does not fit in Byte: Lean would take another number for it", assert_raises(RbLean::TermError) { theorem.prove }.message
    end
  end

  def test_a_running_server_follows_lake_build
    Dir.mktmpdir do |dir|
      %w[lakefile.toml lean-toolchain].each { FileUtils.cp(File.join(LakeProject.path, it), dir) }
      build = lambda do |n|
        File.write(File.join(dir, "Demo.lean"), "def answer (k : Nat) := k + #{n}\n")
        lake = File.join(File.dirname(RbLeanTestHelper::LEAN), "lake")
        out, status = Open3.capture2e(lake, "build", chdir: dir)
        assert_predicate status, :success?, out
      end
      build.(1)
      RbLean.start(project: dir) do |l|
        theorem = RbLean.theorem(:t, "import Demo") { answer(0) == 1 }
        doc = l.document("Use.lean")
        value = -> { doc.elaborate("import Demo\n#eval answer 0").infos.map(&:text) }
        assert_predicate theorem, :prove
        assert_equal ["1"], value.()
        build.(2)
        refute_predicate theorem, :prove
        assert_equal ["2"], value.()
      end
    end
  end

  def test_axioms_in_a_project_file
    file = File.join(LakeProject.path, "Demo", "𝕜.lean")
    source = "instance : Inhabited Nat := ⟨sorry⟩\n"
    FileUtils.mkdir_p(File.dirname(file))
    File.write(file, source)
    RbLean.start(project: LakeProject.path) do |l|
      doc = l.document(file)
      # Not l.declaration_axioms: a scratch document is another module, so the instance gets another suffix.
      assert_equal({ "instInhabitedNat_demo" => ["sorryAx"] }, doc.declaration_axioms(source))
      assert_equal ["sorryAx"], doc.axioms("instInhabitedNat_demo", source)
    end
  ensure
    FileUtils.rm_rf(File.dirname(file))
  end
end
