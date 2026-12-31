# frozen_string_literal: true

require "steep"

class SteepOracle
  def initialize(sig)
    env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new)
    buffer = RBS::Buffer.new(name: "classes.rbs", content: sig)
    _, directives, decls = RBS::Parser.parse_signature(buffer)
    env.add_source(RBS::Source::RBS.new(buffer, directives, decls))
    env = env.resolve_type_names
    @factory = Steep::AST::Types::Factory.new(builder: RBS::DefinitionBuilder.new(env:))
    @check = Steep::Subtyping::Check.new(builder: Steep::Interface::Builder.new(@factory, implicitly_returns_nil: true))
    @object = Steep::AST::Builtin::Object.instance_type
  end

  def sub?(a, b)
    relation = Steep::Subtyping::Relation.new(sub_type: type(a), super_type: type(b))
    @check.check(relation, self_type: @object, instance_type: @object, class_type: @object,
                           constraints: Steep::Subtyping::Constraints.empty).success?
  # Not a crash of the whole run: Steep raises on some type param constraints, and that is a finding too.
  rescue Steep::Subtyping::Constraints::UnsatisfiedInvariantError
    :raised
  end

  private

  # Not the names as written: Steep reads a relative name such as `String` as `untyped`, which passes every check.
  def type(rbs) = @factory.type(RBS::Parser.parse_type(rbs).map_type_name { |name, *| name.absolute! })
end
