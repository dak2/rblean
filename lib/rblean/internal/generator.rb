# frozen_string_literal: true

module RbLean
  module Internal
    class Generator
      # Not random text: a property about keys only fails when generated keys collide.
      STRINGS = ["", "a", "b", "𝕜"].freeze
      DEPTH = 100
      private_constant :STRINGS, :DEPTH

      def self.type(tree)
        args = tree["args"]
        return tree["const"] if args.empty?

        # Not without @ when an argument is `_`: that one is implicit, so Lean would take the next argument for it.
        at = args.any? { it["const"] == "_" } ? "@" : ""
        "(#{at}#{tree["const"]} #{args.map { type(it) }.join(" ")})"
      end

      def initialize(types, random)
        @types = types
        @random = random
      end

      def term(tree, size)
        const = tree["const"]
        args = tree["args"]
        n = [size, 0].max
        case const
        when "Nat" then @random.rand(0..(2 * n)).to_s
        when "Int" then "(#{@random.rand((-2 * n)..(2 * n))} : Int)"
        when "Float" then "(#{@random.rand((-2 * n)..(2 * n)) / 2.0} : Float)"
        when "Bool" then @random.rand(2).zero?.to_s
        when "String" then lean_string(STRINGS[@random.rand(0..[n, STRINGS.size - 1].min)])
        when "List", "Array"
          items = Array.new(@random.rand(0..n)) { term(args[0], n / 2) }
          "#{"#" if const == "Array"}[#{items.join(", ")}]"
        when "Option" then @random.rand(4).zero? ? "none" : "(some #{term(args[0], size)})"
        when "Prod" then "(#{term(args[0], size)}, #{term(args[1], size)})"
        else bound(tree, size)
        end
      end

      private

      def bound(tree, size)
        desc = @types[tree["const"]]
        # Not only a missing type: one with its own JSON and a proof field has no shape to build values from.
        raise TermError, "no values of #{tree["const"]} can be generated" unless desc&.key?("fields") || desc&.key?("ctors")
        return structure(tree, desc["fields"], size) if desc.key?("fields")

        ctors = desc["ctors"]
        raise TermError, "#{tree["const"]} has no values" if ctors.empty?
        # Not told from the constructors: a field such as `List T` still ends, so only the depth shows a value never does.
        raise TermError, "no finite values of #{tree["const"]} can be generated" if size < -DEPTH

        # Not any constructor once the size runs out: a recursive one would never stop.
        if size <= 0
          leaves = ctors.reject { |c| c["fields"].any? { |f| mentions?(f["type"], tree["const"]) } }
          ctors = leaves unless leaves.empty?
        end
        ctor = ctors[@random.rand(ctors.size)]
        apply(ctor["ctor"], ctor["fields"], tree["args"], size - 1)
      end

      # Not the constructor: with `extends` it takes the parent as one field, while the fields here are flattened.
      def structure(tree, fields, size)
        values = fields.map { |f| "«#{f["name"]}» := #{term(instantiate(f["type"], tree["args"]), size)}" }
        "({ #{values.join(", ")} } : #{self.class.type(tree)})"
      end

      def apply(ctor, fields, args, size)
        return ctor if fields.empty?

        "(#{ctor} #{fields.map { |f| term(instantiate(f["type"], args), size) }.join(" ")})"
      end

      def mentions?(tree, const)
        !tree.key?("param") && (tree["const"] == const || tree["args"].any? { mentions?(it, const) })
      end

      def instantiate(tree, args)
        return args.fetch(tree["param"]) if tree.key?("param")

        { "const" => tree["const"], "args" => tree["args"].map { instantiate(it, args) } }
      end

      def lean_string(text) = "\"#{text.gsub(/[\\"]/) { |c| "\\#{c}" }}\""
    end
  end
end
