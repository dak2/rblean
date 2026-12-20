# frozen_string_literal: true

module RbLean
  module Internal
    class Generator
      # Not random text: a property about keys only fails when generated keys collide.
      STRINGS = ["", "a", "b", "𝕜"].freeze
      DEPTH = 100
      SUBTYPE = "counterexample cannot take a subtype"
      private_constant :STRINGS, :DEPTH, :SUBTYPE

      # Not a Lean string kept alone: shrinking needs the value's parts.
      Node = Data.define(:tree, :head, :args)

      def self.type(tree)
        # Not `Subtype α`: the type needs its condition, which bind.lean leaves out.
        raise TermError, SUBTYPE if tree["const"] == "Subtype"

        args = tree["args"]
        return tree["const"] if args.empty?

        at = tree["explicit"] ? "@" : ""
        "(#{at}#{tree["const"]} #{args.map { type(it) }.join(" ")})"
      end

      def initialize(types, random)
        @types = types
        @random = random
      end

      def value(tree, size)
        args = tree["args"]
        n = [size, 0].max
        case tree["const"]
        when "Nat" then Node.new(tree, @random.rand(0..(2 * n)), [])
        when "Int" then Node.new(tree, @random.rand((-2 * n)..(2 * n)), [])
        when "Float" then Node.new(tree, @random.rand((-2 * n)..(2 * n)) / 2.0, [])
        when "Bool" then Node.new(tree, @random.rand(2).zero?, [])
        when "String" then Node.new(tree, STRINGS[@random.rand(0..[n, STRINGS.size - 1].min)], [])
        when "List", "Array" then Node.new(tree, nil, Array.new(@random.rand(0..n)) { value(args[0], n / 2) })
        when "Option" then Node.new(tree, nil, @random.rand(4).zero? ? [] : [value(args[0], size)])
        when "Prod" then Node.new(tree, nil, [value(args[0], size), value(args[1], size)])
        # Not values of the underlying type: most would fail the condition, which only Lean can check.
        when "Subtype" then raise TermError, SUBTYPE
        else bound(tree, size)
        end
      end

      def lean(node)
        args = node.args.map { lean(it) }
        case node.tree["const"]
        when "Int", "Float" then "(#{node.head} : #{node.tree["const"]})"
        when "Nat", "Bool" then node.head.to_s
        when "String" then "\"#{node.head.gsub(/[\\"]/) { |c| "\\#{c}" }}\""
        when "List" then "[#{args.join(", ")}]"
        when "Array" then "#[#{args.join(", ")}]"
        when "Option" then args.empty? ? "none" : "(some #{args[0]})"
        when "Prod" then "(#{args.join(", ")})"
        else bound_lean(node, args)
        end
      end

      # Not every smaller value: the first ones jump furthest, so few rounds reach a small counterexample.
      def shrink(node)
        head = node.head
        case node.tree["const"]
        when "Nat", "Int" then [0, head / 2, head - (head <=> 0)].uniq.select { it.abs < head.abs }.map { node.with(head: it) }
        when "Float" then [0.0, head.truncate.to_f].uniq.select { it.abs < head.abs }.map { node.with(head: it) }
        when "Bool" then head ? [node.with(head: false)] : []
        when "String" then head.empty? ? [] : [node.with(head: "")]
        when "List", "Array", "Option" then [*fewer_args(node), *smaller_args(node)]
        when "Prod" then smaller_args(node)
        else [*same_type_args(node), *leaves(node), *smaller_args(node)].uniq
        end
      end

      # Not the first input's candidates first: with many of them, the later inputs would never shrink.
      def shrink_case(nodes)
        per_input = nodes.each_with_index.map { |node, i| shrink(node).map { |s| nodes.dup.tap { it[i] = s } } }
        (0...per_input.map(&:size).max.to_i).flat_map { |j| per_input.filter_map { it[j] } }
      end

      private

      def bound(tree, size)
        desc = @types[tree["const"]]
        # Not only a missing type: one with its own JSON and a proof field has no shape to build values from.
        raise TermError, "no values of #{tree["const"]} can be generated" unless desc&.key?("fields") || desc&.key?("ctors")
        return apply(tree, desc["ctor"], desc["fields"], size) if desc.key?("fields")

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
        apply(tree, ctor["ctor"], ctor["fields"], size - 1)
      end

      def apply(tree, ctor, fields, size)
        Node.new(tree, ctor, fields.map { |f| value(instantiate(f["type"], tree["args"]), size) })
      end

      # Not the constructor for a structure: with `extends` it takes the parent as one field, while the fields here are flattened.
      def bound_lean(node, args)
        desc = @types[node.tree["const"]]
        if desc.key?("fields")
          values = desc["fields"].zip(args).map { |f, a| "«#{f["name"]}» := #{a}" }
          return "({ #{values.join(", ")} } : #{self.class.type(node.tree)})"
        end
        args.empty? ? node.head : "(#{node.head} #{args.join(" ")})"
      end

      def fewer_args(node)
        return [] if node.args.empty?

        removed = node.args.each_index.map { |i| node.with(args: node.args.reject.with_index { |_, j| i == j }) }
        [node.with(args: []), *(node.args.size > 1 ? removed : [])]
      end

      def smaller_args(node)
        node.args.each_with_index.flat_map do |arg, i|
          shrink(arg).map { |s| node.with(args: node.args.dup.tap { it[i] = s }) }
        end
      end

      def same_type_args(node) = node.args.select { it.tree == node.tree }

      def leaves(node)
        desc = @types[node.tree["const"]]
        return [] unless desc&.key?("ctors") && !node.args.empty?

        desc["ctors"].select { it["fields"].empty? }.map { node.with(head: it["ctor"], args: []) }
      end

      def mentions?(tree, const)
        !tree.key?("param") && (tree["const"] == const || tree["args"].any? { mentions?(it, const) })
      end

      def instantiate(tree, args)
        return args.fetch(tree["param"]) if tree.key?("param")

        tree.merge("args" => tree["args"].map { instantiate(it, args) })
      end
    end
  end
end
