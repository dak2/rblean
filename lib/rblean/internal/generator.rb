# frozen_string_literal: true

module RbLean
  module Internal
    class Generator
      # Not random text: a property about keys only fails when generated keys collide.
      STRINGS = ["", "a", "b", "𝕜"].freeze
      CHARS = %w[a b 𝕜].freeze
      FIXED = { "UInt8" => 8, "UInt16" => 16, "UInt32" => 32, "UInt64" => 64, "USize" => 64,
                "Int8" => -8, "Int16" => -16, "Int32" => -32, "Int64" => -64 }.transform_values do |bits|
        bits.positive? ? 0..((2**bits) - 1) : -(2**(-bits - 1))..((2**(-bits - 1)) - 1)
      end.freeze
      DEPTH = 100
      private_constant :STRINGS, :CHARS, :FIXED, :DEPTH

      # Not a Lean string kept alone: shrinking needs the value's parts.
      Node = Data.define(:tree, :head, :args)

      # Not `Subtype α`: bind.lean leaves out the condition, so a subtype's values are written as the underlying type's.
      def self.type(tree)
        return type(tree["args"][0]) if tree["const"] == "Subtype"

        args = tree["args"]
        return tree["const"] if args.empty?

        at = tree["explicit"] ? "@" : ""
        "(#{at}#{tree["const"]} #{args.map { type(it) }.join(" ")})"
      end

      # The numbers in a Lean source, and those next to them.
      # Not digits in a name or after a point, such as `UInt8`, `x1` and `p.1`.
      def self.numbers(source)
        found = source.scan(/(?<![\p{L}\p{N}_.])(?:0[xX]\h+|\d[\d_]*)/).map { it.match?(/\A0x/i) ? it.hex : it.to_i }
        found.uniq.flat_map { [it - 1, it, it + 1, -it - 1, -it, -it + 1] }.uniq
      end

      def initialize(types, random, numbers = [])
        @types = types
        @random = random
        @numbers = numbers
      end

      # Not the tree alone: a structure's field may be a subtype too, and its condition applies the same way.
      def subtype?(tree, seen = [])
        return true if tree["const"] == "Subtype" || tree.fetch("args", []).any? { subtype?(it, seen) }

        desc = @types[tree["const"]]
        return false if desc.nil? || seen.include?(tree["const"])

        fields = desc["fields"] || desc.fetch("ctors", []).flat_map { it["fields"] }
        fields.any? { subtype?(it["type"], [*seen, tree["const"]]) }
      end

      def value(tree, size)
        args = tree["args"]
        n = [size, 0].max
        case tree["const"]
        when "Nat" then Node.new(tree, number(0..) || @random.rand(0..(2 * n)), [])
        when "Int" then Node.new(tree, number(nil..nil) || @random.rand((-2 * n)..(2 * n)), [])
        # Not beyond 2**53: a Float skips integers there.
        when "Float" then Node.new(tree, number(-(2**53)..(2**53))&.to_f || (@random.rand((-2 * n)..(2 * n)) / 2.0), [])
        when "Bool" then Node.new(tree, @random.rand(2).zero?, [])
        when "String" then Node.new(tree, STRINGS[@random.rand(0..[n, STRINGS.size - 1].min)], [])
        when "Char" then Node.new(tree, CHARS[@random.rand(CHARS.size)], [])
        when *FIXED.keys then Node.new(tree, number(FIXED[tree["const"]]) || fixed(FIXED[tree["const"]], n), [])
        when "Fin" then Node.new(tree, number(0...fin_size(tree)) || @random.rand(0..[2 * n, fin_size(tree) - 1].min), [])
        # Not `n / 2` as for List: a Vector cannot be empty, so its elements keep the size, as for Prod, to reach DEPTH.
        when "Vector" then Node.new(tree, nil, Array.new(fin_size(tree, 1)) { value(args[0], size) })
        when "List", "Array", "Std.HashSet"
          raise TermError, "no values of a HashSet with its own JSON can be generated" if tree["json"]

          Node.new(tree, nil, Array.new(@random.rand(0..n)) { value(args[0], n / 2) })
        when "Option" then Node.new(tree, nil, @random.rand(4).zero? ? [] : [value(args[0], size)])
        when "Prod" then Node.new(tree, nil, [value(args[0], size), value(args[1], size)])
        when "Sum"
          raise TermError, "no values of a Sum with its own JSON can be generated" if tree["json"]

          side = @random.rand(2)
          Node.new(tree, side.zero? ? "inl" : "inr", [value(args[side], size)])
        when "Except"
          raise TermError, "no values of an Except with its own JSON can be generated" if tree["json"]

          # Not generated: Ruby gives `.ok` and `some` as bare values, so `.ok (some (.error e))` and `.error e` would both be an ExceptError.
          inner = args[1]
          inner = inner["args"][0] while %w[Option Subtype].include?(inner["const"])
          raise TermError, "no values of an Except whose value is an Except can be generated" if inner["const"] == "Except"

          side = @random.rand(2)
          Node.new(tree, side.zero? ? "error" : "ok", [value(args[side], size)])
        when "Std.HashMap"
          raise TermError, "no values of a HashMap with its own JSON can be generated" if tree["json"]

          pair = { "const" => "Prod", "args" => args[0, 2] }
          Node.new(tree, nil, Array.new(@random.rand(0..n)) { value(pair, n / 2) })
        # Not checked here: only Lean knows the condition, so it drops the values that fail it.
        when "Subtype"
          raise TermError, "no values of a subtype with its own JSON can be generated" if tree["json"]

          Node.new(tree, nil, [value(args[0], size)])
        else bound(tree, size)
        end
      end

      def lean(node)
        args = node.args.map { lean(it) }
        case node.tree["const"]
        when "Int", "Float", "Fin", *FIXED.keys then "(#{node.head} : #{self.class.type(node.tree)})"
        when "Char" then "'#{node.head.gsub(/[\\']/) { |c| "\\#{c}" }}'"
        when "Vector" then "(#[#{args.join(", ")}].toVector : #{self.class.type(node.tree)})"
        when "Nat", "Bool" then node.head.to_s
        when "String" then "\"#{node.head.gsub(/[\\"]/) { |c| "\\#{c}" }}\""
        when "List" then "[#{args.join(", ")}]"
        when "Array" then "#[#{args.join(", ")}]"
        when "Option" then args.empty? ? "none" : "(some #{args[0]})"
        when "Prod" then "(#{args.join(", ")})"
        when "Sum", "Except" then "(#{node.tree["const"]}.#{node.head} #{args[0]} : #{self.class.type(node.tree)})"
        # Not the generated entries as the value: equal keys collapse into one, and Lean checks what the property gets.
        when "Std.HashSet" then "(Std.HashSet.ofList [#{args.join(", ")}] : #{self.class.type(node.tree)})"
        when "Std.HashMap" then "(Std.HashMap.ofList [#{args.join(", ")}] : #{self.class.type(node.tree)})"
        when "Subtype" then args[0]
        else bound_lean(node, args)
        end
      end

      # Not every smaller value: the first ones jump furthest, so few rounds reach a small counterexample.
      def shrink(node)
        head = node.head
        case node.tree["const"]
        when "Nat", "Int", "Fin", *FIXED.keys then smaller(head).map { node.with(head: it) }
        when "Float" then [0.0, head.truncate.to_f].uniq.select { it.abs < head.abs }.map { node.with(head: it) }
        when "Bool" then head ? [node.with(head: false)] : []
        when "String" then head.empty? ? [] : [node.with(head: "")]
        when "Char" then head == CHARS[0] ? [] : [node.with(head: CHARS[0])]
        when "List", "Array", "Option", "Std.HashMap", "Std.HashSet" then [*fewer_args(node), *smaller_args(node)]
        when "Prod", "Vector", "Subtype", "Sum", "Except" then smaller_args(node)
        else [*same_type_args(node), *leaves(node), *smaller_args(node)].uniq
        end
      end

      # Not the first input's candidates first: with many of them, the later inputs would never shrink.
      def shrink_case(nodes)
        per_input = nodes.each_with_index.map { |node, i| shrink(node).map { |s| nodes.dup.tap { it[i] = s } } }
        (0...per_input.map(&:size).max.to_i).flat_map { |j| per_input.filter_map { it[j] } }
      end

      private

      # Not always one of them: a property may need a small value next to a large one.
      def number(range)
        return if @numbers.empty? || @random.rand(2).zero?

        within = @numbers.select { range.cover?(it) }
        within[@random.rand(within.size)] unless within.empty?
      end

      # Not only half and one less: from 10001, the smallest above 5100 would take more rounds than there are.
      def smaller(head)
        steps = Array.new(head.abs.bit_length) { head.abs >> (it + 1) }.reject(&:zero?)
        [0, head.abs / 2, *steps.map { head.abs - it }].uniq.select { it < head.abs }.map { it * (head <=> 0) }
      end

      # Not only small values: a fixed width breaks at its ends, where it wraps around.
      def fixed(range, n)
        return range.minmax[@random.rand(2)] if @random.rand(4).zero?

        @random.rand([-2 * n, range.min].max..[2 * n, range.max].min)
      end

      # Not `_`: bind.lean writes a size only when it is a number, such as the 5 in `Fin 5`.
      def fin_size(tree, at = 0)
        size = tree["args"][at]["const"]
        raise TermError, "no values of #{self.class.type(tree)} can be generated" unless size.match?(/\A\d+\z/)
        raise TermError, "#{self.class.type(tree)} has no values" if at.zero? && size == "0"

        size.to_i
      end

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
        Node.new(tree, ctor, fields.map { value(instantiate(it["type"], tree["args"]), size) })
      end

      # Not the constructor for a structure: with `extends` it takes the parent as one field, while the fields here are flattened.
      def bound_lean(node, args)
        desc = @types[node.tree["const"]]
        fields = desc["fields"] || desc["ctors"].find { it["ctor"] == node.head }["fields"]
        # Not the underlying value as is: Lean has no coercion into a subtype, so recast checks it and the case is dropped when it fails.
        # Not the instantiated type: a subtype passed as a type argument is written as its underlying type everywhere, so it needs no recast.
        args = fields.zip(args).map do |f, a|
          written?(f["type"]) ? "(← RbLeanSubtype.recast (#{a} : #{self.class.type(instantiate(f["type"], node.tree["args"]))}))" : a
        end
        if desc.key?("fields")
          values = desc["fields"].zip(args).map { |f, a| "«#{f["name"]}» := #{a}" }
          return "({ #{values.join(", ")} } : #{self.class.type(node.tree)})"
        end
        args.empty? ? node.head : "(#{node.head} #{args.join(" ")})"
      end

      def written?(tree) = tree["const"] == "Subtype" || tree.fetch("args", []).any? { written?(it) }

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
