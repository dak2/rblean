# frozen_string_literal: true

require "prism"

module RbLean
  module Internal
    # Translates a block's source into a Lean term.
    # Not by running the block: Ruby would evaluate `1 - 2` before Lean sees it, and `p || q` would leave q out.
    class Translator
      ATOM = 1024
      APP = 1023
      # Lean's own precedences: [symbol, level, left operand's minimum, right operand's minimum]
      INFIX = {
        :** => ["^", 75, 76, 75], :* => ["*", 70, 70, 71], :/ => ["/", 70, 70, 71], :% => ["%", 70, 70, 71],
        :+ => ["+", 65, 65, 66], :- => ["-", 65, 65, 66],
        :== => ["=", 50, 51, 51], :!= => ["≠", 50, 51, 51], :< => ["<", 50, 51, 51], :<= => ["≤", 50, 51, 51],
        :> => [">", 50, 51, 51], :>= => ["≥", 50, 51, 51],
        :and => ["∧", 35, 36, 35], :or => ["∨", 30, 31, 30], :implies => ["→", 25, 26, 25]
      }.freeze
      NAME = /\A[\p{L}_][\p{L}\p{N}_]*[?!]?\z/
      # Ruby's instructions that read or write a local
      LOCAL = /[gs]et(?:local|blockparam)/
      # The names that Lean reads without quotes, unless they are keywords
      PLAIN = /\A[A-Za-z_α-κμ-ωΑ-ΟΡΤ-Ω\u{2100}-\u{214F}\u{1D49C}-\u{1D59F}][A-Za-z\d_'?!₀-₉α-κμ-ωΑ-ΟΡΤ-Ω\u{2100}-\u{214F}\u{1D49C}-\u{1D59F}]*\z/
      KEYWORDS = %w[
        abbrev at attribute axiom bif break by calc catch class coinductive continue def deriving do elab else end example exists export extends
        finally for forall from fun generalizing have haveI hiding idbg if import in include inductive infix infixl infixr initialize instance
        let letI local macro match meta mut mutual namespace nofun nomatch noncomputable nonrec notation omit opaque open partial postfix prefix
        private protected public recall renaming repeat return scoped seal section show simproc sorry structure suffices syntax then theorem try
        universe unless unsafe unseal until using variable where while with
      ].freeze
      private_constant :ATOM, :APP, :INFIX, :NAME, :LOCAL, :PLAIN, :KEYWORDS

      attr_reader :functions

      # Not every name quoted: Lean reads `«n»` as `n`, but people read the theorem too.
      def self.quote(name, keywords: KEYWORDS) = name.match?(PLAIN) && !keywords.include?(name) ? name : "«#{name}»"

      def initialize(block, names: [], bare_names: false)
        @binding = block.binding
        @node = find(block)
        @names = names.map(&:to_s)
        @bare_names = bare_names
        @functions = []
      end

      # The variables' types and the conclusion.
      def statement
        variables = typed_variables
        [variables, term(single(@node.body || reject(@node)), 0)]
      end

      def conditions
        reject(@node.parameters) if @node.parameters
        conjuncts(single(@node.body || reject(@node))).map { term(it, 0) }
      end

      def tactics
        reject(@node.parameters) if @node.parameters
        body = @node.body
        reject(body || @node) unless body.is_a?(Prism::StatementsNode)
        body.body.map { term(it, 0) }.join("\n")
      end

      private

      def typed_variables
        return {} unless @node.parameters

        list = @node.parameters.is_a?(Prism::BlockParametersNode) ? @node.parameters.parameters : reject(@node.parameters)
        keywords = list ? list.keywords : []
        reject(@node.parameters) if list.nil? || list.compact_child_nodes.size != keywords.size || @node.parameters.locals.any?
        keywords.to_h { typed(it) }
      end

      # The name and the type of `n: Nat`.
      def typed(node)
        raise ArgumentError, "#{node.name} needs a Lean type, such as `#{node.name}: Nat`" unless node.is_a?(Prism::OptionalKeywordParameterNode)

        type = type(node.value, 0)
        @names += [node.name.to_s]
        [node.name, type]
      end

      def type(node, level)
        # Not only constants: Ruby has no syntax for a type such as `Nat → Nat`.
        return level.zero? ? node.unescaped : "(#{node.unescaped})" if node.is_a?(Prism::StringNode)
        return term(node, level) unless node.is_a?(Prism::CallNode) && node.name == :[] && node.receiver && node.arguments

        text = [node.receiver, *node.arguments.arguments].map { type(it, ATOM) }.join(" ")
        level > APP ? "(#{text})" : text
      end

      def conjuncts(node)
        node = single(node.body || reject(node)) while node.is_a?(Prism::ParenthesesNode)
        node.is_a?(Prism::AndNode) ? conjuncts(node.left) + conjuncts(node.right) : [node]
      end

      def find(block)
        iseq = RubyVM::InstructionSequence.of(block)
        # Not source_location first: it is relative in the main script, so after Dir.chdir it may name another file.
        path = iseq&.absolute_path || block.source_location[0]
        lines = iseq&.script_lines
        source = lines ? lines.join : (File.read(path) if iseq && File.file?(path))
        found = source ? blocks_at(source, iseq.to_a.dig(4, :code_location), absolute: lines.nil?) : []
        # Not the first of several: in irb, blocks of one shape on different lines cannot be told apart.
        place = block.source_location.join(":")
        raise ArgumentError, "cannot read the block's source at #{place}" unless found.uniq(&:slice).size == 1
        # Not translated: the block that runs is not the one in the file now.
        raise ArgumentError, "the block at #{place} was edited after Ruby loaded it" unless lines || loaded_from?(source, iseq)

        found.first
      end

      # Not the file's time against the process's: a file may be edited and then loaded, or loaded again.
      def loaded_from?(source, iseq)
        # Not with warnings: Ruby already gave them when it loaded the file.
        verbose = $VERBOSE
        $VERBOSE = nil
        loaded = [compiled(iseq.to_a), local_names(iseq)]
        iseqs = [RubyVM::InstructionSequence.compile(source, iseq.path, iseq.absolute_path)]
        iseqs.each { |i| i.each_child { iseqs << it } }
        iseqs.any? { [compiled(it.to_a), local_names(it)] == loaded }
      rescue SyntaxError
        false
      ensure
        $VERBOSE = verbose
      end

      # The parts of an instruction sequence that depend only on the block and its place.
      def compiled(value)
        return value unless value.is_a?(Array)
        return value.map { compiled(it) } unless value.first == "YARVInstructionSequence/SimpleDataFormat"

        *names, body = value.values_at(10, 11, 12, 13)
        # Not the line numbers and events among the instructions: Coverage and TracePoint may add to them.
        # Not the slots of locals: a new variable outside the block moves them.
        code = body.grep(Array).map { |name, *operands| [name, *operands.drop(name.match?(LOCAL) ? 1 : 0)] }
        [value[4][:code_location], *names, code].map { compiled(it) }
      end

      # Not from to_a: it has only the slots of the locals outside the block.
      def local_names(iseq) = iseq.disasm.scan(/#{LOCAL}\w*\s+(\S+)@/)

      # Not Prism.find: it needs a file, and in one edited since it was loaded its node id may be another node's.
      def blocks_at(source, where, absolute:)
        # Not absolute in irb: it counts lines over the whole session, but keeps only the current input.
        place = ->(line, column, last, last_column) { [absolute ? line : 0, column, last - line, last_column] }
        # Not without the scope: a variable from an earlier irb input would parse as a method call.
        nodes = [Prism.parse(source, scopes: absolute ? nil : [@binding.local_variables]).value]
        # Not breadth_first_search_all: older Prism versions lack it.
        nodes.each { nodes.concat(it.compact_child_nodes) }
        nodes.select do |n|
          next unless n.is_a?(Prism::BlockNode) || n.is_a?(Prism::LambdaNode)

          l = n.location
          starts(n).any? { place.(*it, l.end_line, l.end_column) == place.(*where) }
        end
      end

      def starts(node)
        own = [node.location.start_line, node.location.start_column]
        return [own] unless node.is_a?(Prism::LambdaNode)

        # Not only its own start: Ruby 4.0 counts a lambda from its parameters, or from after `->` without any.
        params = node.parameters
        [own, params.is_a?(Prism::BlockParametersNode) ? [params.location.start_line, params.location.start_column] : [own[0], own[1] + 2]]
      end

      def parameters(node)
        case node.parameters
        when nil then []
        when Prism::ItParametersNode
          @names += ["it"]
          ["it"]
        when Prism::BlockParametersNode
          list = node.parameters.parameters
          names = list ? [*list.requireds, *list.keywords] : []
          # Not ignored: `|n; k|` hides an outer k, whose value would be used in its place.
          reject(node.parameters) unless node.parameters.locals.empty?
          # Not the others: a default or a splat has no counterpart in Lean's `fun`.
          reject(node.parameters) if list && list.compact_child_nodes.size != names.size
          names.map { parameter(it) }
        else reject(node.parameters)
        end
      end

      def parameter(node)
        # Not without the type: in `Exists { |k: Int| k + 1 == 0 }`, Lean would take k for a natural number.
        return typed(node).then { |name, type| "(#{quote(name.to_s)} : #{type})" } unless node.is_a?(Prism::RequiredParameterNode)

        @names += [node.name.to_s]
        quote(node.name.to_s)
      end

      def body(node, level = 0) = term(single(node.body || reject(node)), level)

      def single(node)
        return node unless node.is_a?(Prism::StatementsNode)

        node.body.size == 1 ? node.body.first : reject(node)
      end

      def term(node, level)
        text, own = translate_node(node)
        own < level ? "(#{text})" : text
      end

      def translate_node(node)
        case node
        when Prism::ParenthesesNode then translate_node(single(node.body || reject(node)))
        when Prism::AndNode then infix(:and, node.left, node.right)
        when Prism::OrNode then infix(:or, node.left, node.right)
        when Prism::IfNode then conditional(node)
        when Prism::CallNode then call(node)
        when Prism::ItLocalVariableReadNode then ["it", ATOM]
        when Prism::LocalVariableReadNode then variable(node)
        when Prism::ConstantReadNode, Prism::ConstantPathNode then [node.slice.gsub("::", "."), ATOM]
        when Prism::ArrayNode then array(node)
        when Prism::IntegerNode then literal(node.value)
        when Prism::StringNode then literal(node.unescaped)
        # Not `none`: a variable of that name would take its place.
        when Prism::NilNode then ["Option.none", ATOM]
        when Prism::TrueNode then literal(true)
        when Prism::FalseNode then literal(false)
        else reject(node)
        end
      end

      def infix(name, left, right)
        # Not `2 - 5`: Lean takes numbers of no stated type for natural ones, where that is 0.
        return ["#{term(left, 65)} + -#{term(right, 76)}", 65] if name == :- && below_zero?(left, right)

        symbol, level, left_level, right_level = INFIX.fetch(name)
        ["#{term(left, left_level)} #{symbol} #{term(right, right_level)}", level]
      end

      def below_zero?(left, right)
        # Not the values alone: two equal conditionals are always both the larger one or both the smaller.
        return false if left.slice == right.slice

        least = integers(left)&.min
        most = integers(right)&.max if least
        most ? least < most : false
      end

      # The values that an expression of known integers can have, or nil for any other.
      def integers(node)
        case node
        when Prism::IntegerNode then [node.value]
        when Prism::ParenthesesNode then integers(single(node.body || reject(node)))
        when Prism::ElseNode then integers(single(node.statements || reject(node)))
        when Prism::IfNode
          # Not the condition's value: it may name the theorem's variables.
          branches = [single(node.statements || reject(node)), node.subsequent || reject(node)].map { integers(it) }
          branches.flatten.uniq if branches.all?
        when Prism::LocalVariableReadNode
          name = node.name.to_s
          value = @binding.local_variable_get(name) unless @bare_names || @names.include?(name)
          [value] if value.is_a?(Integer)
        when Prism::CallNode
          operands = [node.receiver, *node.arguments&.arguments].map { integers(it) } if %i[+ - * / % ** -@].include?(node.name)
          return unless operands&.all?

          # Not worked out: such a power takes all memory, and Lean does not evaluate one above 256 either.
          reject(node) if node.name == :** && operands.last.max > 10_000
          operands.first.product(*operands.drop(1)).map { calculate(node.name, *it) }.uniq
        end
      end

      def calculate(name, left, right = nil)
        # Not Ruby's ZeroDivisionError: Lean gives a value.
        return name == :/ ? 0 : left if right&.zero? && %i[/ %].include?(name)

        # Not Ruby's Rational: Lean rejects a negative exponent.
        name == :** && right.negative? ? 0 : left.public_send(name, *right)
      end

      def array(node)
        parts = node.elements.chunk_while { |a, b| !a.is_a?(Prism::SplatNode) && !b.is_a?(Prism::SplatNode) }.map do |chunk|
          splat = chunk.first
          next "[#{chunk.map { term(it, 0) }.join(", ")}]" unless splat.is_a?(Prism::SplatNode)

          term(splat.expression || reject(node), 66)
        end
        return [parts.first || "[]", ATOM] if node.elements.none?(Prism::SplatNode)

        # Not without the type: `[*s, *t]` of two strings would become the string `s ++ t`.
        ["(#{parts.join(" ++ ")} : List _)", ATOM]
      end

      def conditional(node)
        otherwise = node.subsequent || reject(node)
        otherwise = single(otherwise.statements || reject(node)) if otherwise.is_a?(Prism::ElseNode)
        condition = term(node.predicate, 1)
        branches = [term(single(node.statements || reject(node)), 1), term(otherwise, 0)]
        # Not always `if _ :`: only an index needs the condition, as the proof that it is in bounds.
        proof = "_ : " if branches.any? { it.include?("[") }
        ["if #{proof}#{condition} then #{branches.join(" else ")}", 0]
      end

      def call(node)
        args = node.arguments&.arguments || []
        # Not a bare name: Lean would take a typo as a new implicit variable of the theorem.
        return [quote(node.name.to_s), ATOM] if node.variable_call? && (@bare_names || @names.include?(node.name.to_s))

        reject(node) if node.safe_navigation? || node.variable_call?
        return infix(node.name, node.receiver, args.first) if INFIX.key?(node.name) && node.receiver && args.size == 1 && !node.block

        case node.name
        when :!, :-@ then unary(node, args)
        when :[] then args.size == 1 && !node.block ? ["#{receiver(node)}[#{term(args.first, 0)}]", ATOM] : reject(node)
        when NAME then apply(node, args)
        else reject(node)
        end
      end

      def unary(node, args)
        reject(node) if args.any? || node.block
        node.name == :! ? ["¬#{term(node.receiver, ATOM)}", 40] : ["-#{term(node.receiver, 76)}", 75]
      end

      def apply(node, args)
        head = if !node.receiver then quote(node.name.to_s)
               # Not `f.call`: `f.(x)` is Ruby's way to apply a function held in a variable.
               # Not without an argument: `n.call` would become `n`, though Lean may have a function `Nat.call`.
               elsif node.name == :call && (args.any? || node.block) then receiver(node)
               # Not for a keyword: after a dot, Lean reads it as a name.
               else "#{receiver(node)}.#{self.class.quote(node.name.to_s, keywords: [])}"
               end
        # Not a method on a value, such as `xs.map`: only Lean knows its type, and so its full name.
        named = node.receiver ? constant?(node.receiver) : !@names.include?(node.name.to_s)
        @functions << head if named
        args = args.map { term(it, ATOM) }
        args << function(node.block) if node.block
        [[head, *args].join(" "), args.empty? ? ATOM : APP]
      end

      # Not a keyword among the tactics, such as `show`, unless the theorem has a variable of that name.
      def quote(name) = self.class.quote(name, **({ keywords: [] } if @bare_names && !@names.include?(name)))

      def constant?(node) = node.is_a?(Prism::ConstantReadNode) || node.is_a?(Prism::ConstantPathNode)

      # Not `2.succ`: Lean reads the dot as a decimal point.
      def receiver(node) = term(node.receiver, ATOM).then { it.match?(/\A\d/) ? "(#{it})" : it }

      def function(node)
        reject(node) unless node.is_a?(Prism::BlockNode)

        saved = @names
        params = parameters(node)
        reject(node) if params.empty?
        "(fun #{params.join(" ")} => #{body(node)})"
      ensure
        @names = saved if saved
      end

      def variable(node)
        name = node.name.to_s
        # Not a Ruby value among the tactics: `simp [double]` names Lean's double.
        return [quote(name), ATOM] if @bare_names || @names.include?(name)

        # Not reachable for a variable the block itself sets: an assignment is rejected before it.
        literal(@binding.local_variable_get(name)) || reject(node)
      end

      def literal(value)
        case value
        when Integer then [value.to_s, value.negative? ? 75 : ATOM]
        when true, false then [value.to_s, ATOM]
        # Not raw line ends: Lean reads "\r\n" in its input as "\n", and `by` indents every line.
        when String then ["\"#{value.gsub(/[\\"\r\n]/, "\r" => "\\r", "\n" => "\\n", "\"" => "\\\"", "\\" => "\\\\")}\"", ATOM]
        end
      end

      def reject(node)
        raise ArgumentError, "cannot translate `#{node.slice}` to Lean (line #{node.location.start_line})"
      end
    end
  end
end
