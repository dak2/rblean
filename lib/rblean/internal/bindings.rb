# frozen_string_literal: true

module RbLean
  module Internal
    class Bindings
      NON_FINITE = { "NaN" => Float::NAN, "Infinity" => Float::INFINITY, "-Infinity" => -Float::INFINITY }.freeze
      private_constant :NON_FINITE

      attr_reader :derived

      # Not unused: holding the source keeps its entry in the server's WeakMap while these bindings live.
      def initialize(source)
        @source = source
        @types = {}
        @classes = {}
        @shapes = {}
        @derived = ""
      end

      def [](name) = @classes.fetch(name)

      def define(types)
        own, types = types.reject { |name, _| @types.key?(name) }.partition { |_, desc| desc["json"] }.map(&:to_h)
        failures = own.to_h { |name, _| [name, TermError.new("#{name} has its own ToJson and FromJson, so its values pass as JSON")] }
        # Not in any order: a type's instance needs those of the types in its fields first.
        order(types).each do |name|
          shapes = {}
          klass = build(name, types[name], shapes)
          # Not on the module alone: a value returned by a lambda holds only its constructor's class.
          shapes.each_key { |c| c.instance_variable_set(:@bindings, self) }
          # Not one deriving for all: a type Lean cannot derive is left out alone, and its JSON passes as is.
          derived = "#{@derived}\nderiving instance Lean.ToJson, Lean.FromJson for #{name}"
          with_default = types[name].fetch("fields", []).select { it.key?("default") }
          # Not asked in a call of its own: the one that checks the deriving reads the defaults too.
          values = yield derived, with_default.map { it["default"] }
          default(klass, with_default.zip(values).reject { _2.empty? }.to_h { |f, (j)| [key(f["name"]).to_sym, [j, f["type"]]] })
          @classes[name] = klass
          @shapes.merge!(shapes)
          @types[name] = types[name]
          @derived = derived
        rescue TermError => e
          failures[name] = e
        end
        failures
      end

      def encode(value, type)
        args = type["args"]
        case [type["const"], value]
        in ["List" | "Array" | "Vector", Array] | ["Std.HashSet", Set] unless type["json"] then value.map { |v| encode(v, args[0]) }
        in ["Option", _] then value.nil? ? nil : encode(value, args[0])
        in ["Subtype", _] unless type["json"] then encode(value, args[0])
        in ["Std.HashMap", Hash] unless type["json"] then value.map { |k, v| [encode(k, args[0]), encode(v, args[1])] }
        # Not `.ok` for an ExceptError: counterexample gives `.error e` to the block as one, and it may be passed back.
        in ["Except", ExceptError] unless type["json"] then { "error" => encode(value.value, args[0]) }
        in ["Except", _] unless type["json"] then { "ok" => encode(value, args[1]) }
        in ["Sum", [:inl | :inr => side, v]] unless type["json"] then { side.to_s => encode(v, args[side == :inl ? 0 : 1]) }
        in ["Sum", _] unless type["json"]
          raise ArgumentError, "#{value.inspect} is not [:inl, value] or [:inr, value]"
        # Not only the nested pairs Lean's ToJson writes: `(a, b, c)` is `(a, (b, c))` in Lean, so both are taken.
        in ["Prod", [a, *rest]] if rest.size > 1 && args[1]["const"] == "Prod"
          [encode(a, args[0]), encode(rest, args[1])]
        in ["Prod", [a, b]] then [encode(a, args[0]), encode(b, args[1])]
        # Not left to JSON.generate: it has no NaN or Infinity, and Lean's FromJson takes them as these strings.
        in ["Float", Float] unless value.finite? then value.to_s
        in [_, Data]
          raise ArgumentError, "#{value.inspect} is not bound on this source" unless @shapes.key?(value.class)

          encode_data(value, args)
        else value
        end
      end

      # Not raising for a counterexample's input: the block gets `.error e` as an ExceptError, which it can pass back.
      def decode(json, type, raising: true)
        name = type["const"]
        args = type["args"]
        return decode_bound(json, name, args, raising) if @types.key?(name)

        case name
        when "List", "Array", "Vector" then json.map { |j| decode(j, args[0], raising:) }
        when "Option" then json.nil? ? nil : decode(json, args[0], raising:)
        when "Subtype" then type["json"] ? json : decode(json, args[0], raising:)
        when "Std.HashMap" then type["json"] ? json : json.to_h { |k, v| [decode(k, args[0], raising:), decode(v, args[1], raising:)] }
        when "Std.HashSet" then type["json"] ? json : json.to_set { |j| decode(j, args[0], raising:) }
        when "Except" then type["json"] ? json : decode_except(json, args, raising)
        when "Sum"
          return json if type["json"]

          json.key?("inl") ? [:inl, decode(json["inl"], args[0], raising:)] : [:inr, decode(json["inr"], args[1], raising:)]
        when "Float" then NON_FINITE.fetch(json, json)
        when "Prod"
          rest = decode(json[1], args[1], raising:)
          [decode(json[0], args[0], raising:), *(args[1]["const"] == "Prod" ? rest : [rest])]
        else json
        end
      end

      private

      def decode_except(json, args, raising)
        return decode(json["ok"], args[1], raising:) if json.key?("ok")

        error = ExceptError.new(decode(json["error"], args[0], raising:))
        raising ? raise(error) : error
      end

      def build(name, desc, shapes)
        if desc.key?("fields")
          keys = desc["fields"].map { |f| key(f["name"]) }
          klass = Data.define(*keys.map(&:to_sym))
          # Not left anonymous: a value would print as `#<data >`, hiding which Lean constructor made it.
          klass.set_temporary_name(desc["ctor"])
          shapes[klass] = [nil, keys, desc["fields"].map { |f| f["type"] }]
          return klass
        end

        mod = Module.new
        # Not the later one in place of the earlier: Ruby would build the wrong constructor.
        same = desc["ctors"].map { it["name"] }.group_by { constant(it) }.values.find { it.size > 1 }
        raise TermError, "constructors #{same.join(" and ")} would be the same Ruby constant" if same

        desc["ctors"].each do |ctor|
          names = ctor["fields"].map { |f| f["name"] }
          # Not Lean's binder names when one is missing: the derived ToJson then writes the fields as an array.
          keys = names.all? ? names : (1..names.size).map { |i| "_#{i}" }
          klass = keys.empty? ? Data.define : Data.define(*keys.map(&:to_sym))
          klass.set_temporary_name("#{name}.#{ctor["name"]}")
          mod.const_set(constant(ctor["name"]), klass)
          shapes[klass] = [ctor["name"], names.all? ? keys : nil, ctor["fields"].map { |f| f["type"] }]
        end
        mod
      end

      # Not the kept JSON as is: decode passes strings and lists through, so every value would share them.
      def default(klass, defaults)
        return if defaults.empty?

        bindings = self
        klass.define_method(:initialize) do |**fields|
          super(**defaults.except(*fields.keys).transform_values { |json, type| bindings.decode(Marshal.load(Marshal.dump(json)), type) }, **fields)
        end
      end

      # Not the field name as is: the derived ToJson drops a trailing `?` from the key.
      def key(name) = name.sub(/\?+\z/, "")

      def constant(name)
        const = name[0].upcase + name[1..]
        raise TermError, "constructor #{name} cannot be a Ruby constant" unless const.match?(/\A[A-Z]\w*\z/)

        const
      end

      def order(types)
        seen = []
        sorted = []
        visit = lambda do |name|
          next if seen.include?(name) || !types.key?(name)

          seen << name
          deps(types[name]).each { |d| visit.(d) }
          sorted << name
        end
        types.each_key { |name| visit.(name) }
        sorted
      end

      def deps(desc)
        fields = desc["fields"] || desc["ctors"].flat_map { |c| c["fields"] }
        fields.flat_map { |f| consts(f["type"]) }
      end

      def consts(type) = type.key?("param") ? [] : [type["const"], *type["args"].flat_map { |t| consts(t) }]

      # Not resolved when the type is bound: its fields name its parameters, which only a use such as `Box Nat` fills.
      def instantiate(type, args)
        return args.fetch(type["param"]) if type.key?("param")

        type.merge("args" => type["args"].map { |t| instantiate(t, args) })
      end

      def encode_data(value, args)
        tag, keys, types = @shapes.fetch(value.class)
        fields = value.to_h.values.zip(types).map { |v, t| encode(v, instantiate(t, args)) }
        return keys.zip(fields).to_h unless tag
        return tag if fields.empty?
        return { tag => keys.zip(fields).to_h } if keys
        return { tag => fields.first } if fields.size == 1

        { tag => fields }
      end

      def decode_bound(json, name, args, raising)
        desc = @types[name]
        klass = @classes[name]
        if desc.key?("fields")
          raise Error, "expected an object for #{name}, got #{json.inspect}" unless json.is_a?(Hash)

          fields = desc["fields"].to_h { |f| [key(f["name"]).to_sym, decode(json[key(f["name"])], instantiate(f["type"], args), raising:)] }
          return klass.new(**fields)
        end

        tag, payload = json.is_a?(Hash) && json.size == 1 ? json.first : [json, nil]
        ctor = desc["ctors"].find { |c| c["name"] == tag }
        raise Error, "unexpected JSON for #{name}: #{json.inspect}" unless ctor

        fields = ctor["fields"]
        values = if fields.empty? then []
                 elsif fields.all? { |f| f["name"] } then payload.values_at(*fields.map { |f| f["name"] })
                 elsif fields.size == 1 then [payload]
                 else payload
                 end
        klass.const_get(constant(tag)).new(*values.zip(fields).map { |v, f| decode(v, instantiate(f["type"], args), raising:) })
      end
    end
  end
end
