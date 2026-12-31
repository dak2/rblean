# frozen_string_literal: true

require "rblean"
require_relative "steep_oracle"

GENERICS = { "Box" => %i[co], "Sink" => %i[contra], "Cell" => %i[inv], "Map" => %i[inv co],
             "SubBox" => %i[co], "SubSink" => %i[contra], "Rev" => %i[co inv],
             "Array" => %i[co], "Hash" => %i[co co] }.freeze
SIG = <<~RBS
  class Box[out T] end
  class Sink[in T] end
  class Cell[T] end
  class Map[K, out V] end
  class SubBox[out T] < Box[T] end
  class SubSink[in T] < Sink[T] end
  class Rev[out V, K] < Map[K, V] end
  class IntBox < SubBox[Integer] end
  class NumCell < Cell[Numeric] end
  class StrRev < Rev[Numeric, String] end
RBS
# Superclasses, each with its args: a param's index, or a class with no params.
PARENTS = {
  "Integer" => ["Numeric", []], "Numeric" => ["Object", []], "String" => ["Object", []], "Object" => ["BasicObject", []],
  "NilClass" => ["Object", []], "Symbol" => ["Object", []],
  "SubBox" => ["Box", [0]], "SubSink" => ["Sink", [0]], "Rev" => ["Map", [1, 0]],
  "IntBox" => ["SubBox", %w[Integer]], "NumCell" => ["Cell", %w[Numeric]], "StrRev" => ["Rev", %w[Numeric String]],
  **%w[Box Sink Cell Map Array Hash].to_h { [it, ["Object", []]] }
}.freeze
NAMES = %w[Integer Numeric String Object BasicObject IntBox NumCell StrRev].freeze
KEYWORDS = %i[a b c].freeze
VARS = %w[X Y].freeze

class Gen
  def initialize(rng)
    @rng = rng
    @vars = 0
  end

  def pair
    sup = proc_type(2)
    # Not only random pairs: they are rarely subtypes, so few would reach the params rules.
    sub = @rng.rand < 0.7 ? mutate(mutate(sup)) : type(2)
    [sub, sup]
  end

  # A tuple or a record, and a type close to it.
  def data_pair
    sub = @rng.rand(2).zero? ? tuple(2) : record(2)
    # Not only tuples with tuples: Steep has separate rules for each kind of super.
    sup = case @rng.rand(10)
          when 0..6 then mutate_data(mutate_data(sub))
          when 7 then generic(2, sub[0] == :tuple ? "Array" : "Hash")
          when 8 then type(2)
          else [:union, type(1), mutate_data(sub)]
          end
    [sub, sup]
  end

  # A class instance, and an ancestor with args close to those it passes.
  def class_pair
    sub = @rng.rand(3).zero? ? [:name, %w[IntBox NumCell StrRev].sample(random: @rng)] : generic(2)
    sup = sub
    @rng.rand(3).times { sup = superclass(sup) if PARENTS.key?(sup[1]) }
    [sub, @rng.rand(2).zero? ? sup : tweak(sup)]
  end

  def superclass((_, name, args))
    parent, passed = PARENTS.fetch(name)
    [:name, parent, *([passed.map { it.is_a?(Integer) ? args[it] : [:name, it] }] if passed.any?)]
  end

  # A method type `[bounds, body]`, with type params `[:var, i]` in `body`.
  def method_pair
    @vars = @rng.rand(1..VARS.size)
    bounds = Array.new(@vars) { bound }
    body = proc_type(2)
    sub = [bounds.map { @rng.rand < 0.5 ? bound : it }, mutate(mutate(body))]
    # Not only generic subs: a plain method that instantiates the params is the usual case.
    if @rng.rand < 0.2
      @vars = 0
      sub = [[], mutate(instantiate(body, bounds))]
    end
    @vars = 0
    [sub, [bounds, body]]
  end

  def bound = @rng.rand < 0.4 ? nil : NAMES.sample(random: @rng)

  def instantiate(t, bounds)
    case t
    in [:var, i] then [:name, bounds[i] || NAMES.sample(random: @rng)]
    in Array then t.map { instantiate(it, bounds) }
    else t
    end
  end

  def type(depth)
    return [:var, @rng.rand(@vars)] if @vars.positive? && @rng.rand < 0.3

    case @rng.rand(depth.zero? ? 5 : 10)
    when 0 then [:top]
    when 1 then [:bot]
    when 2 then [:name, NAMES.sample(random: @rng)]
    when 3 then depth.zero? ? [:name, NAMES.sample(random: @rng)] : generic(depth)
    when 4 then [:nil]
    when 5 then [:union, type(depth - 1), type(depth - 1)]
    when 6 then [:inter, type(depth - 1), type(depth - 1)]
    when 7 then tuple(depth)
    when 8 then record(depth)
    else proc_type(depth)
    end
  end

  def tuple(depth) = [:tuple, Array.new(@rng.rand(1..3)) { type(depth - 1) }]

  # Fields are `[key, required, type]`.
  def record(depth)
    [:record, KEYWORDS.sample(@rng.rand(1..3), random: @rng).map { [it, @rng.rand(2).zero?, type(depth - 1)] }]
  end

  def mutate_data((kind, items))
    items = items.map(&:dup)
    i = @rng.rand(items.size)
    case @rng.rand(5)
    when 0 then items.delete_at(i) if items.size > 1
    when 1
      if kind == :tuple then items.push(type(0))
      elsif (free = KEYWORDS - items.map(&:first)).any? then items.push([free.first, @rng.rand(2).zero?, type(0)])
      end
    when 2 then kind == :tuple ? items[i] = type(1) : items[i][2] = type(1)
    when 3 then items[i][1] = !items[i][1] if kind == :record
    end
    [kind, items]
  end

  def proc_type(depth)
    list = -> { Array.new(@rng.rand(3)) { type(depth - 1) } }
    maybe = -> { @rng.rand(2).zero? ? nil : type(depth - 1) }
    kreq, kopt = KEYWORDS.sample(@rng.rand(4), random: @rng).map { [it, type(depth - 1)] }.partition { @rng.rand(2).zero? }
    [:proc, list.(), list.(), maybe.(), kreq, kopt, maybe.(), block(depth), type(depth - 1)]
  end

  def generic(depth, name = GENERICS.keys.sample(random: @rng))
    [:name, name, GENERICS[name].map { type(depth - 1) }]
  end

  # Not a fresh random type: pairs that differ in one arg are the ones that reach the variance rules.
  def tweak(t)
    return t unless t[0] == :name && t[2]

    args = t[2].dup
    args[@rng.rand(args.size)] = [:name, NAMES.sample(random: @rng)]
    [:name, t[1], args]
  end

  # Not keywords or a block inside: a block's type is a plain function.
  def block(depth)
    return if depth.zero? || @rng.rand(2).zero?

    params = Array.new(@rng.rand(3)) { type(depth - 1) }
    [@rng.rand(2).zero?, [:proc, params, [], nil, [], [], nil, nil, type(depth - 1)]]
  end

  def mutate(t)
    return t unless t[0] == :proc

    _, req, opt, rest, kreq, kopt, krest, blk, ret = t
    req, opt, kreq, kopt = [req, opt, kreq, kopt].map(&:dup)
    case @rng.rand(17)
    when 0 then opt.unshift(req.pop) unless req.empty?
    when 1 then req.push(opt.shift) unless opt.empty?
    when 2 then rest = rest ? nil : (req + opt).last || [:name, "Integer"]
    when 3 then (req.empty? ? opt : req).pop
    when 4 then req.push(rest || [:name, "Integer"])
    when 5
      list = [req, opt].reject(&:empty?).sample(random: @rng)
      list[@rng.rand(list.size)] = [:name, NAMES.sample(random: @rng)] if list
    when 6 then kopt.push(kreq.shift) unless kreq.empty?
    when 7 then kreq.push(kopt.shift) unless kopt.empty?
    when 8 then krest = krest ? nil : (kreq + kopt).last&.last || [:name, "Integer"]
    when 9 then [kreq, kopt].reject(&:empty?).sample(random: @rng)&.pop
    when 10
      free = KEYWORDS - (kreq + kopt).map(&:first)
      [kreq, kopt].sample(random: @rng).push([free.first, krest || [:name, "Integer"]]) unless free.empty?
    when 11
      list = [kreq, kopt].reject(&:empty?).sample(random: @rng)
      if list
        i = @rng.rand(list.size)
        list[i] = [list[i][0], [:name, NAMES.sample(random: @rng)]]
      end
    when 12 then blk &&= [!blk[0], blk[1]]
    when 13 then blk = blk ? nil : block(1)
    when 14 then ret = tweak(ret)
    when 15
      list = [req, opt].reject(&:empty?).sample(random: @rng)
      if list
        i = @rng.rand(list.size)
        list[i] = tweak(list[i])
      end
    else
      # Not mutated as a whole proc: a block's type takes no keywords or block.
      blk &&= [blk[0], mutate(blk[1]).then { |_, req, opt, rest, *, ret| [:proc, req, opt, rest, [], [], nil, nil, ret] }]
    end
    [:proc, req, opt, rest, kreq, kopt, krest, blk, ret]
  end
end

def rbs(t)
  case t[0]
  when :top, :bot, :nil then t[0].to_s
  when :var then VARS[t[1]]
  when :name then t[2] ? "#{t[1]}[#{t[2].map { rbs(it) }.join(", ")}]" : t[1]
  when :union then "(#{rbs(t[1])} | #{rbs(t[2])})"
  when :inter then "(#{rbs(t[1])} & #{rbs(t[2])})"
  when :tuple then "[#{t[1].map { rbs(it) }.join(", ")}]"
  when :record then "{ #{t[1].map { |k, required, x| "#{"?" unless required}#{k}: #{rbs(x)}" }.join(", ")} }"
  when :proc
    "(^#{function(t)})"
  end
end

def method_type((bounds, body))
  params = bounds.each_with_index.map { |b, i| b ? "#{VARS[i]} < #{b}" : VARS[i] }
  "#{"[#{params.join(", ")}] " unless bounds.empty?}#{function(body)}"
end

def function(t)
  _, req, opt, rest, kreq, kopt, krest, blk, ret = t
  params = req.map { |x| rbs(x) } + opt.map { |x| "?#{rbs(x)}" } + (rest ? ["*#{rbs(rest)}"] : []) +
           kreq.map { |k, x| "#{k}: #{rbs(x)}" } + kopt.map { |k, x| "?#{k}: #{rbs(x)}" } +
           (krest ? ["**#{rbs(krest)}"] : [])
  block = blk && " #{"?" unless blk[0]}{ #{function(blk[1])} }"
  "(#{params.join(", ")})#{block} -> #{rbs(ret)}"
end

def lean_value(types, t)
  ty, atom = types
  case t[0]
  when :top then ty::Top.new
  when :bot then ty::Bot.new
  when :nil then ty::Atom.new(atom::Nil.new)
  when :var then ty::Var.new(t[1])
  when :name then ty::Name.new(t[1], (t[2] || []).map { lean_value(types, it) })
  when :tuple then ty::Tuple.new(t[1].map { lean_value(types, it) })
  when :record then ty::Record.new(t[1].map { |k, required, x| [k.to_s, [required, lean_value(types, x)]] })
  when :union then ty::Union.new(lean_value(types, t[1]), lean_value(types, t[2]))
  when :inter then ty::Inter.new(lean_value(types, t[1]), lean_value(types, t[2]))
  when :proc
    _, req, opt, rest, kreq, kopt, krest, blk, ret = t
    list = ->(xs) { xs.map { lean_value(types, it) } }
    keywords = ->(ks) { ks.map { |k, x| [k.to_s, lean_value(types, x)] } }
    ty::Proc.new(list.(req), list.(opt), rest && lean_value(types, rest),
                 keywords.(kreq), keywords.(kopt), krest && lean_value(types, krest),
                 blk && [blk[0], lean_value(types, blk[1])], lean_value(types, ret))
  end
end

def lean_parents(arg)
  PARENTS.map do |name, (parent, args)|
    [name, [parent, args.map { it.is_a?(Integer) ? arg::Param.new(it) : arg::Const.new(it) }]]
  end
end

def category(sub, sup)
  return "nested" if sub[0] != :proc || sup[0] != :proc

  _, req, opt, rest, kreq, kopt, krest, blk = sub
  _, req2, opt2, rest2, kreq2, kopt2, krest2, blk2 = sup
  if req.size > req2.size then "A: sub requires more positional args than super"
  elsif rest && rest2 && (req2 + opt2).size > (req + opt).size then "B: super params past sub's list not checked against sub's rest"
  elsif krest2 && !krest then "C: super takes **rest, sub does not"
  elsif krest2 && ((kreq + kopt).map(&:first) - (kreq2 + kopt2).map(&:first)).any?
    "D: super's **rest is not checked against keywords only sub names"
  elsif blk && blk2 && !blk[0] && blk2[0] then "E: sub's optional block is not checked against super's required one"
  else "nested"
  end
end

def data_category(sub, sup, steep)
  return "M (Lean only): nil is rejected as its class or an ancestor" unless steep
  return "nested" if sub[0] != :record || sup[0] != :record

  required = sup[1].select { |_, required, _| required }.map(&:first)
  if sub[1].any? { |k, r, _| !r && required.include?(k) } then "L: sub's optional key is accepted for super's required one"
  else "nested"
  end
end

def method_category((bounds, body), (bounds2, body2), steep)
  params = bounds.zip(bounds2)
  flipped = params.any? { |b, b2| b && b2 && b != b2 }
  if steep == :raised then "K: Steep raises UnsatisfiedInvariantError"
  elsif steep
    if flipped then "F: bounds are compared the wrong way: sub's narrower bound is accepted"
    elsif params.any? { |b, b2| b && !b2 } then "G: sub's bound is accepted when super's param has none"
    elsif (c = category(body, body2)) != "nested" then c
    else "H: type params match any type"
    end
  elsif bounds.empty? then "I (Lean only): a plain sub is rejected when the check relates super's type params"
  elsif params.any? { |b, b2| !b && b2 } then "J (Lean only): sub's unbounded param is rejected against super's bounded one"
  elsif flipped then "F (Lean only): sub's wider bound is rejected"
  else data_category(body, body2, steep)
  end
end

def report(title, pairs, steep, lean, show, &category)
  mismatches = pairs.zip(steep, lean).reject { |_, s, l| s == l }
  puts "#{title}: #{pairs.size}, both subtypes: #{steep.zip(lean).count { |s, l| s == true && l }}, mismatches: #{mismatches.size}"
  mismatches.group_by { |(a, b), s, _| category.(a, b, s) }.sort.each do |name, ms|
    puts "#{name}: #{ms.size}"
    ms.map(&:first).min_by(3) { |a, b| show.(a).size + show.(b).size }.each { |a, b| puts "  #{show.(a)} <: #{show.(b)}" }
  end
end

seed = Integer(ARGV[0] || 1)
count = Integer(ARGV[1] || 2000)
gen = Gen.new(Random.new(seed))
pairs = Array.new(count) { gen.pair }
data = Array.new(count) { gen.data_pair }
classes = Array.new(count) { gen.class_pair }
methods = Array.new(count) { gen.method_pair }
oracle = SteepOracle.new(SIG)
steep, steep_data, steep_classes = [pairs, data, classes].map { |ps| ps.map { |a, b| oracle.sub?(rbs(a), rbs(b)) } }
# Not one environment per pair: building one takes about a second.
interfaces = methods.each_with_index.flat_map do |(a, b), i|
  ["interface _S#{i} def m: #{method_type(a)} end", "interface _T#{i} def m: #{method_type(b)} end"]
end
oracle = SteepOracle.new(([SIG] + interfaces).join("\n"))
steep_methods = methods.each_index.map { |i| oracle.sub?("::_S#{i}", "::_T#{i}") }

lean, lean_data, lean_classes, lean_methods = RbLean.start(project: File.join(__dir__, "lean"), timeout: 600) do |server|
  types = %w[Ty Atom].map { server.bind("SteepSub.#{it}", "import SteepSub") }
  method = server.bind("SteepSub.Method", "import SteepSub")
  judge = server.bind("SteepSub.judge", "import SteepSub")
  judge_methods = server.bind("SteepSub.judgeMethods", "import SteepSub")
  variance = server.bind("SteepSub.Variance", "import SteepSub")
  variances = GENERICS.map { |name, vs| [name, vs.map { variance.const_get(it.capitalize).new }] }
  parents = lean_parents(server.bind("SteepSub.Arg", "import SteepSub"))
  lean_method = ->((bounds, body)) { method.new(bounds, lean_value(types, body)) }
  # Not one call per pair: each call costs about 0.1 s.
  [*[pairs, data, classes].map do |ps|
    ps.each_slice(500).flat_map do |slice|
      judge.(parents, variances, slice.map { |a, b| [lean_value(types, a), lean_value(types, b)] })
    end
  end,
   methods.each_slice(500).flat_map do |slice|
     judge_methods.(parents, variances, slice.map { |a, b| [lean_method.(a), lean_method.(b)] })
   end]
end

puts "seed: #{seed}"
report("procs", pairs, steep, lean, method(:rbs)) { |a, b, s| s ? category(a, b) : data_category(a, b, s) }
report("tuples and records", data, steep_data, lean_data, method(:rbs), &method(:data_category))
report("classes", classes, steep_classes, lean_classes, method(:rbs), &method(:data_category))
report("methods", methods, steep_methods, lean_methods, method(:method_type), &method(:method_category))
