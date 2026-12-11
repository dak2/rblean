# frozen_string_literal: true

require "rblean"
require_relative "steep_oracle"

# Not generic subclasses: SteepSub does not substitute args into a superclass.
GENERICS = { "Box" => %i[co], "Sink" => %i[contra], "Cell" => %i[inv], "Map" => %i[inv co] }.freeze
SIG = <<~RBS
  class Box[out T] end
  class Sink[in T] end
  class Cell[T] end
  class Map[K, out V] end
RBS
PARENTS = ([%w[Integer Numeric], %w[Numeric Object], %w[String Object], %w[Object BasicObject]] +
           GENERICS.keys.map { [it, "Object"] }).freeze
NAMES = %w[Integer Numeric String Object BasicObject].freeze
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

    case @rng.rand(depth.zero? ? 4 : 7)
    when 0 then [:top]
    when 1 then [:bot]
    when 2 then [:name, NAMES.sample(random: @rng)]
    when 3 then depth.zero? ? [:name, NAMES.sample(random: @rng)] : generic(depth)
    when 4 then [:union, type(depth - 1), type(depth - 1)]
    when 5 then [:inter, type(depth - 1), type(depth - 1)]
    else proc_type(depth)
    end
  end

  def proc_type(depth)
    list = -> { Array.new(@rng.rand(3)) { type(depth - 1) } }
    maybe = -> { @rng.rand(2).zero? ? nil : type(depth - 1) }
    kreq, kopt = KEYWORDS.sample(@rng.rand(4), random: @rng).map { [it, type(depth - 1)] }.partition { @rng.rand(2).zero? }
    [:proc, list.(), list.(), maybe.(), kreq, kopt, maybe.(), block(depth), type(depth - 1)]
  end

  def generic(depth)
    name, variances = GENERICS.to_a.sample(random: @rng)
    [:name, name, variances.map { type(depth - 1) }]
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
  when :top, :bot then t[0].to_s
  when :var then VARS[t[1]]
  when :name then t[2] ? "#{t[1]}[#{t[2].map { rbs(it) }.join(", ")}]" : t[1]
  when :union then "(#{rbs(t[1])} | #{rbs(t[2])})"
  when :inter then "(#{rbs(t[1])} & #{rbs(t[2])})"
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

def lean_value(ty, t)
  case t[0]
  when :top then ty::Top.new
  when :bot then ty::Bot.new
  when :var then ty::Var.new(t[1])
  when :name then ty::Name.new(t[1], (t[2] || []).map { lean_value(ty, it) })
  when :union then ty::Union.new(lean_value(ty, t[1]), lean_value(ty, t[2]))
  when :inter then ty::Inter.new(lean_value(ty, t[1]), lean_value(ty, t[2]))
  when :proc
    _, req, opt, rest, kreq, kopt, krest, blk, ret = t
    list = ->(xs) { xs.map { lean_value(ty, it) } }
    keywords = ->(ks) { ks.map { |k, x| [k.to_s, lean_value(ty, x)] } }
    ty::Proc.new(list.(req), list.(opt), rest && lean_value(ty, rest),
                 keywords.(kreq), keywords.(kopt), krest && lean_value(ty, krest),
                 blk && [blk[0], lean_value(ty, blk[1])], lean_value(ty, ret))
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
  else "Lean only"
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
methods = Array.new(count) { gen.method_pair }
oracle = SteepOracle.new(SIG)
steep = pairs.map { |a, b| oracle.sub?(rbs(a), rbs(b)) }
# Not one environment per pair: building one takes about a second.
interfaces = methods.each_with_index.flat_map do |(a, b), i|
  ["interface _S#{i} def m: #{method_type(a)} end", "interface _T#{i} def m: #{method_type(b)} end"]
end
oracle = SteepOracle.new(([SIG] + interfaces).join("\n"))
steep_methods = methods.each_index.map { |i| oracle.sub?("::_S#{i}", "::_T#{i}") }

lean, lean_methods = RbLean.start(project: File.join(__dir__, "lean"), timeout: 600) do |server|
  ty = server.bind("SteepSub.Ty", "import SteepSub")
  method = server.bind("SteepSub.Method", "import SteepSub")
  judge = server.bind("SteepSub.judge", "import SteepSub")
  judge_methods = server.bind("SteepSub.judgeMethods", "import SteepSub")
  variance = server.bind("SteepSub.Variance", "import SteepSub")
  classes = GENERICS.map { |name, vs| [name, vs.map { variance.const_get(it.capitalize).new }] }
  lean_method = ->((bounds, body)) { method.new(bounds, lean_value(ty, body)) }
  # Not one call per pair: each call costs about 0.1 s.
  [pairs.each_slice(500).flat_map do |slice|
    judge.(PARENTS, classes, slice.map { |a, b| [lean_value(ty, a), lean_value(ty, b)] })
  end,
   methods.each_slice(500).flat_map do |slice|
     judge_methods.(PARENTS, classes, slice.map { |a, b| [lean_method.(a), lean_method.(b)] })
   end]
end

puts "seed: #{seed}"
report("procs", pairs, steep, lean, method(:rbs)) { |a, b, s| s ? category(a, b) : "Lean only" }
report("methods", methods, steep_methods, lean_methods, method(:method_type), &method(:method_category))
