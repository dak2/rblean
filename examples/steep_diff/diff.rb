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

class Gen
  def initialize(rng) = @rng = rng

  def pair
    sup = proc_type(2)
    # Not only random pairs: they are rarely subtypes, so few would reach the params rules.
    sub = @rng.rand < 0.7 ? mutate(mutate(sup)) : type(2)
    [sub, sup]
  end

  def type(depth)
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
  when :name then t[2] ? "#{t[1]}[#{t[2].map { rbs(it) }.join(", ")}]" : t[1]
  when :union then "(#{rbs(t[1])} | #{rbs(t[2])})"
  when :inter then "(#{rbs(t[1])} & #{rbs(t[2])})"
  when :proc
    "(^#{function(t)})"
  end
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

seed = Integer(ARGV[0] || 1)
count = Integer(ARGV[1] || 2000)
gen = Gen.new(Random.new(seed))
pairs = Array.new(count) { gen.pair }
oracle = SteepOracle.new(SIG)
steep = pairs.map { |a, b| oracle.sub?(rbs(a), rbs(b)) }

lean = RbLean.start(project: File.join(__dir__, "lean"), timeout: 600) do |server|
  ty = server.bind("SteepSub.Ty", "import SteepSub")
  judge = server.bind("SteepSub.judge", "import SteepSub")
  variance = server.bind("SteepSub.Variance", "import SteepSub")
  classes = GENERICS.map { |name, vs| [name, vs.map { variance.const_get(it.capitalize).new }] }
  # Not one call per pair: each call costs about 0.1 s.
  pairs.each_slice(500).flat_map do |slice|
    judge.(PARENTS, classes, slice.map { |a, b| [lean_value(ty, a), lean_value(ty, b)] })
  end
end

mismatches = pairs.zip(steep, lean).reject { |_, s, l| s == l }
puts "seed: #{seed}, pairs: #{count}, both subtypes: #{steep.zip(lean).count { |s, l| s && l }}, mismatches: #{mismatches.size}"
puts "Lean only: #{mismatches.count { |_, s, l| !s && l }}"
mismatches.group_by { |(a, b), s, _| s ? category(a, b) : "Lean only" }.sort.each do |name, ms|
  puts "#{name}: #{ms.size}"
  ms.map(&:first).min_by(3) { |a, b| rbs(a).size + rbs(b).size }.each { |a, b| puts "  #{rbs(a)} <: #{rbs(b)}" }
end
