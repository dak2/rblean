# frozen_string_literal: true

require "rblean"
require_relative "steep_oracle"

PARENTS = [%w[Integer Numeric], %w[Numeric Object], %w[String Object], %w[Object BasicObject]].freeze
NAMES = PARENTS.flatten.uniq.freeze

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
    when 2, 3 then [:name, NAMES.sample(random: @rng)]
    when 4 then [:union, type(depth - 1), type(depth - 1)]
    when 5 then [:inter, type(depth - 1), type(depth - 1)]
    else proc_type(depth)
    end
  end

  def proc_type(depth)
    list = -> { Array.new(@rng.rand(3)) { type(depth - 1) } }
    [:proc, list.(), list.(), @rng.rand(2).zero? ? nil : type(depth - 1), type(depth - 1)]
  end

  def mutate(t)
    return t unless t[0] == :proc

    _, req, opt, rest, ret = t
    req = req.dup
    opt = opt.dup
    case @rng.rand(6)
    when 0 then opt.unshift(req.pop) unless req.empty?
    when 1 then req.push(opt.shift) unless opt.empty?
    when 2 then rest = rest ? nil : (req + opt).last || [:name, "Integer"]
    when 3 then (req.empty? ? opt : req).pop
    when 4 then req.push(rest || [:name, "Integer"])
    else
      list = [req, opt].reject(&:empty?).sample(random: @rng)
      list[@rng.rand(list.size)] = [:name, NAMES.sample(random: @rng)] if list
    end
    [:proc, req, opt, rest, ret]
  end
end

def rbs(t)
  case t[0]
  when :top, :bot then t[0].to_s
  when :name then t[1]
  when :union then "(#{rbs(t[1])} | #{rbs(t[2])})"
  when :inter then "(#{rbs(t[1])} & #{rbs(t[2])})"
  when :proc
    _, req, opt, rest, ret = t
    params = req.map { |x| rbs(x) } + opt.map { |x| "?#{rbs(x)}" } + (rest ? ["*#{rbs(rest)}"] : [])
    "(^(#{params.join(", ")}) -> #{rbs(ret)})"
  end
end

def lean_value(ty, t)
  case t[0]
  when :top then ty::Top.new
  when :bot then ty::Bot.new
  when :name then ty::Name.new(t[1])
  when :union then ty::Union.new(lean_value(ty, t[1]), lean_value(ty, t[2]))
  when :inter then ty::Inter.new(lean_value(ty, t[1]), lean_value(ty, t[2]))
  when :proc
    _, req, opt, rest, ret = t
    ty::Proc.new(req.map { |x| lean_value(ty, x) }, opt.map { |x| lean_value(ty, x) },
                 rest && lean_value(ty, rest), lean_value(ty, ret))
  end
end

def category(sub, sup)
  _, req, opt, rest, = sub
  _, req2, opt2, rest2, = sup
  return "nested" if sub[0] != :proc || sup[0] != :proc

  if req.size > req2.size then "A: sub requires more positional args than super"
  elsif rest && rest2 && (req2 + opt2).size > (req + opt).size then "B: super params past sub's list not checked against sub's rest"
  else "nested"
  end
end

seed = Integer(ARGV[0] || 1)
count = Integer(ARGV[1] || 2000)
gen = Gen.new(Random.new(seed))
pairs = Array.new(count) { gen.pair }
oracle = SteepOracle.new
steep = pairs.map { |a, b| oracle.sub?(rbs(a), rbs(b)) }

lean = RbLean.start(project: File.join(__dir__, "lean"), timeout: 600) do |server|
  ty = server.bind("SteepSub.Ty", "import SteepSub")
  judge = server.bind("SteepSub.judge", "import SteepSub")
  # Not one call per pair: each call costs about 0.1 s.
  pairs.each_slice(500).flat_map do |slice|
    judge.(PARENTS, slice.map { |a, b| [lean_value(ty, a), lean_value(ty, b)] })
  end
end

mismatches = pairs.zip(steep, lean).reject { |_, s, l| s == l }
puts "seed: #{seed}, pairs: #{count}, both subtypes: #{steep.zip(lean).count { |s, l| s && l }}, mismatches: #{mismatches.size}"
puts "Lean only: #{mismatches.count { |_, s, l| !s && l }}"
mismatches.group_by { |(a, b), s, _| s ? category(a, b) : "Lean only" }.sort.each do |name, ms|
  puts "#{name}: #{ms.size}"
  ms.map(&:first).min_by(3) { |a, b| rbs(a).size + rbs(b).size }.each { |a, b| puts "  #{rbs(a)} <: #{rbs(b)}" }
end
