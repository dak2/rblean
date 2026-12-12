# Steep differential test

Compares Steep's subtyping with `SteepSub.isSub`, a checker proven in Lean, on random RBS proc types and generic method types.

`lean/` (SteepSub) models top, bot, class instances with type args, union, intersection, and procs with required, optional, and rest params, positional and keyword, and an optional or required block. Type args follow each param's variance (`out`, `in`, or invariant), and proc params are contravariant, the return covariant.

- `Sub`: declarative rules, including `refl` and `trans`.
- `isSub`: trans-free checker. `isSub_iff_Sub`, `isSub_refl`, `isSub_trans` are proven without `sorry`.
- `isSubMethod`: compares method types with bounded type params (`[X < Integer] (X) -> X`) as F-sub does: bounds are contravariant, and the bodies are compared under the super method's bounds. `isSubMethod_iff_SubMethod`, `isSubMethod_refl`, `isSubMethod_trans` are proven without `sorry`.
- `judge`, `judgeMethods`: run `isSub`, `isSubMethod` on many pairs in one call.

`diff.rb` generates pairs, method types as interface methods (`interface _S0 def m: ... end`), asks Steep (`Steep::Subtyping::Check`, in `steep_oracle.rb`) and Lean (`RbLean.bind` on `SteepSub.judge`), and groups the mismatches.

```
(cd examples/steep_diff/lean && lake build)
bundle exec ruby -Ilib examples/steep_diff/diff.rb [seed] [count]
```

With Steep 2.1.0, every proc mismatch is a pair Steep accepts and SteepSub rejects:

- A: the sub proc requires more positional args than the super proc allows, e.g. `^(Integer) -> top <: ^(?Integer) -> top`.
- B: both have a rest param, and super params past the sub's list are not checked against the sub's rest, e.g. `^(*bot) -> top <: ^(Integer, *bot) -> top`.
- C: the super proc takes `**rest` and the sub proc does not, e.g. `^() -> top <: ^(**Integer) -> top`.
- D: the super proc's `**rest` is not checked against keywords only the sub proc names, e.g. `^(?a: Integer, **top) -> top <: ^(**top) -> top`.
- E: the sub proc's optional block is not checked against the super proc's required block, e.g. `^() ?{ (Integer) -> top } -> top <: ^() { (String) -> top } -> top`.

C and D come from [`match_params`](https://github.com/soutaro/steep/blob/v2.1.0/lib/steep/subtyping/check.rb#L1085-L1087), which compares `**rest` only when both procs have one.
E comes from [`expand_block_given`](https://github.com/soutaro/steep/blob/v2.1.0/lib/steep/subtyping/check.rb#L905-L906), which accepts an optional sub block without comparing the block types.

Steep agrees on type args: `Box[out T]`, `Sink[in T]`, `Cell[T]` and `Map[K, out V]` cause no mismatch.

Method types also hit A–E in their bodies, and these, all in [`check_generic_method_type`](https://github.com/soutaro/steep/blob/v2.1.0/lib/steep/subtyping/check.rb#L719-L840):

- F: bounds are compared the wrong way: `[X < Integer] (X) -> void <: [X < Numeric] (X) -> void` is accepted, and the sound reverse rejected ([L812-L814](https://github.com/soutaro/steep/blob/v2.1.0/lib/steep/subtyping/check.rb#L812-L814)).
- G: a sub bound is accepted when the super param has none: `[X < Integer] (X) -> X <: [X] (X) -> X` ([L815-L816](https://github.com/soutaro/steep/blob/v2.1.0/lib/steep/subtyping/check.rb#L815-L816)).
- H: type params match any type: `[X] (String) -> void <: [X] (X) -> void`. They are unknowns ([L795](https://github.com/soutaro/steep/blob/v2.1.0/lib/steep/subtyping/check.rb#L795)) whose constraints are never solved.
- I (rejected, but sound): a plain sub that relies on a super bound: `(Integer) -> void <: [X < Integer] (X) -> void` ([L782](https://github.com/soutaro/steep/blob/v2.1.0/lib/steep/subtyping/check.rb#L782)).
- J (rejected, but sound): an unbounded sub param against a bounded one: `[X] (X) -> void <: [X < Integer] (X) -> void` ([L817-L820](https://github.com/soutaro/steep/blob/v2.1.0/lib/steep/subtyping/check.rb#L817-L820) always fails).
- K: Steep raises `UnsatisfiedInvariantError` ([constraints.rb L135](https://github.com/soutaro/steep/blob/v2.1.0/lib/steep/subtyping/constraints.rb#L135)) on a few pairs with unbounded params, instead of answering.

Mismatches grouped as nested are one of these inside a param, keyword, block or return type.
