# Steep differential test

Compares Steep's subtyping with `SteepSub.isSub`, a checker proven in Lean, on random RBS proc types, tuples, records, class instances and generic method types.

`lean/` (SteepSub) models top, bot, `nil`, class instances with type args, tuples, records with required and optional keys, union, intersection, and procs with required, optional, and rest params, positional and keyword, and an optional or required block. Type args follow each param's variance (`out`, `in`, or invariant), also through superclasses (`class Rev[out V, K] < Map[K, V]`). A superclass arg is a param or a class without params. Proc params are contravariant, the return covariant. A tuple is also an `Array`, and a record a `Hash`. A missing key reads as `nil`, so a record that may lack a key fits one that requires it only if the key's type allows `nil`.

- `Sub`: declarative rules, including `refl` and `trans`.
- `isSub`: trans-free checker. `isSub_iff_Sub`, `isSub_refl`, `isSub_trans` are proven without `sorry`, for class tables that satisfy `Wf`, which RBS's variance check and single inheritance give.
- `isSubMethod`: compares method types with bounded type params (`[X < Integer] (X) -> X`) as F-sub does: bounds are contravariant, and the bodies are compared under the super method's bounds. `isSubMethod_iff_SubMethod`, `isSubMethod_refl`, `isSubMethod_trans` are proven without `sorry`.
- `judge`, `judgeMethods`: run `isSub`, `isSubMethod` on many pairs in one call.

`diff.rb` generates pairs, method types as interface methods (`interface _S0 def m: ... end`), asks Steep (`Steep::Subtyping::Check`, in `steep_oracle.rb`) and Lean (`RbLean.bind` on `SteepSub.judge`), and groups the mismatches.

```
(cd examples/steep_diff/lean && lake build)
bundle exec ruby -Ilib examples/steep_diff/diff.rb [seed] [count]
```

With Steep 2.2.1, these proc pairs are accepted by Steep and rejected by SteepSub:

- A: the sub proc requires more positional args than the super proc allows, e.g. `^(Integer) -> top <: ^(?Integer) -> top`.
- B: both have a rest param, and super params past the sub's list are not checked against the sub's rest, e.g. `^(*bot) -> top <: ^(Integer, *bot) -> top`.
- C: the super proc takes `**rest` and the sub proc does not, e.g. `^() -> top <: ^(**Integer) -> top`.
- D: the super proc's `**rest` is not checked against keywords only the sub proc names, e.g. `^(?a: Integer, **top) -> top <: ^(**top) -> top`.
- E: the sub proc's optional block is not checked against the super proc's required block, e.g. `^() ?{ (Integer) -> top } -> top <: ^() { (String) -> top } -> top`.

C and D come from [`match_params`](https://github.com/soutaro/steep/blob/v2.2.1/lib/steep/subtyping/check.rb#L1149-L1151), which compares `**rest` only when both procs have one.
E comes from [`expand_block_given`](https://github.com/soutaro/steep/blob/v2.2.1/lib/steep/subtyping/check.rb#L969-L970), which accepts an optional sub block without comparing the block types.

Steep agrees on type args: `Box[out T]`, `Sink[in T]`, `Cell[T]`, `Map[K, out V]` and their subclasses cause no mismatch of their own.

Tuples, and tuples and records as `Array` and `Hash`, cause no mismatch of their own. Records and `nil` cause these:

- L: the sub record's optional key is accepted for the super record's required one, e.g. `{ ?a: Integer } <: { a: Integer }`. Only the key's types are compared ([L614-L616](https://github.com/soutaro/steep/blob/v2.2.1/lib/steep/subtyping/check.rb#L614-L616)), so `{}` passes as `{ a: Integer }`, and `h[:a] + 1` raises `NoMethodError`.
- M (rejected, but sound): `nil` against its classes: `nil <: NilClass`, `nil <: Object`. Only `NilClass <: nil` has a rule ([L667-L669](https://github.com/soutaro/steep/blob/v2.2.1/lib/steep/subtyping/check.rb#L667-L669)).

Method types also hit A–E in their bodies, and these, all in [`check_generic_method_type`](https://github.com/soutaro/steep/blob/v2.2.1/lib/steep/subtyping/check.rb#L783-L904):

- F: bounds are compared the wrong way: `[X < Integer] (X) -> void <: [X < Numeric] (X) -> void` is accepted, and the sound reverse rejected ([L876-L878](https://github.com/soutaro/steep/blob/v2.2.1/lib/steep/subtyping/check.rb#L876-L878)).
- G: a sub bound is accepted when the super param has none: `[X < Integer] (X) -> X <: [X] (X) -> X` ([L879-L880](https://github.com/soutaro/steep/blob/v2.2.1/lib/steep/subtyping/check.rb#L879-L880)).
- H: type params match any type: `[X] (String) -> void <: [X] (X) -> void`. They are unknowns ([L859](https://github.com/soutaro/steep/blob/v2.2.1/lib/steep/subtyping/check.rb#L859)) whose constraints are never solved.
- I (rejected, but sound): a plain sub that relies on a super bound: `(Integer) -> void <: [X < Integer] (X) -> void` ([L846](https://github.com/soutaro/steep/blob/v2.2.1/lib/steep/subtyping/check.rb#L846)).
- J (rejected, but sound): an unbounded sub param against a bounded one: `[X] (X) -> void <: [X < Integer] (X) -> void` ([L881-L884](https://github.com/soutaro/steep/blob/v2.2.1/lib/steep/subtyping/check.rb#L881-L884) always fails).
- K: Steep raises `UnsatisfiedInvariantError` ([constraints.rb L135](https://github.com/soutaro/steep/blob/v2.2.1/lib/steep/subtyping/constraints.rb#L135)) on a few pairs with unbounded params, instead of answering.

Mismatches grouped as nested are one of these inside another type.
