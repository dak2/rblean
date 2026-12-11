# Steep differential test

Compares Steep's subtyping with `SteepSub.isSub`, a checker proven in Lean, on random RBS proc types.

`lean/` (SteepSub) models top, bot, class instances with type args, union, intersection, and procs with required, optional, and rest params, positional and keyword, and an optional or required block. Type args follow each param's variance (`out`, `in`, or invariant), and proc params are contravariant, the return covariant.

- `Sub`: declarative rules, including `refl` and `trans`.
- `isSub`: trans-free checker. `isSub_iff_Sub`, `isSub_refl`, `isSub_trans` are proven without `sorry`.
- `judge`: runs `isSub` on many pairs in one call.

`diff.rb` generates pairs, asks Steep (`Steep::Subtyping::Check`, in `steep_oracle.rb`) and Lean (`RbLean.bind` on `SteepSub.judge`), and groups the mismatches.

```
(cd examples/steep_diff/lean && lake build)
bundle exec ruby -Ilib examples/steep_diff/diff.rb [seed] [count]
```

With Steep 2.1.0, every mismatch is a pair Steep accepts and SteepSub rejects:

- A: the sub proc requires more positional args than the super proc allows, e.g. `^(Integer) -> top <: ^(?Integer) -> top`.
- B: both have a rest param, and super params past the sub's list are not checked against the sub's rest, e.g. `^(*bot) -> top <: ^(Integer, *bot) -> top`.
- C: the super proc takes `**rest` and the sub proc does not, e.g. `^() -> top <: ^(**Integer) -> top`.
- D: the super proc's `**rest` is not checked against keywords only the sub proc names, e.g. `^(?a: Integer, **top) -> top <: ^(**top) -> top`.
- E: the sub proc's optional block is not checked against the super proc's required block, e.g. `^() ?{ (Integer) -> top } -> top <: ^() { (String) -> top } -> top`.

C and D come from [`match_params`](https://github.com/soutaro/steep/blob/v2.1.0/lib/steep/subtyping/check.rb#L1085-L1087), which compares `**rest` only when both procs have one.
E comes from [`expand_block_given`](https://github.com/soutaro/steep/blob/v2.1.0/lib/steep/subtyping/check.rb#L905-L906), which accepts an optional sub block without comparing the block types.

Steep agrees on type args: `Box[out T]`, `Sink[in T]`, `Cell[T]` and `Map[K, out V]` cause no mismatch.

Mismatches grouped as nested are one of these inside a param, keyword, block or return type.
