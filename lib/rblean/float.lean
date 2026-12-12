namespace RbLeanFloat
open Lean

-- Not every trailing zero: one place stays so that `render` tells a whole float from an integer.
partial def trim : JsonNumber → JsonNumber
  | ⟨m, e⟩ => if e > 1 && m % 10 = 0 then trim ⟨m / 10, e - 1⟩ else ⟨m, e⟩

-- Not Lean's ToJson Float: it goes through toString, which keeps 6 digits.
def exact (x : Float) : JsonNumber :=
  let b := x.toBits.toNat
  let exp := (b >>> 52) % 2048
  let frac := b % 2 ^ 52
  let (m, e) : Nat × Int := if exp = 0 then (frac, -1074) else (frac + 2 ^ 52, (exp : Int) - 1075)
  let n : JsonNumber := if e ≥ 0 then ⟨m * 2 ^ e.toNat * 10, 1⟩ else ⟨m * 5 ^ e.natAbs, e.natAbs⟩
  let n := trim n
  if b >>> 63 = 1 then -n else n

-- Not Lean.Float.toJson for NaN and Infinity: Lean 4.25 has it at the root namespace.
instance : ToJson Float where
  toJson x := match JsonNumber.fromFloat? x with
    | .inl s => .str s
    | .inr _ => .num (exact x)

-- Not Json.compress: it prints a whole number such as 1.0 as `1`, which Ruby reads as an Integer.
partial def render : Json → String
  | .num ⟨m, 0⟩ => m.repr
  | .num ⟨m, e⟩ => s!"{m}e-{e}"
  | .arr a => "[" ++ ",".intercalate (a.map render).toList ++ "]"
  | .obj o => "{" ++ ",".intercalate (o.foldl (fun acc k v => acc ++ [Json.renderString k ++ ":" ++ render v]) []) ++ "}"
  | j => j.compress

end RbLeanFloat
