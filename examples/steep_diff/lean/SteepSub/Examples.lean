import SteepSub.Proofs

namespace SteepSub.Examples

/-- Integer < Numeric < Object, String < Object. -/
def anc (x y : String) : Bool :=
  x == y || y == "Object" || (x == "Integer" && y == "Numeric")

def int : Ty := .name "Integer"
def num : Ty := .name "Numeric"
def str : Ty := .name "String"
def void : Ty := .top

/-- A proc with positional params only. -/
def pos (req opt : List Ty) (rest : Option Ty) (ret : Ty) : Ty := .proc req opt rest [] [] none ret

/-- A proc with keyword params only. -/
def kw (kreq kopt : List (String × Ty)) (krest : Option Ty) : Ty := .proc [] [] none kreq kopt krest void

-- Params are contravariant: `^(Numeric) -> Integer` <: `^(Integer) -> Numeric`.
#guard isSub anc (pos [num] [] none int) (pos [int] [] none num)
#guard !isSub anc (pos [int] [] none int) (pos [num] [] none int)
-- Arity must match.
#guard !isSub anc (pos [int] [] none int) (pos [] [] none int)
#guard isSub anc (.union int str) (.name "Object")
#guard isSub anc (.inter int str) (.union int .bot)
#guard !isSub anc (.union int str) int

-- Optional and rest params. Steep 2.1.0 accepts each rejected case below.
#guard isSub anc (pos [] [int] none void) (pos [int] [] none void)
#guard !isSub anc (pos [int] [] none void) (pos [] [int] none void)
#guard !isSub anc (pos [int, int] [] (some int) void) (pos [int] [] none void)
#guard !isSub anc (pos [] [] (some int) void) (pos [str] [] (some int) void)
#guard !isSub anc (pos [int] [] (some int) void) (pos [] [] (some int) void)
#guard isSub anc (pos [] [] (some num) void) (pos [int] [int] (some int) void)
#guard !isSub anc (pos [] [int] none void) (pos [] [] (some int) void)

-- Keyword params. Steep 2.1.0 accepts `^() -> top` <: `^(**Integer) -> top`.
#guard isSub anc (kw [] [("a", num)] none) (kw [("a", int)] [] none)
#guard !isSub anc (kw [("a", int)] [] none) (kw [] [("a", int)] none)
#guard !isSub anc (kw [] [] none) (kw [] [] (some int))
#guard isSub anc (kw [] [("a", num)] (some num)) (kw [("a", int)] [] (some int))
#guard !isSub anc (kw [] [("a", str)] (some num)) (kw [] [] (some int))
#guard !isSub anc (kw [("a", int)] [] none) (kw [] [] (some int))

end SteepSub.Examples
