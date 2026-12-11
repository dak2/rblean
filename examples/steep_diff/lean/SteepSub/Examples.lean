import SteepSub.Proofs

namespace SteepSub.Examples

/-- Integer < Numeric < Object, String < Object. -/
def anc (x y : String) : Bool :=
  x == y || y == "Object" || (x == "Integer" && y == "Numeric")

/-- `Box[out T]`, `Sink[in T]`, and `Cell[T]`. -/
def var : String → Nat → Variance
  | "Box", _ => .co
  | "Sink", _ => .contra
  | _, _ => .inv

def int : Ty := .name "Integer" []
def num : Ty := .name "Numeric" []
def str : Ty := .name "String" []
def obj : Ty := .name "Object" []
def void : Ty := .top

/-- A proc with positional params only. -/
def pos (req opt : List Ty) (rest : Option Ty) (ret : Ty) : Ty := .proc req opt rest [] [] none none ret

/-- A proc with keyword params only. -/
def kw (kreq kopt : List (String × Ty)) (krest : Option Ty) : Ty := .proc [] [] none kreq kopt krest none void

/-- A proc with a block only: `required` or optional, of type `^(param) -> void`. -/
def blk (blk : Option (Bool × Ty)) : Ty := .proc [] [] none [] [] none blk void

def takes (param : Ty) : Ty := pos [param] [] none void

-- Params are contravariant: `^(Numeric) -> Integer` <: `^(Integer) -> Numeric`.
#guard isSub anc var (pos [num] [] none int) (pos [int] [] none num)
#guard !isSub anc var (pos [int] [] none int) (pos [num] [] none int)
-- Arity must match.
#guard !isSub anc var (pos [int] [] none int) (pos [] [] none int)
#guard isSub anc var (.union int str) obj
#guard isSub anc var (.inter int str) (.union int .bot)
#guard !isSub anc var (.union int str) int

-- Optional and rest params. Steep 2.1.0 accepts each rejected case below.
#guard isSub anc var (pos [] [int] none void) (pos [int] [] none void)
#guard !isSub anc var (pos [int] [] none void) (pos [] [int] none void)
#guard !isSub anc var (pos [int, int] [] (some int) void) (pos [int] [] none void)
#guard !isSub anc var (pos [] [] (some int) void) (pos [str] [] (some int) void)
#guard !isSub anc var (pos [int] [] (some int) void) (pos [] [] (some int) void)
#guard isSub anc var (pos [] [] (some num) void) (pos [int] [int] (some int) void)
#guard !isSub anc var (pos [] [int] none void) (pos [] [] (some int) void)

-- Keyword params. Steep 2.1.0 accepts `^() -> top` <: `^(**Integer) -> top`.
#guard isSub anc var (kw [] [("a", num)] none) (kw [("a", int)] [] none)
#guard !isSub anc var (kw [("a", int)] [] none) (kw [] [("a", int)] none)
#guard !isSub anc var (kw [] [] none) (kw [] [] (some int))
#guard isSub anc var (kw [] [("a", num)] (some num)) (kw [("a", int)] [] (some int))
#guard !isSub anc var (kw [] [("a", str)] (some num)) (kw [] [] (some int))
#guard !isSub anc var (kw [("a", int)] [] none) (kw [] [] (some int))

-- Blocks. Steep 2.1.0 accepts an optional block for a required one without comparing their types.
#guard isSub anc var (blk (some (true, takes int))) (blk (some (true, takes num)))
#guard !isSub anc var (blk (some (true, takes num))) (blk (some (true, takes int)))
#guard isSub anc var (blk (some (false, takes int))) (blk none)
#guard !isSub anc var (blk (some (true, takes int))) (blk (some (false, takes int)))
#guard !isSub anc var (blk none) (blk (some (true, takes int)))
#guard !isSub anc var (blk (some (false, takes num))) (blk (some (true, takes int)))

-- Type args follow each param's variance.
#guard isSub anc var (.name "Box" [int]) (.name "Box" [num])
#guard !isSub anc var (.name "Box" [num]) (.name "Box" [int])
#guard isSub anc var (.name "Sink" [num]) (.name "Sink" [int])
#guard !isSub anc var (.name "Sink" [int]) (.name "Sink" [num])
#guard !isSub anc var (.name "Cell" [int]) (.name "Cell" [num])
#guard isSub anc var (.name "Cell" [.union int str]) (.name "Cell" [.union str int])
#guard isSub anc var (.name "Cell" [int]) obj
#guard !isSub anc var obj (.name "Cell" [int])

end SteepSub.Examples
