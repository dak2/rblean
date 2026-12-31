import SteepSub.Judge

namespace SteepSub.Examples

/-- Integer < Numeric < Object, String < Object, and `IntBox < Box[Integer]`, `SubBox[T] < Box[T]`,
`Swap[A, B] < Pair[B, A]`, `IntSwap < Swap[Integer, String]`. -/
def anc : String → String → Option (List Arg) :=
  ancOf ([("IntBox", "Box", [.const "Integer"]), ("SubBox", "Box", [.param 0]),
    ("Swap", "Pair", [.param 1, .param 0]), ("IntSwap", "Swap", [.const "Integer", .const "String"]),
    ("Integer", "Numeric", [])] ++
    ["Numeric", "String", "Box", "Pair", "Cell", "Sink", "Array", "Hash", "NilClass", "Symbol"].map (·, "Object", []))

/-- `Box[out T]`, `Pair[out A, out B]`, `Sink[in T]`, and `Cell[T]`. -/
def var : String → Nat → Variance
  | "Box", _ | "SubBox", _ | "Pair", _ | "Swap", _ | "Array", _ | "Hash", _ => .co
  | "Sink", _ => .contra
  | _, _ => .inv

def nobnd (_ : Nat) : Option String := none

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
#guard isSub anc var nobnd (pos [num] [] none int) (pos [int] [] none num)
#guard !isSub anc var nobnd (pos [int] [] none int) (pos [num] [] none int)
-- Arity must match.
#guard !isSub anc var nobnd (pos [int] [] none int) (pos [] [] none int)
#guard isSub anc var nobnd (.union int str) obj
#guard isSub anc var nobnd (.inter int str) (.union int .bot)
#guard !isSub anc var nobnd (.union int str) int

-- Optional and rest params. Steep 2.1.0 accepts each rejected case below.
#guard isSub anc var nobnd (pos [] [int] none void) (pos [int] [] none void)
#guard !isSub anc var nobnd (pos [int] [] none void) (pos [] [int] none void)
#guard !isSub anc var nobnd (pos [int, int] [] (some int) void) (pos [int] [] none void)
#guard !isSub anc var nobnd (pos [] [] (some int) void) (pos [str] [] (some int) void)
#guard !isSub anc var nobnd (pos [int] [] (some int) void) (pos [] [] (some int) void)
#guard isSub anc var nobnd (pos [] [] (some num) void) (pos [int] [int] (some int) void)
#guard !isSub anc var nobnd (pos [] [int] none void) (pos [] [] (some int) void)

-- Keyword params. Steep 2.1.0 accepts `^() -> top` <: `^(**Integer) -> top`.
#guard isSub anc var nobnd (kw [] [("a", num)] none) (kw [("a", int)] [] none)
#guard !isSub anc var nobnd (kw [("a", int)] [] none) (kw [] [("a", int)] none)
#guard !isSub anc var nobnd (kw [] [] none) (kw [] [] (some int))
#guard isSub anc var nobnd (kw [] [("a", num)] (some num)) (kw [("a", int)] [] (some int))
#guard !isSub anc var nobnd (kw [] [("a", str)] (some num)) (kw [] [] (some int))
#guard !isSub anc var nobnd (kw [("a", int)] [] none) (kw [] [] (some int))

-- Blocks. Steep 2.1.0 accepts an optional block for a required one without comparing their types.
#guard isSub anc var nobnd (blk (some (true, takes int))) (blk (some (true, takes num)))
#guard !isSub anc var nobnd (blk (some (true, takes num))) (blk (some (true, takes int)))
#guard isSub anc var nobnd (blk (some (false, takes int))) (blk none)
#guard !isSub anc var nobnd (blk (some (true, takes int))) (blk (some (false, takes int)))
#guard !isSub anc var nobnd (blk none) (blk (some (true, takes int)))
#guard !isSub anc var nobnd (blk (some (false, takes num))) (blk (some (true, takes int)))

-- Type args follow each param's variance.
#guard isSub anc var nobnd (.name "Box" [int]) (.name "Box" [num])
#guard !isSub anc var nobnd (.name "Box" [num]) (.name "Box" [int])
#guard isSub anc var nobnd (.name "Sink" [num]) (.name "Sink" [int])
#guard !isSub anc var nobnd (.name "Sink" [int]) (.name "Sink" [num])
#guard !isSub anc var nobnd (.name "Cell" [int]) (.name "Cell" [num])
#guard isSub anc var nobnd (.name "Cell" [.union int str]) (.name "Cell" [.union str int])
#guard isSub anc var nobnd (.name "Cell" [int]) obj
#guard !isSub anc var nobnd obj (.name "Cell" [int])

-- Superclass args.
#guard isSub anc var nobnd (.name "IntBox" []) (.name "Box" [num])
#guard !isSub anc var nobnd (.name "IntBox" []) (.name "Box" [str])
#guard isSub anc var nobnd (.name "SubBox" [int]) (.name "Box" [num])
#guard !isSub anc var nobnd (.name "Box" [int]) (.name "SubBox" [int])
#guard isSub anc var nobnd (.name "IntSwap" []) (.name "Pair" [str, num])
#guard !isSub anc var nobnd (.name "IntSwap" []) (.name "Pair" [num, str])

-- Tuples. Each is also an `Array`.
#guard isSub anc var nobnd (.tuple [int, str]) (.tuple [num, str])
#guard !isSub anc var nobnd (.tuple [int, str]) (.tuple [int])
#guard isSub anc var nobnd (.tuple [int, str]) (.name "Array" [.union int str])
#guard !isSub anc var nobnd (.tuple [int, str]) (.name "Array" [int])
#guard !isSub anc var nobnd (.name "Array" [int]) (.tuple [int])

-- Records. Steep 2.2.1 accepts `{ ?a: Integer }` <: `{ a: Integer }`.
#guard isSub anc var nobnd (.record [("a", true, int)]) (.record [("a", false, num)])
#guard !isSub anc var nobnd (.record [("a", false, int)]) (.record [("a", true, int)])
#guard isSub anc var nobnd (.record [("a", false, int)]) (.record [("a", true, .union int (.atom .nil))])
#guard isSub anc var nobnd (.record []) (.record [("a", false, int)])
#guard !isSub anc var nobnd (.record [("a", true, int)]) (.record [])
#guard isSub anc var nobnd (.record [("a", true, int)]) (.name "Hash" [.name "Symbol" [], num])
#guard !isSub anc var nobnd (.record [("a", true, int)]) (.name "Hash" [str, int])

-- `nil`. Steep 2.2.1 rejects `nil <: Object`.
#guard isSub anc var nobnd (.atom .nil) obj
#guard !isSub anc var nobnd (.atom .nil) int

-- Method type params. Bounds are contravariant: Steep 2.1.0 compares them the other way.
def X : Ty := .var 0
def m (bounds : List (Option String)) (param ret : Ty) : Method := ⟨bounds, pos [param] [] none ret⟩
#guard isSubMethod anc var (m [none] X X) (m [some "Integer"] X X)
#guard !isSubMethod anc var (m [some "Integer"] X X) (m [none] X X)
#guard isSubMethod anc var (m [some "Numeric"] X X) (m [some "Integer"] X X)
#guard !isSubMethod anc var (m [some "Integer"] X X) (m [some "Numeric"] X X)
-- A param is a subtype of its bound, and nothing but itself and `bot` is a subtype of it.
#guard isSubMethod anc var (m [] num void) (m [some "Integer"] X void)
#guard !isSubMethod anc var (m [none] int void) (m [none] X void)
#guard !isSubMethod anc var (m [none] X X) (m [none] X int)

end SteepSub.Examples
