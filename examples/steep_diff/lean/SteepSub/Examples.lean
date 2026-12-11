import SteepSub.Proofs

namespace SteepSub.Examples

/-- Integer < Numeric < Object, String < Object. -/
def anc (x y : String) : Bool :=
  x == y || y == "Object" || (x == "Integer" && y == "Numeric")

def int : Ty := .name "Integer"
def num : Ty := .name "Numeric"
def str : Ty := .name "String"
def void : Ty := .top

-- Params are contravariant: `^(Numeric) -> Integer` <: `^(Integer) -> Numeric`.
#guard isSub anc (.proc [num] [] none int) (.proc [int] [] none num)
#guard !isSub anc (.proc [int] [] none int) (.proc [num] [] none int)
-- Arity must match.
#guard !isSub anc (.proc [int] [] none int) (.proc [] [] none int)
#guard isSub anc (.union int str) (.name "Object")
#guard isSub anc (.inter int str) (.union int .bot)
#guard !isSub anc (.union int str) int

-- Optional and rest params. Steep 2.1.0 accepts each rejected case below.
#guard isSub anc (.proc [] [int] none void) (.proc [int] [] none void)
#guard !isSub anc (.proc [int] [] none void) (.proc [] [int] none void)
#guard !isSub anc (.proc [int, int] [] (some int) void) (.proc [int] [] none void)
#guard !isSub anc (.proc [] [] (some int) void) (.proc [str] [] (some int) void)
#guard !isSub anc (.proc [int] [] (some int) void) (.proc [] [] (some int) void)
#guard isSub anc (.proc [] [] (some num) void) (.proc [int] [int] (some int) void)
#guard !isSub anc (.proc [] [int] none void) (.proc [] [] (some int) void)

end SteepSub.Examples
