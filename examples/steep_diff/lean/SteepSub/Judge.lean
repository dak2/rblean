import SteepSub.Basic

namespace SteepSub

/-- Ancestry from direct superclass edges `(class, superclass)`, reflexive and transitive. -/
def ancOf (parents : List (String × String)) (x y : String) : Bool :=
  go (parents.length + 1) x
where
  go : Nat → String → Bool
    | 0, _ => false
    | n + 1, x => x == y || parents.any fun (c, p) => c == x && go n p

/-- Judge many pairs in one call: each bind call costs about 0.1 s. -/
def judge (parents : List (String × String)) (pairs : List (Ty × Ty)) : List Bool :=
  pairs.map fun (a, b) => isSub (ancOf parents) a b

end SteepSub
