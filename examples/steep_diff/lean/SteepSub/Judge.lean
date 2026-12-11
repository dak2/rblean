import SteepSub.Method

namespace SteepSub

/-- Ancestry from direct superclass edges `(class, superclass)`, reflexive and transitive. -/
def ancOf (parents : List (String × String)) (x y : String) : Bool :=
  go (parents.length + 1) x
where
  go : Nat → String → Bool
    | 0, _ => false
    | n + 1, x => x == y || parents.any fun (c, p) => c == x && go n p

/-- The variance of class `x`'s `i`-th param, from `(class, variances)`. -/
def varOf (classes : List (String × List Variance)) (x : String) (i : Nat) : Variance :=
  ((classes.find? (·.1 == x)).bind (·.2[i]?)).getD .inv

/-- Judge many pairs in one call: each bind call costs about 0.1 s. -/
def judge (parents : List (String × String)) (classes : List (String × List Variance))
    (pairs : List (Ty × Ty)) : List Bool :=
  pairs.map fun (a, b) => isSub (ancOf parents) (varOf classes) (fun _ => none) a b

/-- `judge` for method types. -/
def judgeMethods (parents : List (String × String)) (classes : List (String × List Variance))
    (pairs : List (Method × Method)) : List Bool :=
  pairs.map fun (m, m') => isSubMethod (ancOf parents) (varOf classes) m m'

end SteepSub
