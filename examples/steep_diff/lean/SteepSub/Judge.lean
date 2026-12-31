import SteepSub.Method

namespace SteepSub

/-- Ancestry from direct superclass edges `(class, superclass, args)`. -/
def ancOf (parents : List (String × String × List Arg)) (x y : String) : Option (List Arg) :=
  go parents.length x
where
  go : Nat → String → Option (List Arg)
    | 0, _ => none
    | n + 1, x => (parents.find? (·.1 == x)).bind fun (_, p, ts) =>
      if p == y then some ts else (go n p).map (·.map (Arg.subst ts))

/-- The variance of class `x`'s `i`-th param, from `(class, variances)`. -/
def varOf (classes : List (String × List Variance)) (x : String) (i : Nat) : Variance :=
  ((classes.find? (·.1 == x)).bind (·.2[i]?)).getD .inv

/-- Judge many pairs in one call: each bind call costs about 0.1 s. -/
def judge (parents : List (String × String × List Arg)) (classes : List (String × List Variance))
    (pairs : List (Ty × Ty)) : List Bool :=
  pairs.map fun (a, b) => isSub (ancOf parents) (varOf classes) (fun _ => none) a b

/-- `judge` for method types. -/
def judgeMethods (parents : List (String × String × List Arg)) (classes : List (String × List Variance))
    (pairs : List (Method × Method)) : List Bool :=
  pairs.map fun (m, m') => isSubMethod (ancOf parents) (varOf classes) m m'

end SteepSub
