namespace RbLeanLiterals
open Lean Meta

-- The largest numbers of a type that takes any, but wraps those above: without and with a minus sign.
def largest? (type : Expr) : MetaM (Option (Nat × Nat)) := do
  let unsigned (n : Nat) := some (n - 1, n - 1)
  let signed (bits : Nat) := some (2 ^ (bits - 1) - 1, 2 ^ (bits - 1))
  match (← whnfR type).getAppFnArgs with
  | (``Fin, #[n]) => return (← getNatValue? (← instantiateMVars n)).bind unsigned
  | (``BitVec, #[n]) => return (← getNatValue? (← instantiateMVars n)).bind (unsigned <| 2 ^ ·)
  | (``UInt8, _) => return unsigned (2 ^ 8)
  | (``UInt16, _) => return unsigned (2 ^ 16)
  | (``UInt32, _) => return unsigned (2 ^ 32)
  | (``UInt64, _) | (``USize, _) => return unsigned (2 ^ 64)
  | (``Int8, _) => return signed 8
  | (``Int16, _) => return signed 16
  | (``Int32, _) => return signed 32
  | (``Int64, _) | (``ISize, _) => return signed 64
  | _ => return none

-- Not by the statement's text: only the elaborated one says which type each number has.
def wrapped (name : Name) : MetaM (Array String) := do
  -- Not an error: a statement that Lean rejects has its own.
  let some info := (← getEnv).find? name | return #[]
  let found ← IO.mkRef #[]
  let check (type n : Expr) (sign : String) (pick : Nat × Nat → Nat) : MetaM Unit := do
    let some value := n.rawNatLit? | return
    let some largest ← largest? type | return
    if value > pick largest then
      found.modify (·.push s!"{sign}{value} does not fit in {← ppExpr type}")
  discard <| Meta.transform info.type (pre := fun e => do
    match e.getAppFnArgs with
    | (``Neg.neg, #[_, _, x]) =>
      let (``OfNat.ofNat, #[type, n, _]) := x.getAppFnArgs | return .continue
      check type n "-" (·.2)
      return .done e
    | (``OfNat.ofNat, #[type, n, _]) => check type n "" (·.1)
    | _ => pure ()
    return .continue)
  found.get

end RbLeanLiterals
