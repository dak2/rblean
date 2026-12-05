namespace RbLeanAxioms
open Lean Elab Command

def run (lastLine : Nat) : CommandElabM Json := do
  let mut decls := #[]
  for (n, _) in (← getEnv).constants.map₂.toList do
    -- Not every constant: Lean generates many (`P.mk.inj`, `f.eq_1`), and only declared ones have ranges.
    -- Not findDeclarationRanges?: it gives a generated `P.rec` the range of `P`.
    if let some r ← findDeclarationRangesCore? n then
      -- Not the name as is: one a macro declares carries macro scopes with the scratch file's path.
      let user := ((privateToUserName? n).getD n).eraseMacroScopes
      -- Not by namespace: this file lands inside any namespace the source leaves open.
      if r.range.pos.line ≤ lastLine && !user.isInternal then
        decls := decls.push (r.range.pos, toString user, n)
  decls := decls.qsort fun (p, a, _) (q, b, _) =>
    p.line < q.line || (p.line == q.line && (p.column < q.column || (p.column == q.column && a < b)))
  return Json.arr (← decls.mapM fun (_, user, n) => do
    return Json.arr #[user, toJson ((← collectAxioms n).map toString)])

end RbLeanAxioms
