namespace RbLeanAxioms
open Lean Elab Command

def refuted : TermElabM Bool := do
  let goal ← Meta.mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
  unless (← Tactic.run goal.mvarId! (Tactic.evalTactic (← `(tactic| first | grind | (simp_all; done))))).isEmpty do return false
  -- Not when the proof assumes more: from `theorem bad : False := sorry`, any hypotheses would be contradictory.
  let axioms ← (← instantiateMVars goal).getUsedConstants.flatMapM (collectAxioms ·)
  return axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains

def vacuous (type : Expr) : MetaM Bool :=
  -- Not forallTelescopeReducing: it would read the conclusion `¬p` as `False`.
  Meta.forallTelescope type fun xs conclusion => do
    -- Not a theorem that concludes `False`: it is the way to say that the hypotheses contradict each other.
    if conclusion.isConstOf ``False then return false
    unless ← xs.anyM Meta.isProof do return false
    let saved ← getThe Core.State
    try
      -- Not the source's own limit: this must stay short next to the proof itself.
      withTheReader Core.Context ({ · with maxHeartbeats := 50000 * 1000 }) <| withCurrHeartbeats <|
        tryCatchRuntimeEx refuted.run' fun _ => pure false
    finally set saved

def entry (name : String) (hypotheses : Bool) (n : Name) : CoreM Json := do
  let type := (← getConstInfo n).type
  let proof ← (Meta.isProp type).run'
  let vacuous ← if proof && hypotheses then (vacuous type).run' else pure false
  return Json.arr #[name, toJson ((← collectAxioms n).map toString), proof, vacuous]

def exampleKey : Name := `RbLeanAxioms.examples

def exampleIndex? : Name → Option Nat
  | .num p i => if p == exampleKey then some i else none
  | _ => none

def isExample (n : Name) : Bool :=
  (privateToUserName n).eraseMacroScopes matches .str _ "_example"

-- Not the environment after the command: Lean drops an example from it, and only the info tree keeps the one it had.
partial def exampleEnvs : InfoTree → Array Environment
  | .context (.commandCtx c) t =>
    if c.env.constants.map₂.toList.any (isExample ·.1) then #[c.env] else exampleEnvs t
  | .context _ t => exampleEnvs t
  | .node _ ts => ts.toArray.flatMap exampleEnvs
  | .hole _ => #[]

def recordExamples : CommandElabM Unit := do
  -- Not all of them: the info tree holds the same environment several times.
  let env? := ((← getInfoState).trees.toArray.flatMap exampleEnvs).back?
  let entries ← match env? with
    | some env => liftCoreM <| withoutModifyingEnv do
      setEnv env
      env.constants.map₂.toList.filter (isExample ·.1) |>.toArray.mapM (entry "example" true ·.1)
    -- Not empty: an example whose environment is missing would look proved.
    | none => pure #[Json.arr #["example", toJson #["sorryAx"], false, false]]
  -- Not a message: `#guard_msgs` could swallow or change it.
  let name := exampleKey.num (← getEnv).constants.map₂.toList.length
  liftCoreM <| addDecl <| .defnDecl {
    name, levelParams := [], type := mkConst ``String, value := mkStrLit (toJson entries).compress
    hints := .opaque, safety := .safe }

@[command_elab Lean.Parser.Command.declaration, incremental]
def elabExample : CommandElab := fun stx => do
  unless stx[1].isOfKind ``Lean.Parser.Command.example do throwUnsupportedSyntax
  elabDeclaration stx
  recordExamples

@[command_elab Lean.Parser.Command.mutual, incremental]
def elabMutualExamples : CommandElab := fun stx => do
  unless stx[1].getArgs.any (·[1].isOfKind ``Lean.Parser.Command.example) do throwUnsupportedSyntax
  elabMutual stx
  recordExamples

def run (firstLine lastLine : Nat) (hypotheses : Bool) : CommandElabM Json := do
  let mut decls := #[]
  let mut examples := #[]
  for (n, c) in (← getEnv).constants.map₂.toList do
    if let some i := exampleIndex? n then
      if let some (.lit (.strVal s)) := c.value? then
        examples := examples.push (i, ← ofExcept (Json.parse s >>= Json.getArr?))
    -- Not every constant: Lean generates many (`P.mk.inj`, `f.eq_1`), and only declared ones have ranges.
    -- Not findDeclarationRanges?: it gives a generated `P.rec` the range of `P`.
    else if let some r ← findDeclarationRangesCore? n then
      -- Not the name as is: one a macro declares carries macro scopes with the scratch file's path.
      let user := ((privateToUserName? n).getD n).eraseMacroScopes
      -- Not by namespace: the source may reopen this one.
      if firstLine ≤ r.range.pos.line && r.range.pos.line ≤ lastLine && !user.isInternal then
        decls := decls.push (r.range.pos, toString user, n)
  decls := decls.qsort fun (p, a, _) (q, b, _) =>
    p.line < q.line || (p.line == q.line && (p.column < q.column || (p.column == q.column && a < b)))
  let named ← decls.mapM fun (_, user, n) => liftCoreM (entry user hypotheses n)
  return Json.arr (named ++ (examples.qsort (·.1 < ·.1)).flatMap (·.2))

end RbLeanAxioms
