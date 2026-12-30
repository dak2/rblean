namespace RbLeanBind
open Lean Meta Elab

def isCore (n : Name) : MetaM Bool := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? n | return false
  return [`Init, `Std, `Lean, `Lake].contains env.header.moduleNames[idx.toNat]!.getRoot

partial def tree (params : Array Expr) (e : Expr) : StateRefT (Array Name) MetaM Json := do
  -- Not the type as written: an abbrev such as `Kind × Nat` would hide the Prod from Ruby.
  let e ← whnfR (← instantiateMVars e).cleanupAnnotations
  if let some i := params.findIdx? (· == e) then return Json.mkObj [("param", i)]
  -- Not the predicate: it is a function, which has no JSON; the value alone crosses, and FromJson checks it.
  -- Not unwrapped with the source's own instances: their JSON need not be the one RbLean writes.
  let own (toInst fromInst : Name) : MetaM Bool := do
    let theirs (cls inst : Name) : MetaM Bool := do
      let some i ← synthInstance? (← mkAppM cls #[e]) | return false
      return i.getAppFn.constName? != some inst
    return (← theirs ``ToJson toInst) || (← theirs ``FromJson fromInst)
  if e.isAppOfArity ``Subtype 2 then
    let json ← own ``RbLeanSubtype.instToJson ``RbLeanSubtype.instFromJson
    return Json.mkObj [("const", "Subtype"), ("args", Json.arr #[← tree params e.appFn!.appArg!]), ("json", json)]
  let .const n _ := e.getAppFn | throwError "{e} cannot be passed as JSON"
  let infos := (← getFunInfoNArgs e.getAppFn e.getAppArgs.size).paramInfo
  let hole := Json.mkObj [("const", "_"), ("args", Json.arr #[])]
  -- Not the instance itself, such as `instDecidableEqString`: Lean finds it again from `_`.
  let args ← e.getAppArgs.mapIdxM fun i a => do
    if infos[i]?.any (·.isInstImplicit) then return hole
    if ← isType a then return ← tree params a
    -- Not `_` for a value Ruby can write, such as the 5 in `Fin 5`: counterexample builds values with no function to infer it from.
    if let some k ← getNatValue? a then return Json.mkObj [("const", toString k), ("args", Json.arr #[])]
    try tree params a catch _ => pure hole
  if (← isInductive n) && !(← isCore n) && !(← get).contains n then
    modify (·.push n)
  let fields : List (String × Json) := [("const", toString n), ("args", Json.arr args)]
  let insts := [(``Std.HashMap, ``RbLeanCore.instHashMapToJson, ``RbLeanCore.instHashMapFromJson),
    (``Std.HashSet, ``RbLeanCore.instHashSetToJson, ``RbLeanCore.instHashSetFromJson),
    (``Except, ``RbLeanCore.instExceptToJson, ``RbLeanCore.instExceptFromJson),
    (``Sum, ``RbLeanCore.instSumToJson, ``RbLeanCore.instSumFromJson)]
  let fields ← match insts.find? (·.1 == n) with
    | some (_, toInst, fromInst) => pure (fields ++ [("json", Json.bool (← own toInst fromInst))])
    | none => pure fields
  -- Not by position alone: Lean fills an implicit argument itself unless the type is written with `@`.
  return Json.mkObj (if infos.any (!·.isExplicit) then fields ++ [("explicit", Json.bool true)] else fields)

def field (params : Array Expr) (n owner : Name) (name : Option String) (type : Expr) :
    StateRefT (Array Name) MetaM Json := do
  -- Not left to tree: it reaches the proof's terms, such as `s.1`, and names those instead of the field.
  if ← isProp type then
    let what := match name with
      | some f => s!"{owner}'s field {f} is a proof"
      | none => s!"{owner} has a proof field"
    throwError "{what}, which Lean cannot derive ToJson and FromJson for: give {n} its own"
  return Json.mkObj [("name", toJson name), ("type", ← tree params type)]

def describeShape (env : Environment) (n : Name) (ind : InductiveVal) (params : Array Expr) :
    StateRefT (Array Name) MetaM Json := do
  if isStructure env n then
    -- Not the constructor's fields: the derived ToJson flattens parent structures like this.
    withLocalDeclD `s (mkAppN (mkConst n (ind.levelParams.map mkLevelParam)) params) fun s => do
      let fields ← (getStructureFieldsFlattened env n (includeSubobjectFields := false)).mapM fun f => do
        let j ← field params n n f.getString! (← inferType (← mkProjection s f))
        -- Not a default that reads other fields or the type's parameters: Lean computes it only from those.
        if let some d := getEffectiveDefaultFnForField? env n f then
          unless (← getConstInfo d).type.isForall do return j.setObjVal! "default" (toString d)
        return j
      return Json.mkObj [("ctor", toString (getStructureCtor env n).name.eraseMacroScopes), ("fields", Json.arr fields)]
  else
    let ctors ← ind.ctors.toArray.mapM fun c => do
      forallTelescopeReducing (← instantiateForall (← getConstInfoCtor c).type params) fun xs _ => do
        let fields ← xs.mapM fun x => do
          let d ← x.fvarId!.getDecl
          field params n c.eraseMacroScopes (if d.userName.hasMacroScopes then none else d.userName.getString!) d.type
        return Json.mkObj [("name", c.eraseMacroScopes.getString!), ("ctor", toString c.eraseMacroScopes),
          ("fields", Json.arr fields)]
    return Json.mkObj [("ctors", Json.arr ctors)]

def describe (n : Name) : StateRefT (Array Name) MetaM Json := do
  let env ← getEnv
  let ind ← getConstInfoInduct n
  unless ind.numIndices == 0 do throwError "{n} has indices"
  forallBoundedTelescope ind.type ind.numParams fun params _ => do
    let t := mkAppN (mkConst n (ind.levelParams.map mkLevelParam)) params
    -- Not derived over the user's own instances: those decide the JSON, such as a Hash for a map.
    let own := (← synthInstance? (← mkAppM ``ToJson #[t])).isSome && (← synthInstance? (← mkAppM ``FromJson #[t])).isSome
    -- Not fatal with its own JSON: bind needs only that, and the shape only lets counterexample generate values.
    let desc ← if own then (try describeShape env n ind params catch _ => pure (Json.mkObj []))
      else describeShape env n ind params
    return desc.setObjVal! "json" own

def signature (e : Expr) : StateRefT (Array Name) MetaM (List (String × Json)) := do
  if let .const n _ := e then
    if ← isInductive n then
      if ← isCore n then throwError "{n} is a Lean core type"
      modify (·.push n)
      return [("type", toString n)]
  let type ← instantiateMVars (← inferType e)
  if type.hasExprMVar then
    let fn := e.getAppFn
    let args := e.getAppArgs
    -- Not "polymorphic": `{n : Nat} (x : Fin n)` is dependent, and naming the argument tells which one.
    -- Not the binders as written: `def g : F` with `abbrev F := {n : Nat} → Fin n → Nat` hides them.
    let names ← forallBoundedTelescope (← inferType fn) args.size fun xs _ =>
      (xs.zip args).filterMapM fun (x, a) => do
        unless a.isMVar && a.occurs type do return none
        return some (← x.fvarId!.getUserName).eraseMacroScopes
    let noun := if names.size == 1 then "argument" else "arguments"
    throwError "{fn.constName}'s type depends on its implicit {noun} {", ".intercalate (names.toList.map toString)}"
  -- Not left to the call: Lean rejects it there, after bind has returned a lambda.
  if e.hasExprMVar then throwError "{e.getAppFn.constName} has an implicit argument Lean cannot infer"
  forallTelescopeReducing type fun xs r => do
    let params ← xs.mapM fun x => do
      unless (← x.fvarId!.getBinderInfo).isExplicit do throwError "{e} has a non-explicit argument"
      let t ← inferType x
      -- Not asked of Ruby: it has no proofs, so Lean decides the proposition at the call.
      if ← isProp t then
        if (← synthInstance? (mkApp (mkConst ``Decidable) t)).isNone then
          throwError "{e} needs a proof of {t}, which Lean cannot decide"
        return Json.mkObj [("proof", toString (← ppExpr t))]
      -- Not left to tree: it would name `Type` as a value that cannot be passed as JSON, not the argument that takes it.
      if (← whnfR t).isSort then
        throwError "{e}'s argument {(← x.fvarId!.getUserName).eraseMacroScopes} is a type, which Ruby cannot pass"
      tree #[] t
    let names ← xs.mapM fun x => return toJson ((← x.fvarId!.getUserName).eraseMacroScopes.toString (escape := false))
    return [("params", Json.arr params), ("names", Json.arr names), ("result", ← tree #[] r)]

partial def describeFrom (named? : Option Name) (i : Nat) (acc : List (String × Json)) :
    StateRefT (Array Name) MetaM (List (String × Json)) := do
  let some n := (← get)[i]? | return acc
  -- Not fatal for a type only reached through a field or an argument: its JSON then passes as is.
  let acc ← try pure (acc ++ [(toString n, ← describe n)])
    catch ex => if named? == some n then throw ex else pure acc
  describeFrom named? (i + 1) acc

def run (name : Name) : Term.TermElabM Json := do
  let e ← Term.withoutErrToSorry <| Term.elabTerm (mkIdent name) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  -- Not the term as elaborated: a type such as `structure Wrap {α : Type}` comes back as `@Wrap ?α`.
  let e := if e.getAppFn.isConst && (← isInductive e.getAppFn.constName!) then e.getAppFn else e
  let (fields, types) ← (do return (← signature e, ← describeFrom (if e.isConst then some e.constName! else none) 0 [])).run' #[]
  return Json.mkObj (fields ++ [("types", Json.mkObj types)])

-- Not `#eval toJson T.f._default`: Lean 4.36 fails to compile a closed term that names it. Its value compiles.
-- Not fatal for a default Lean cannot run, such as a noncomputable one: its field is then required.
unsafe def defaults (names : Array Name) : MetaM Json := do
  Json.arr <$> names.mapM fun n => do
    try
      let ci ← getConstInfo n
      let value ← instantiateValueLevelParams ci (ci.levelParams.map fun _ => Level.zero)
      return Json.arr #[← evalExpr Json (mkConst ``Json) (← mkAppM ``toJson #[value])]
    catch _ => return Json.arr #[]

end RbLeanBind
