namespace RbLeanCore
open Lean

-- Not Lean's: it has none for most of these. Low priority, so the source's own still win.
def bounded (name : String) (lo hi : Int) (j : Json) : Except String Int := do
  let k : Int ← fromJson? j
  if lo ≤ k ∧ k ≤ hi then pure k else throw s!"{k} does not fit in {name}"

instance (priority := low) : ToJson UInt8 := ⟨(toJson ·.toNat)⟩
instance (priority := low) : FromJson UInt8 := ⟨fun j => (·.toNat.toUInt8) <$> bounded "UInt8" 0 (UInt8.size - 1) j⟩
instance (priority := low) : ToJson UInt16 := ⟨(toJson ·.toNat)⟩
instance (priority := low) : FromJson UInt16 := ⟨fun j => (·.toNat.toUInt16) <$> bounded "UInt16" 0 (UInt16.size - 1) j⟩
instance (priority := low) : ToJson UInt32 := ⟨(toJson ·.toNat)⟩
instance (priority := low) : FromJson UInt32 := ⟨fun j => (·.toNat.toUInt32) <$> bounded "UInt32" 0 (UInt32.size - 1) j⟩
instance (priority := low) : ToJson Int8 := ⟨(toJson ·.toInt)⟩
instance (priority := low) : FromJson Int8 := ⟨fun j => (Int8.ofInt ·) <$> bounded "Int8" Int8.minValue.toInt Int8.maxValue.toInt j⟩
instance (priority := low) : ToJson Int16 := ⟨(toJson ·.toInt)⟩
instance (priority := low) : FromJson Int16 := ⟨fun j => (Int16.ofInt ·) <$> bounded "Int16" Int16.minValue.toInt Int16.maxValue.toInt j⟩
instance (priority := low) : ToJson Int32 := ⟨(toJson ·.toInt)⟩
instance (priority := low) : FromJson Int32 := ⟨fun j => (Int32.ofInt ·) <$> bounded "Int32" Int32.minValue.toInt Int32.maxValue.toInt j⟩
instance (priority := low) : ToJson Int64 := ⟨(toJson ·.toInt)⟩
instance (priority := low) : FromJson Int64 := ⟨fun j => (Int64.ofInt ·) <$> bounded "Int64" Int64.minValue.toInt Int64.maxValue.toInt j⟩

-- Not Lean's, which writes these two as strings. Not low priority, so that they win over Lean's; the source's own come later and still win.
instance : ToJson UInt64 := ⟨(toJson ·.toNat)⟩
instance : FromJson UInt64 := ⟨fun j => (·.toNat.toUInt64) <$> bounded "UInt64" 0 (UInt64.size - 1) j⟩
instance : ToJson USize := ⟨(toJson ·.toNat)⟩
instance : FromJson USize := ⟨fun j => (·.toNat.toUSize) <$> bounded "USize" 0 (USize.size - 1) j⟩

instance (priority := low) : ToJson (Fin n) := ⟨(toJson ·.val)⟩
instance (priority := low) : FromJson (Fin n) where
  fromJson? j := do
    let k : Nat ← fromJson? j
    if h : k < n then pure ⟨k, h⟩ else throw s!"{k} is not below {n}"

-- Not a number: a Ruby character is a String.
instance (priority := low) : ToJson Char := ⟨(.str ·.toString)⟩
instance (priority := low) : FromJson Char where
  fromJson? j := do
    let s ← j.getStr?
    if s.length == 1 then pure s.front else throw s!"{j.compress} is not one character"

instance (priority := low) {α : Type u} [ToJson α] : ToJson (Vector α n) := ⟨(toJson ·.toArray)⟩
instance (priority := low) {α : Type u} [FromJson α] : FromJson (Vector α n) where
  fromJson? j := do
    let a : Array α ← fromJson? j
    if h : a.size = n then pure ⟨a, h⟩ else throw s!"expected {n} elements, got {a.size}"

-- Not a JSON object: its keys need not be strings, so each entry is a [key, value] pair.
instance (priority := low) instHashMapToJson {α : Type u} {β : Type v} [BEq α] [Hashable α] [ToJson α] [ToJson β] :
    ToJson (Std.HashMap α β) := ⟨fun m => toJson (m.toList.map fun (k, v) => Json.arr #[toJson k, toJson v])⟩
instance (priority := low) instHashMapFromJson {α : Type u} {β : Type v} [BEq α] [Hashable α] [FromJson α] [FromJson β] :
    FromJson (Std.HashMap α β) where
  fromJson? j := do
    let pairs : List (α × β) ← fromJson? j
    pure (Std.HashMap.ofList pairs)

instance (priority := low) instHashSetToJson {α : Type u} [BEq α] [Hashable α] [ToJson α] :
    ToJson (Std.HashSet α) := ⟨(toJson ·.toList)⟩
instance (priority := low) instHashSetFromJson {α : Type u} [BEq α] [Hashable α] [FromJson α] :
    FromJson (Std.HashSet α) := ⟨fun j => (Std.HashSet.ofList ·) <$> (fromJson? j : Except String (List α))⟩

-- Not a bare value: Ruby must tell `.ok` from `.error`, which raises there.
instance (priority := low) instExceptToJson {ε α : Type u} [ToJson ε] [ToJson α] : ToJson (Except ε α) where
  toJson
    | .ok a => Json.mkObj [("ok", toJson a)]
    | .error e => Json.mkObj [("error", toJson e)]
instance (priority := low) instExceptFromJson {ε α : Type u} [FromJson ε] [FromJson α] : FromJson (Except ε α) where
  fromJson? j :=
    match j.getObjVal? "ok", j.getObjVal? "error" with
    | .ok a, _ => return .ok (← (fromJson? a : Except String α))
    | _, .ok e => return .error (← (fromJson? e : Except String ε))
    | _, _ => throw s!"{j.compress} has neither ok nor error"

-- Not a bare value: `.inl` and `.inr` may hold the same type, so the JSON names the side.
instance (priority := low) instSumToJson {α β : Type u} [ToJson α] [ToJson β] : ToJson (α ⊕ β) where
  toJson
    | .inl a => Json.mkObj [("inl", toJson a)]
    | .inr b => Json.mkObj [("inr", toJson b)]
instance (priority := low) instSumFromJson {α β : Type u} [FromJson α] [FromJson β] : FromJson (α ⊕ β) where
  fromJson? j :=
    match j.getObjVal? "inl", j.getObjVal? "inr" with
    | .ok a, _ => return .inl (← (fromJson? a : Except String α))
    | _, .ok b => return .inr (← (fromJson? b : Except String β))
    | _, _ => throw s!"{j.compress} has neither inl nor inr"

end RbLeanCore
