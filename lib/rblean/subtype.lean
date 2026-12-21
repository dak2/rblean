namespace RbLeanSubtype
open Lean

-- Not Lean's: it has no ToJson or FromJson for Subtype. Low priority, so the source's own still win.
instance (priority := low) instToJson {α : Type u} {p : α → Prop} [ToJson α] : ToJson (Subtype p) := ⟨(toJson ·.val)⟩

instance (priority := low) instFromJson {α : Type u} {p : α → Prop} [FromJson α] [DecidablePred p] : FromJson (Subtype p) where
  fromJson? j := do
    let a : α ← fromJson? j
    if h : p a then pure ⟨a, h⟩ else throw s!"{j.compress} does not satisfy the subtype's condition"

-- Not a coercion: Lean has none into a subtype, so a generated field's value goes through FromJson, which checks the condition.
def recast {α : Type u} {β : Type v} [ToJson α] [FromJson β] (a : α) : Except String β := fromJson? (toJson a)

end RbLeanSubtype
