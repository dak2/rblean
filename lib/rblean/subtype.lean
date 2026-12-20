namespace RbLeanSubtype
open Lean

-- Not Lean's: it has no ToJson or FromJson for Subtype. Low priority, so the source's own still win.
instance (priority := low) instToJson {α : Type u} {p : α → Prop} [ToJson α] : ToJson (Subtype p) := ⟨(toJson ·.val)⟩

instance (priority := low) instFromJson {α : Type u} {p : α → Prop} [FromJson α] [DecidablePred p] : FromJson (Subtype p) where
  fromJson? j := do
    let a : α ← fromJson? j
    if h : p a then pure ⟨a, h⟩ else throw s!"{j.compress} does not satisfy the subtype's condition"

end RbLeanSubtype
