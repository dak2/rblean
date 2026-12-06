namespace SteepSub

/-- Types: top, bot, nominal, union, intersection, and procs with positional params. -/
inductive Ty where
  | top | bot
  | name  : String → Ty
  | union : Ty → Ty → Ty
  | inter : Ty → Ty → Ty
  /-- `proc req opt rest ret` is `^(req..., ?opt..., *rest) -> ret`. -/
  | proc  : List Ty → List Ty → Option Ty → Ty → Ty
  deriving Repr, Inhabited

/-- The type of the `i`-th positional argument, or `none` if a call cannot pass it. -/
def slot (ps : List Ty) (rest : Option Ty) (i : Nat) : Option Ty :=
  match ps[i]? with
  | some t => some t
  | none => rest

-- `anc x y`: class `x` is `y` or a descendant of `y`.
variable (anc : String → String → Bool)

/-- Declarative subtyping. Params are contravariant, the return is covariant.
A proc may replace another when it accepts every arity the other accepts
(`req.length ≤ req'.length`, and each slot the other can fill exists),
and each such slot takes a supertype. -/
inductive Sub : Ty → Ty → Prop where
  | refl    : Sub t t
  | trans   : Sub a b → Sub b c → Sub a c
  | top     : Sub a .top
  | bot     : Sub .bot b
  | name    : anc x y = true → Sub (.name x) (.name y)
  | unionL  : Sub a₁ b → Sub a₂ b → Sub (.union a₁ a₂) b
  | unionR₁ : Sub a b₁ → Sub a (.union b₁ b₂)
  | unionR₂ : Sub a b₂ → Sub a (.union b₁ b₂)
  | interL₁ : Sub a₁ b → Sub (.inter a₁ a₂) b
  | interL₂ : Sub a₂ b → Sub (.inter a₁ a₂) b
  | interR  : Sub a b₁ → Sub a b₂ → Sub a (.inter b₁ b₂)
  | proc    : req.length ≤ req'.length →
              (∀ i, (slot (req' ++ opt') rest' i).isSome → (slot (req ++ opt) rest i).isSome) →
              (∀ i u t, slot (req' ++ opt') rest' i = some u → slot (req ++ opt) rest i = some t →
                Sub u t) →
              Sub r r' → Sub (.proc req opt rest r) (.proc req' opt' rest' r')

/-- Syntax-directed subtyping: `Sub` without `refl` and `trans`. -/
inductive Alg : Ty → Ty → Prop where
  | top     : Alg a .top
  | bot     : Alg .bot b
  | name    : anc x y = true → Alg (.name x) (.name y)
  | unionL  : Alg a₁ b → Alg a₂ b → Alg (.union a₁ a₂) b
  | unionR₁ : Alg a b₁ → Alg a (.union b₁ b₂)
  | unionR₂ : Alg a b₂ → Alg a (.union b₁ b₂)
  | interL₁ : Alg a₁ b → Alg (.inter a₁ a₂) b
  | interL₂ : Alg a₂ b → Alg (.inter a₁ a₂) b
  | interR  : Alg a b₁ → Alg a b₂ → Alg a (.inter b₁ b₂)
  | proc    : req.length ≤ req'.length →
              (∀ i, (slot (req' ++ opt') rest' i).isSome → (slot (req ++ opt) rest i).isSome) →
              (∀ i u t, slot (req' ++ opt') rest' i = some u → slot (req ++ opt) rest i = some t →
                Alg u t) →
              Alg r r' → Alg (.proc req opt rest r) (.proc req' opt' rest' r')

theorem sizeOf_slot {req opt : List Ty} {rest : Option Ty} {i : Nat} {t : Ty}
    (h : slot (req ++ opt) rest i = some t) :
    sizeOf t < sizeOf req + sizeOf opt + sizeOf rest := by
  unfold slot at h
  split at h
  · rename_i h'
    cases h
    have hm := List.mem_of_getElem? h'
    rcases List.mem_append.mp hm with hm | hm
    · have := List.sizeOf_lt_of_mem hm; omega
    · have := List.sizeOf_lt_of_mem hm; omega
  · subst h; simp; omega

/-- The checker. Like Steep, it has no transitivity step.
Slots past both param lists all equal the rest slot, so the last index checks them all. -/
def isSub (a b : Ty) : Bool :=
  (match b with | .top => true | _ => false) ||
  (match a with | .bot => true | _ => false) ||
  (match a with
   | .union a₁ a₂ => isSub a₁ b && isSub a₂ b
   | .inter a₁ a₂ => isSub a₁ b || isSub a₂ b
   | _ => false) ||
  (match b with
   | .union b₁ b₂ => isSub a b₁ || isSub a b₂
   | .inter b₁ b₂ => isSub a b₁ && isSub a b₂
   | _ => false) ||
  (match a, b with
   | .name x, .name y => anc x y
   | .proc req opt rest r, .proc req' opt' rest' r' =>
     decide (req.length ≤ req'.length) &&
     (List.range ((req ++ opt).length + (req' ++ opt').length + 1)).all (fun i =>
       match hu : slot (req' ++ opt') rest' i, ht : slot (req ++ opt) rest i with
       | none, _ => true
       | some _, none => false
       | some u, some t =>
         have := sizeOf_slot hu
         have := sizeOf_slot ht
         isSub u t) &&
     isSub r r'
   | _, _ => false)
termination_by sizeOf a + sizeOf b
decreasing_by all_goals simp_wf <;> omega

end SteepSub
