namespace SteepSub

/-- Types: top, bot, nominal, union, intersection, and procs with positional params. -/
inductive Ty where
  | top | bot
  | name  : String → Ty
  | union : Ty → Ty → Ty
  | inter : Ty → Ty → Ty
  /-- `proc req opt rest kreq kopt krest ret` is
  `^(req..., ?opt..., *rest, kreq..., ?kopt..., **krest) -> ret`. -/
  | proc  : List Ty → List Ty → Option Ty →
            List (String × Ty) → List (String × Ty) → Option Ty → Ty → Ty
  deriving Repr, Inhabited

/-- The type of the `i`-th positional argument, or `none` if a call cannot pass it. -/
def slot (ps : List Ty) (rest : Option Ty) (i : Nat) : Option Ty :=
  match ps[i]? with
  | some t => some t
  | none => rest

/-- The type of keyword `k`, or `none` if a call cannot pass it. -/
def kslot (ks : List (String × Ty)) (krest : Option Ty) (k : String) : Option Ty :=
  match ks.find? (·.1 == k) with
  | some p => some p.2
  | none => krest

-- `anc x y`: class `x` is `y` or a descendant of `y`.
variable (anc : String → String → Bool)

/-- Declarative subtyping. Params are contravariant, the return is covariant.
A proc may replace another when it accepts every call the other accepts
(`req.length ≤ req'.length`, each slot the other can fill exists, and each keyword it
requires the other requires too), and each such slot or keyword takes a supertype. -/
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
              (∀ k, k ∈ kreq.map (·.1) → k ∈ kreq'.map (·.1)) →
              (∀ k, (kslot (kreq' ++ kopt') krest' k).isSome → (kslot (kreq ++ kopt) krest k).isSome) →
              (∀ k u t, kslot (kreq' ++ kopt') krest' k = some u → kslot (kreq ++ kopt) krest k = some t →
                Sub u t) →
              Sub r r' →
              Sub (.proc req opt rest kreq kopt krest r) (.proc req' opt' rest' kreq' kopt' krest' r')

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
              (∀ k, k ∈ kreq.map (·.1) → k ∈ kreq'.map (·.1)) →
              (∀ k, (kslot (kreq' ++ kopt') krest' k).isSome → (kslot (kreq ++ kopt) krest k).isSome) →
              (∀ k u t, kslot (kreq' ++ kopt') krest' k = some u → kslot (kreq ++ kopt) krest k = some t →
                Alg u t) →
              Alg r r' →
              Alg (.proc req opt rest kreq kopt krest r) (.proc req' opt' rest' kreq' kopt' krest' r')

theorem sizeOf_kslot {kreq kopt : List (String × Ty)} {krest : Option Ty} {k : String} {t : Ty}
    (h : kslot (kreq ++ kopt) krest k = some t) :
    sizeOf t < sizeOf kreq + sizeOf kopt + sizeOf krest := by
  unfold kslot at h
  split at h
  · rename_i p h'
    cases h
    have hm := List.mem_of_find?_eq_some h'
    have : sizeOf p.2 < sizeOf p := by cases p; simp; omega
    rcases List.mem_append.mp hm with hm | hm
    · have := List.sizeOf_lt_of_mem hm; omega
    · have := List.sizeOf_lt_of_mem hm; omega
  · subst h; simp; omega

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
Slots past both param lists all equal the rest slot, so the last index checks them all.
Likewise, keywords named in neither list all take the `**` rests, checked once. -/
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
   | .proc req opt rest kreq kopt krest r, .proc req' opt' rest' kreq' kopt' krest' r' =>
     decide (req.length ≤ req'.length) &&
     (List.range ((req ++ opt).length + (req' ++ opt').length + 1)).all (fun i =>
       match hu : slot (req' ++ opt') rest' i, ht : slot (req ++ opt) rest i with
       | none, _ => true
       | some _, none => false
       | some u, some t =>
         have := sizeOf_slot hu
         have := sizeOf_slot ht
         isSub u t) &&
     (kreq.map (·.1)).all (fun k => (kreq'.map (·.1)).contains k) &&
     ((kreq ++ kopt ++ kreq' ++ kopt').map (·.1)).all (fun k =>
       match hu : kslot (kreq' ++ kopt') krest' k, ht : kslot (kreq ++ kopt) krest k with
       | none, _ => true
       | some _, none => false
       | some u, some t =>
         have := sizeOf_kslot hu
         have := sizeOf_kslot ht
         isSub u t) &&
     (match hu : krest', ht : krest with
      | none, _ => true
      | some _, none => false
      | some u, some t =>
        have : sizeOf u < sizeOf krest' := by subst hu; simp
        have : sizeOf t < sizeOf krest := by subst ht; simp
        isSub u t) &&
     isSub r r'
   | _, _ => false)
termination_by sizeOf a + sizeOf b
decreasing_by all_goals simp_wf <;> omega

end SteepSub
