namespace SteepSub

/-- The variance of a class's type param. -/
inductive Variance where
  | co | contra | inv
  deriving Repr, Inhabited

/-- Whether a param of this variance needs the sub arg to be a subtype of the super arg. -/
def Variance.up : Variance → Bool
  | .contra => false
  | _ => true

/-- Whether a param of this variance needs the super arg to be a subtype of the sub arg. -/
def Variance.down : Variance → Bool
  | .co => false
  | _ => true

/-- Types: top, bot, class instances, union, intersection, and procs. -/
inductive Ty where
  | top | bot
  /-- `name x args` is `x[args...]`. -/
  | name  : String → List Ty → Ty
  /-- `var i` is the method's `i`-th type param. -/
  | var   : Nat → Ty
  | union : Ty → Ty → Ty
  | inter : Ty → Ty → Ty
  /-- `proc req opt rest kreq kopt krest blk ret` is
  `^(req..., ?opt..., *rest, kreq..., ?kopt..., **krest) { blk } -> ret`.
  `blk` is `(required, type)`, with the block's type as a proc. -/
  | proc  : List Ty → List Ty → Option Ty →
            List (String × Ty) → List (String × Ty) → Option Ty → Option (Bool × Ty) → Ty → Ty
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

-- `anc x y`: class `x` is `y` or a descendant of `y`. `var x i`: the variance of `x`'s `i`-th param.
-- Not substituted into superclass args: only classes with no params have generic ancestors here.
-- `bnd i`: the upper bound of type param `i`, a class with no params.
-- Not any type as a bound: a bound with params could mention the param it bounds, and the checker
-- would loop.
variable (anc : String → String → Bool) (var : String → Nat → Variance) (bnd : Nat → Option String)

/-- Declarative subtyping. A class instance is a subtype of an ancestor with no args,
or of the same class with args related by each param's variance.
A type param is a subtype of what its bound is a subtype of.
Proc params are contravariant, the return is covariant.
A proc may replace another when it accepts every call the other accepts
(`req.length ≤ req'.length`, each slot the other can fill exists, and each keyword or block
it requires the other requires too), and each such slot, keyword or block takes a supertype. -/
inductive Sub : Ty → Ty → Prop where
  | refl    : Sub t t
  | trans   : Sub a b → Sub b c → Sub a c
  | top     : Sub a .top
  | varUp   : bnd i = some c → Sub (.name c []) t → Sub (.var i) t
  | bot     : Sub .bot b
  | name    : anc x y = true → Sub (.name x as) (.name y [])
  | app     : as.length = bs.length →
              (∀ i a b, as[i]? = some a → bs[i]? = some b → (var x i).up → Sub a b) →
              (∀ i a b, as[i]? = some a → bs[i]? = some b → (var x i).down → Sub b a) →
              Sub (.name x as) (.name x bs)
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
              (blk.any (·.1) → blk'.any (·.1)) →
              (blk'.isSome → blk.isSome) →
              (∀ u t, blk' = some u → blk = some t → Sub u.2 t.2) →
              Sub r r' →
              Sub (.proc req opt rest kreq kopt krest blk r) (.proc req' opt' rest' kreq' kopt' krest' blk' r')

/-- Syntax-directed subtyping: `Sub` without `refl` and `trans`, but with `refl` on type params. -/
inductive Alg : Ty → Ty → Prop where
  | var     : Alg (.var i) (.var i)
  | top     : Alg a .top
  | varUp   : bnd i = some c → Alg (.name c []) t → Alg (.var i) t
  | bot     : Alg .bot b
  | name    : anc x y = true → Alg (.name x as) (.name y [])
  | app     : as.length = bs.length →
              (∀ i a b, as[i]? = some a → bs[i]? = some b → (var x i).up → Alg a b) →
              (∀ i a b, as[i]? = some a → bs[i]? = some b → (var x i).down → Alg b a) →
              Alg (.name x as) (.name x bs)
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
              (blk.any (·.1) → blk'.any (·.1)) →
              (blk'.isSome → blk.isSome) →
              (∀ u t, blk' = some u → blk = some t → Alg u.2 t.2) →
              Alg r r' →
              Alg (.proc req opt rest kreq kopt krest blk r) (.proc req' opt' rest' kreq' kopt' krest' blk' r')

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
   | .var i, .var j => i == j
   -- Not `isSub (.name c []) b`: it is not smaller than `.var i`, so it would not terminate.
   | .var i, .name y bs =>
     match bnd i with
     | some c => bs.isEmpty && (anc c y || c == y)
     | none => false
   | .name x as, .name y bs =>
     (bs.isEmpty && anc x y) ||
     (x == y && as.length == bs.length &&
      (List.range as.length).all (fun i =>
        match ha : as[i]?, hb : bs[i]? with
        | some p, some q =>
          have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ha)
          have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hb)
          (!(var x i).up || isSub p q) && (!(var x i).down || isSub q p)
        | some _, none => true
        | none, _ => true))
   | .proc req opt rest kreq kopt krest blk r, .proc req' opt' rest' kreq' kopt' krest' blk' r' =>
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
     (!blk.any (·.1) || blk'.any (·.1)) &&
     (match hu : blk', ht : blk with
      | none, _ => true
      | some _, none => false
      | some u, some t =>
        have : sizeOf u.2 < sizeOf blk' := by subst hu; cases u; simp; omega
        have : sizeOf t.2 < sizeOf blk := by subst ht; cases t; simp; omega
        have : sizeOf u.2 < sizeOf u := by cases u; simp
        have : sizeOf t.2 < sizeOf t := by cases t; simp
        isSub u.2 t.2) &&
     isSub r r'
   | _, _ => false)
termination_by sizeOf a + sizeOf b
decreasing_by all_goals simp_wf <;> omega

end SteepSub
