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

-- Not the length: `isSub` ends by size, and a superclass arg such as `Integer` may have a longer name
-- than its subclass.
scoped instance (priority := high) : SizeOf String := ⟨fun _ => 0⟩

@[simp] theorem sizeOf_string (s : String) : sizeOf s = 0 := rfl

theorem sizeOf_list_pos [SizeOf α] (l : List α) : 0 < sizeOf l := by
  cases l <;> simp <;> omega

/-- A type arg that a class passes to an ancestor: its own `i`-th param, or a class with no params.
Not any type: the args could grow with each step, and the checker would loop. -/
inductive Arg where
  | param : Nat → Arg
  | const : String → Arg
  deriving Repr, Inhabited, DecidableEq

/-- `t` with each param replaced by the arg that a subclass passes for it. -/
def Arg.subst (ts : List Arg) : Arg → Arg
  | .param i => ts[i]?.getD (.param i)
  | .const c => .const c

/-- Types with one class above them: `nil`, and a record's key, a literal symbol such as `:a`. -/
inductive Atom where
  | nil | key
  deriving Repr, Inhabited, DecidableEq

/-- The class of an atom's values. -/
def Atom.cls : Atom → String
  | .nil => "NilClass"
  | .key => "Symbol"

/-- Types: top, bot, atoms, class instances, tuples, records, union, intersection, and procs. -/
inductive Ty where
  | top | bot
  | atom  : Atom → Ty
  /-- `name x args` is `x[args...]`. -/
  | name  : String → List Ty → Ty
  /-- `var i` is the method's `i`-th type param. -/
  | var   : Nat → Ty
  /-- `tuple ts` is `[ts...]`. -/
  | tuple : List Ty → Ty
  /-- `record fs` is `{ k: t, ?k: t, ... }`, with each field as `(key, required, type)`. -/
  | record : List (String × Bool × Ty) → Ty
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

/-- Whether key `k` is required, and its type, or `none` if the record has no such key. -/
def field (fs : List (String × Bool × Ty)) (k : String) : Option (Bool × Ty) :=
  (fs.find? (·.1 == k)).map (·.2)

/-- Whether a record may lack key `k`: reading it then gives `nil`. -/
def lacks (fs : List (String × Bool × Ty)) (k : String) : Bool :=
  !(field fs k).any (·.1)

/-- The type that arg `t` is in an instance of the class with args `as`. -/
def Arg.inst (as : List Ty) : Arg → Ty
  | .param i => as[i]?.getD .top
  | .const c => .name c []

-- `anc x y`: the args that class `x` passes to its ancestor `y`, or `none` if `y` is not above `x`.
-- `var x i`: the variance of `x`'s `i`-th param.
-- `bnd i`: the upper bound of type param `i`, a class with no params.
-- Not any type as a bound: a bound with params could mention the param it bounds, and the checker
-- would loop.
variable (anc : String → String → Option (List Arg)) (var : String → Nat → Variance) (bnd : Nat → Option String)

/-- Class `x` is `y`, or passes no args to its ancestor `y`. -/
def isA (x y : String) : Bool := x == y || anc x y == some []

/-- What the proofs need of the class table. RBS checks `mono`, and `comp` holds for single inheritance. -/
structure Wf : Prop where
  /-- The args for a grandparent are its args in the parent, with the parent's params replaced. -/
  comp : anc x y = some ts → anc y z = some us →
    anc x z = some (us.map (Arg.subst ts)) ∧ ∀ i, .param i ∈ us → i < ts.length
  /-- A param passed to an ancestor's param varies as that one does. -/
  mono : anc x y = some ts → ts[j]? = some (.param i) →
    ((var y j).up → (var x i).up) ∧ ((var y j).down → (var x i).down)
  /-- Not the generic modules above these, such as `Enumerable[T]`. -/
  leaf : x ∈ ["Array", "Hash", "NilClass", "Symbol"] → anc x y = some ts → ts = []

/-- Declarative subtyping. A class instance is a subtype of the same class or an ancestor,
with args related by each param's variance.
A type param is a subtype of what its bound is a subtype of.
A tuple is also an `Array` of any type above its elements, and a record a `Hash` from symbols.
A record has no keys but its own, so the super record needs each of them. A key that the super
record requires and the sub record may lack reads as `nil`, so its type must allow `nil`.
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
  | name    : anc x y = some ts → ts.length = bs.length →
              (∀ i t b, ts[i]? = some t → bs[i]? = some b → (var y i).up → Sub (t.inst as) b) →
              (∀ i t b, ts[i]? = some t → bs[i]? = some b → (var y i).down → Sub b (t.inst as)) →
              Sub (.name x as) (.name y bs)
  | app     : as.length = bs.length →
              (∀ i a b, as[i]? = some a → bs[i]? = some b → (var x i).up → Sub a b) →
              (∀ i a b, as[i]? = some a → bs[i]? = some b → (var x i).down → Sub b a) →
              Sub (.name x as) (.name x bs)
  | atomUp  : isA anc x.cls y = true → Sub (.atom x) (.name y [])
  | tuple   : as.length = bs.length →
              (∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → Sub a b) →
              Sub (.tuple as) (.tuple bs)
  | array   : (var "Array" 0).up → (∀ (i : Nat) a, as[i]? = some a → Sub a b) →
              Sub (.tuple as) (.name "Array" [b])
  | tupleUp : anc "Array" y = some [] → Sub (.tuple as) (.name y [])
  | record  : (∀ k, (field fs k).isSome → (field gs k).isSome) →
              (∀ k p q, field fs k = some p → field gs k = some q → Sub p.2 q.2) →
              (∀ k q, field gs k = some q → q.1 = true → lacks fs k = true → Sub (.atom .nil) q.2) →
              Sub (.record fs) (.record gs)
  | hash    : (var "Hash" 0).up → (var "Hash" 1).up → (fs ≠ [] → Sub (.atom .key) k) →
              (∀ l p, field fs l = some p → Sub p.2 v) →
              Sub (.record fs) (.name "Hash" [k, v])
  | recordUp : anc "Hash" y = some [] → Sub (.record fs) (.name y [])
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

/-- Syntax-directed subtyping: `Sub` without `refl` and `trans`, but with `refl` on type params
and atoms. -/
inductive Alg : Ty → Ty → Prop where
  | var     : Alg (.var i) (.var i)
  | atom    : Alg (.atom x) (.atom x)
  | top     : Alg a .top
  | varUp   : bnd i = some c → Alg (.name c []) t → Alg (.var i) t
  | bot     : Alg .bot b
  | name    : anc x y = some ts → ts.length = bs.length →
              (∀ i t b, ts[i]? = some t → bs[i]? = some b → (var y i).up → Alg (t.inst as) b) →
              (∀ i t b, ts[i]? = some t → bs[i]? = some b → (var y i).down → Alg b (t.inst as)) →
              Alg (.name x as) (.name y bs)
  | app     : as.length = bs.length →
              (∀ i a b, as[i]? = some a → bs[i]? = some b → (var x i).up → Alg a b) →
              (∀ i a b, as[i]? = some a → bs[i]? = some b → (var x i).down → Alg b a) →
              Alg (.name x as) (.name x bs)
  | atomUp  : isA anc x.cls y = true → Alg (.atom x) (.name y [])
  | tuple   : as.length = bs.length →
              (∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → Alg a b) →
              Alg (.tuple as) (.tuple bs)
  | array   : (var "Array" 0).up → (∀ (i : Nat) a, as[i]? = some a → Alg a b) →
              Alg (.tuple as) (.name "Array" [b])
  | tupleUp : anc "Array" y = some [] → Alg (.tuple as) (.name y [])
  | record  : (∀ k, (field fs k).isSome → (field gs k).isSome) →
              (∀ k p q, field fs k = some p → field gs k = some q → Alg p.2 q.2) →
              (∀ k q, field gs k = some q → q.1 = true → lacks fs k = true → Alg (.atom .nil) q.2) →
              Alg (.record fs) (.record gs)
  | hash    : (var "Hash" 0).up → (var "Hash" 1).up → (fs ≠ [] → Alg (.atom .key) k) →
              (∀ l p, field fs l = some p → Alg p.2 v) →
              Alg (.record fs) (.name "Hash" [k, v])
  | recordUp : anc "Hash" y = some [] → Alg (.record fs) (.name y [])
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
    have : sizeOf p.2 < sizeOf p := by cases p; simp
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

theorem sizeOf_field {fs : List (String × Bool × Ty)} {k : String} {p : Bool × Ty}
    (h : field fs k = some p) : sizeOf p.2 < sizeOf fs := by
  unfold field at h
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have := List.sizeOf_lt_of_mem (List.mem_of_find?_eq_some hf)
  obtain ⟨_, _, _⟩ := f
  simp at this ⊢
  omega

theorem sizeOf_inst (as : List Ty) (t : Arg) : sizeOf (t.inst as) ≤ 1 + sizeOf as := by
  have := sizeOf_list_pos as
  cases t with
  | const c => simp [Arg.inst]; omega
  | param i =>
    cases h : as[i]? with
    | none => simp [Arg.inst, h]
    | some a => have := List.sizeOf_lt_of_mem (List.mem_of_getElem? h); simp [Arg.inst, h]; omega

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
     | some c =>
       (match anc c y with
        | some ts =>
          ts.length == bs.length &&
          (List.range ts.length).all (fun i =>
            match ts[i]?, hb : bs[i]? with
            | some t, some q =>
              have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hb)
              have : sizeOf (t.inst []) ≤ 2 := sizeOf_inst [] t
              (!(var y i).up || isSub (t.inst []) q) && (!(var y i).down || isSub q (t.inst []))
            | some _, none => true
            | none, _ => true)
        | none => false) || (c == y && bs.isEmpty)
     | none => false
   | .atom x, .atom y => x == y
   | .atom x, .name y bs => bs.isEmpty && isA anc x.cls y
   | .tuple as, .tuple bs =>
     as.length == bs.length &&
     (List.range as.length).all (fun i =>
       match ha : as[i]?, hb : bs[i]? with
       | some p, some q =>
         have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ha)
         have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hb)
         isSub p q
       | some _, none => true
       | none, _ => true)
   | .tuple as, .name y [] => anc "Array" y == some []
   | .tuple as, .name y [b] =>
     y == "Array" && (var "Array" 0).up &&
     (List.range as.length).all (fun i =>
       match ha : as[i]? with
       | some p =>
         have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ha)
         isSub p b
       | none => true)
   | .record fs, .record gs =>
     (fs.map (·.1)).all (fun k => (field gs k).isSome) &&
     (gs.map (·.1)).all (fun k =>
       match hq : field gs k with
       | some q =>
         have := sizeOf_field hq
         (match hp : field fs k with
          | some p =>
            have := sizeOf_field hp
            isSub p.2 q.2
          | none => true) &&
         (!(q.1 && lacks fs k) || isSub (.atom .nil) q.2)
       | none => true)
   | .record fs, .name y [] => anc "Hash" y == some []
   | .record fs, .name y [k, v] =>
     y == "Hash" && (var "Hash" 0).up && (var "Hash" 1).up &&
     (fs.isEmpty || isSub (.atom .key) k) &&
     (fs.map (·.1)).all (fun l =>
       match hp : field fs l with
       | some p =>
         have := sizeOf_field hp
         isSub p.2 v
       | none => true)
   | .name x as, .name y bs =>
     (match anc x y with
      | some ts =>
        ts.length == bs.length &&
        (List.range ts.length).all (fun i =>
          match ts[i]?, hb : bs[i]? with
          | some t, some q =>
            have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hb)
            have := sizeOf_inst as t
            (!(var y i).up || isSub (t.inst as) q) && (!(var y i).down || isSub q (t.inst as))
          | some _, none => true
          | none, _ => true)
      | none => false) ||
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
