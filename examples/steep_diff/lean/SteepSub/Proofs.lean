import SteepSub.Basic

namespace SteepSub

variable (anc : String → String → Option (List Arg)) (var : String → Nat → Variance) (bnd : Nat → Option String)

/-! ## Slot helpers -/

theorem slot_ge {ps : List Ty} {rest : Option Ty} {i : Nat} (h : ps.length ≤ i) :
    slot ps rest i = rest := by
  simp [slot, List.getElem?_eq_none h]

theorem slot_min {ps : List Ty} {rest : Option Ty} {N : Nat} (h : ps.length ≤ N) (i : Nat) :
    slot ps rest (min i N) = slot ps rest i := by
  rcases Nat.le_total i N with hi | hi
  · rw [Nat.min_eq_left hi]
  · rw [Nat.min_eq_right hi, slot_ge h, slot_ge (Nat.le_trans h hi)]

/-! ## The checker decides `Alg` -/

theorem kslot_not_mem {ks : List (String × Ty)} {krest : Option Ty} {k : String}
    (h : k ∉ ks.map (·.1)) : kslot ks krest k = krest := by
  have : ks.find? (·.1 == k) = none := by
    rw [List.find?_eq_none]
    intro x hx hb
    exact h (List.mem_map.mpr ⟨x, hx, by simpa using hb⟩)
  simp [kslot, this]

theorem le_sum_of_mem {L : List String} {x : String} (hx : x ∈ L) :
    x.length ≤ (L.map String.length).sum := by
  induction L with
  | nil => cases hx
  | cons y L ih =>
    simp only [List.mem_cons] at hx
    simp only [List.map_cons, List.sum_cons]
    rcases hx with rfl | hx
    · omega
    · have := ih hx; omega

theorem exists_fresh (L : List String) : ∃ k, k ∉ L := by
  refine ⟨"".pushn 'a' ((L.map String.length).sum + 1), fun hk => ?_⟩
  have := le_sum_of_mem hk
  simp at this
  omega

/-- The keyword checks over named keywords and the `**` rests decide the rule's premises. -/
theorem kw_iff {kreq kopt kreq' kopt' : List (String × Ty)} {krest krest' : Option Ty}
    (P : Ty → Ty → Prop) :
    ((krest'.isSome → krest.isSome) ∧
      (∀ k ∈ (kreq ++ kopt ++ kreq' ++ kopt').map (·.1),
        ((kslot (kreq' ++ kopt') krest' k).isSome → (kslot (kreq ++ kopt) krest k).isSome) ∧
        ∀ u t, kslot (kreq' ++ kopt') krest' k = some u → kslot (kreq ++ kopt) krest k = some t → P u t) ∧
      (∀ u t, krest' = some u → krest = some t → P u t)) ↔
    ((∀ k, (kslot (kreq' ++ kopt') krest' k).isSome → (kslot (kreq ++ kopt) krest k).isSome) ∧
      (∀ k u t, kslot (kreq' ++ kopt') krest' k = some u → kslot (kreq ++ kopt) krest k = some t →
        P u t)) := by
  have hS' : ∀ k, k ∉ (kreq ++ kopt ++ kreq' ++ kopt').map (·.1) →
      kslot (kreq' ++ kopt') krest' k = krest' := fun k hk =>
    kslot_not_mem (fun h => hk (by simp only [List.map_append, List.mem_append] at h ⊢; rcases h with h | h <;> simp [h]))
  have hS : ∀ k, k ∉ (kreq ++ kopt ++ kreq' ++ kopt').map (·.1) →
      kslot (kreq ++ kopt) krest k = krest := fun k hk =>
    kslot_not_mem (fun h => hk (by simp only [List.map_append, List.mem_append] at h ⊢; rcases h with h | h <;> simp [h]))
  constructor
  · rintro ⟨hr, hL, ht⟩
    have key : ∀ k, ((kslot (kreq' ++ kopt') krest' k).isSome → (kslot (kreq ++ kopt) krest k).isSome) ∧
        ∀ u t, kslot (kreq' ++ kopt') krest' k = some u → kslot (kreq ++ kopt) krest k = some t →
          P u t := by
      intro k
      by_cases hk : k ∈ (kreq ++ kopt ++ kreq' ++ kopt').map (·.1)
      · exact hL k hk
      · rw [hS' k hk, hS k hk]; exact ⟨hr, ht⟩
    exact ⟨fun k => (key k).1, fun k => (key k).2⟩
  · rintro ⟨hs, ht⟩
    obtain ⟨k, hk⟩ := exists_fresh ((kreq ++ kopt ++ kreq' ++ kopt').map (·.1))
    refine ⟨?_, fun k _ => ⟨hs k, ht k⟩, ?_⟩
    · have := hs k; rwa [hS' k hk, hS k hk] at this
    · have := ht k; rwa [hS' k hk, hS k hk] at this

theorem isSub_proc_iff {req opt req' opt' : List Ty} {rest rest' : Option Ty}
    {kreq kopt kreq' kopt' : List (String × Ty)} {krest krest' : Option Ty}
    {blk blk' : Option (Bool × Ty)} {r r' : Ty} :
    isSub anc var bnd (.proc req opt rest kreq kopt krest blk r)
      (.proc req' opt' rest' kreq' kopt' krest' blk' r') = true ↔
      req.length ≤ req'.length ∧
      (∀ i, (slot (req' ++ opt') rest' i).isSome → (slot (req ++ opt) rest i).isSome) ∧
      (∀ i u t, slot (req' ++ opt') rest' i = some u → slot (req ++ opt) rest i = some t →
        isSub anc var bnd u t = true) ∧
      (∀ k, k ∈ kreq.map (·.1) → k ∈ kreq'.map (·.1)) ∧
      (∀ k, (kslot (kreq' ++ kopt') krest' k).isSome → (kslot (kreq ++ kopt) krest k).isSome) ∧
      (∀ k u t, kslot (kreq' ++ kopt') krest' k = some u → kslot (kreq ++ kopt) krest k = some t →
        isSub anc var bnd u t = true) ∧
      (blk.any (·.1) = true → blk'.any (·.1) = true) ∧
      (blk'.isSome → blk.isSome) ∧
      (∀ u t, blk' = some u → blk = some t → isSub anc var bnd u.2 t.2 = true) ∧
      isSub anc var bnd r r' = true := by
  rw [isSub.eq_def]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.false_eq_true, or_false, false_or, decide_eq_true_eq]
  have hN : (req ++ opt).length ≤ (req ++ opt).length + (req' ++ opt').length := by omega
  have hN' : (req' ++ opt').length ≤ (req ++ opt).length + (req' ++ opt').length := by omega
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hl, hall⟩, hreq⟩, hkw⟩, hkr⟩, hb1⟩, hb⟩, hr⟩
    have key : ∀ i, (match hu : slot (req' ++ opt') rest' i, ht : slot (req ++ opt) rest i with
        | none, _ => true
        | some _, none => false
        | some u, some t => isSub anc var bnd u t) = true := by
      intro i
      have := hall (min i ((req ++ opt).length + (req' ++ opt').length)) (by omega)
      rwa [slot_min hN, slot_min hN'] at this
    have r1 : krest'.isSome → krest.isSome := by
      intro h; split at hkr <;> simp_all
    have r3 : ∀ u t, krest' = some u → krest = some t → isSub anc var bnd u t = true := by
      intro u t hu ht; split at hkr <;> simp_all
    have r2 : ∀ k ∈ (kreq ++ kopt ++ kreq' ++ kopt').map (·.1),
        ((kslot (kreq' ++ kopt') krest' k).isSome → (kslot (kreq ++ kopt) krest k).isSome) ∧
        ∀ u t, kslot (kreq' ++ kopt') krest' k = some u → kslot (kreq ++ kopt) krest k = some t →
          isSub anc var bnd u t = true := by
      intro k hk
      have := hkw k hk
      constructor
      · intro h; split at this <;> simp_all
      · intro u t hu ht; split at this <;> simp_all
    obtain ⟨hks, hkt⟩ := (kw_iff (P := fun u t => isSub anc var bnd u t = true)).mp ⟨r1, r2, r3⟩
    have b1 : blk.any (·.1) = true → blk'.any (·.1) = true := by
      intro h; rcases hb1 with h1 | h1
      · simp [h] at h1
      · exact h1
    have b2 : blk'.isSome → blk.isSome := by
      intro h; split at hb <;> simp_all
    have b3 : ∀ u t, blk' = some u → blk = some t → isSub anc var bnd u.2 t.2 = true := by
      intro u t hu ht; split at hb <;> simp_all
    refine ⟨hl, fun i hi => ?_, fun i u t hu ht => ?_,
      fun k hk => by simpa [List.contains_iff_mem] using hreq k hk, hks, hkt, b1, b2, b3, hr⟩
    · have := key i
      clear hall hreq hkw hkr hb1 hb r1 r2 r3 hks hkt b1 b2 b3
      split at this <;> simp_all
    · have := key i
      clear hall hreq hkw hkr hb1 hb r1 r2 r3 hks hkt b1 b2 b3
      split at this <;> simp_all
  · rintro ⟨hl, hs, ht, hreq, hks, hkt, hb1, hb2, hb3, hr⟩
    obtain ⟨r1, r2, r3⟩ := (kw_iff (P := fun u t => isSub anc var bnd u t = true)).mpr ⟨hks, hkt⟩
    refine ⟨⟨⟨⟨⟨⟨⟨hl, fun i _ => ?_⟩, fun k hk => ?_⟩, fun k hk => ?_⟩, ?_⟩, ?_⟩, ?_⟩, hr⟩
    · clear r1 r2 r3 hks hkt hb1 hb2 hb3 hreq
      split
      · rfl
      · rename_i h1 h2; have := hs i; simp_all
      · rename_i h1 h2; exact ht _ _ _ h1 h2
    · simpa [List.contains_iff_mem] using hreq k hk
    · obtain ⟨a1, a2⟩ := r2 k hk
      clear r1 r2 r3 hks hkt hb1 hb2 hb3 hreq hs ht
      split
      · rfl
      · rename_i h1 h2; simp_all
      · rename_i h1 h2; exact a2 _ _ h1 h2
    · split
      · rfl
      · simp_all
      · simp_all
    · cases h : blk.any (·.1)
      · simp
      · exact Or.inr (hb1 h)
    · rcases hbk : blk' with _ | u
      · rfl
      · rcases hbs : blk with _ | t
        · simp [hbk, hbs] at hb2
        · exact hb3 _ _ hbk hbs

theorem isSub_name_iff {x y : String} {as bs : List Ty} :
    isSub anc var bnd (.name x as) (.name y bs) = true ↔
      (∃ ts, anc x y = some ts ∧ ts.length = bs.length ∧
        (∀ i t q, ts[i]? = some t → bs[i]? = some q → (var y i).up = true →
          isSub anc var bnd (t.inst as) q = true) ∧
        (∀ i t q, ts[i]? = some t → bs[i]? = some q → (var y i).down = true →
          isSub anc var bnd q (t.inst as) = true)) ∨
      (x = y ∧ as.length = bs.length ∧
        (∀ i p q, as[i]? = some p → bs[i]? = some q → (var x i).up = true → isSub anc var bnd p q = true) ∧
        (∀ i p q, as[i]? = some p → bs[i]? = some q → (var x i).down = true →
          isSub anc var bnd q p = true)) := by
  rw [isSub.eq_def]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.false_eq_true, or_false, false_or, beq_iff_eq]
  apply or_congr
  · cases anc x y with
    | none => simp
    | some ts =>
      simp only [Option.some.injEq, exists_eq_left', Bool.and_eq_true, List.all_eq_true,
        List.mem_range, beq_iff_eq]
      refine and_congr_right fun _ => ⟨fun h => ⟨fun i t q ht hq hv => ?_, fun i t q ht hq hv => ?_⟩,
        fun ⟨hu, hd⟩ i _ => ?_⟩
      all_goals first
        | have := h i (List.getElem?_eq_some_iff.mp ht).1
          split at this
          · rename_i h1 h2; rw [ht] at h1; rw [hq] at h2; cases h1; cases h2; simp_all
          · simp_all
          · simp_all
        | skip
      split
      · rename_i t q h1 h2
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        constructor
        · cases h : (var y i).up
          · exact Or.inl rfl
          · exact Or.inr (hu i t q h1 h2 h)
        · cases h : (var y i).down
          · exact Or.inl rfl
          · exact Or.inr (hd i t q h1 h2 h)
      · rfl
      · rfl
  constructor
  · rintro ⟨⟨rfl, hl⟩, hall⟩
    refine ⟨rfl, hl, fun i p q hp hq hv => ?_, fun i p q hp hq hv => ?_⟩
    all_goals
      have hi : i < as.length := by
        rcases Nat.lt_or_ge i as.length with h | h
        · exact h
        · simp [List.getElem?_eq_none h] at hp
      have := hall i hi
      split at this
      · rename_i h1 h2; rw [hp] at h1; rw [hq] at h2; cases h1; cases h2; simp_all
      · simp_all
      · simp_all
  · rintro ⟨rfl, hl, hu, hd⟩
    refine ⟨⟨rfl, hl⟩, fun i _ => ?_⟩
    split
    · rename_i p q h1 h2
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · cases h : (var x i).up
        · exact Or.inl rfl
        · exact Or.inr (hu i p q h1 h2 h)
      · cases h : (var x i).down
        · exact Or.inl rfl
        · exact Or.inr (hd i p q h1 h2 h)
    · rfl
    · rfl

/-- A type param is judged as its bound. -/
theorem isSub_var_name {i : Nat} {c y : String} {bs : List Ty} (hb : bnd i = some c) :
    isSub anc var bnd (.var i) (.name y bs) = isSub anc var bnd (.name c []) (.name y bs) := by
  rw [isSub.eq_def, isSub.eq_def anc var bnd (.name c [])]
  simp only [hb]
  cases bs <;> simp

theorem isSub_tuple_iff {as bs : List Ty} :
    isSub anc var bnd (.tuple as) (.tuple bs) = true ↔
      as.length = bs.length ∧
      ∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → isSub anc var bnd a b = true := by
  rw [isSub.eq_def]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.false_eq_true, or_false, false_or, beq_iff_eq]
  refine and_congr_right fun _ => ⟨fun h i a b ha hb => ?_, fun h i _ => ?_⟩
  · have := h i (List.getElem?_eq_some_iff.mp ha).1
    split at this <;> simp_all
  · split
    · rename_i h1 h2; exact h i _ _ h1 h2
    · rfl
    · rfl

theorem isSub_array_iff {as : List Ty} {y : String} {b : Ty} :
    isSub anc var bnd (.tuple as) (.name y [b]) = true ↔
      y = "Array" ∧ (var "Array" 0).up = true ∧
      ∀ (i : Nat) a, as[i]? = some a → isSub anc var bnd a b = true := by
  rw [isSub.eq_def]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.false_eq_true, or_false, false_or, beq_iff_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i a ha => ?_, fun h i _ => ?_⟩
  · have := h i (List.getElem?_eq_some_iff.mp ha).1
    split at this <;> simp_all
  · split
    · rename_i h1; exact h i _ h1
    · rfl

theorem field_mem {fs : List (String × Bool × Ty)} {k : String} :
    k ∈ fs.map (·.1) ↔ (field fs k).isSome := by
  simp [field, List.find?_isSome]

theorem isSub_record_iff {fs gs : List (String × Bool × Ty)} :
    isSub anc var bnd (.record fs) (.record gs) = true ↔
      (∀ k, (field fs k).isSome → (field gs k).isSome) ∧
      (∀ k p q, field fs k = some p → field gs k = some q → isSub anc var bnd p.2 q.2 = true) ∧
      (∀ k q, field gs k = some q → q.1 = true → lacks fs k = true →
        isSub anc var bnd (.atom .nil) q.2 = true) := by
  rw [isSub.eq_def]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, field_mem,
    Bool.false_eq_true, or_false, false_or]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun k p q hp hq => ?_, fun k q hq h1 h2 => ?_⟩,
    fun ⟨h1, h2⟩ k _ => ?_⟩
  · have := h k (by simp [hq])
    split at this
    · rename_i q' hq'
      rw [hq] at hq'; cases hq'
      have := (Bool.and_eq_true _ _ ▸ this).1
      split at this
      · rename_i p' hp'; rw [hp] at hp'; cases hp'; exact this
      · simp_all
    · simp_all
  · have := h k (by simp [hq])
    split at this
    · rename_i q' hq'
      rw [hq] at hq'; cases hq'
      have := (Bool.and_eq_true _ _ ▸ this).2
      rw [h1, h2] at this
      exact this
    · simp_all
  · split
    · rename_i q hq
      rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · split
        · rename_i p hp; exact h1 k p q hp hq
        · rfl
      · cases hc : (q.1 && lacks fs k)
        · rfl
        · simp only [Bool.and_eq_true] at hc
          exact h2 k q hq hc.1 hc.2
    · rfl

theorem isSub_hash_iff {fs : List (String × Bool × Ty)} {y : String} {k v : Ty} :
    isSub anc var bnd (.record fs) (.name y [k, v]) = true ↔
      y = "Hash" ∧ (var "Hash" 0).up = true ∧ (var "Hash" 1).up = true ∧
      (fs ≠ [] → isSub anc var bnd (.atom .key) k = true) ∧
      ∀ l p, field fs l = some p → isSub anc var bnd p.2 v = true := by
  rw [isSub.eq_def]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, field_mem,
    Bool.false_eq_true, or_false, false_or, beq_iff_eq, and_assoc, List.isEmpty_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr Classical.or_iff_not_imp_left ⟨fun h l p hp => ?_, fun h l _ => ?_⟩
  · have := h l (by simp [hp])
    split at this <;> simp_all
  · split
    · rename_i h1; exact h l _ h1
    · rfl

theorem isSub_var_of_name {i : Nat} {c : String} (hb : bnd i = some c) :
    ∀ t, isSub anc var bnd (.name c []) t = true → isSub anc var bnd (.var i) t = true
  | .name y bs, h => by rwa [isSub_var_name anc var bnd hb]
  | .union a b, h => by
    rw [isSub.eq_def] at h ⊢
    simp only [Bool.or_eq_true, Bool.false_eq_true, false_or, or_false] at h ⊢
    exact h.imp (isSub_var_of_name hb a) (isSub_var_of_name hb b)
  | .inter a b, h => by
    rw [isSub.eq_def] at h ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true, false_or, or_false] at h ⊢
    exact h.imp (isSub_var_of_name hb a) (isSub_var_of_name hb b)
  | .top, _ => by rw [isSub.eq_def]; simp
  | .bot, h | .atom _, h | .var _, h | .tuple _, h | .record _, h | .proc .., h => by
    rw [isSub.eq_def] at h; simp at h

theorem Alg.isSub_eq_true {a b : Ty} (h : Alg anc var bnd a b) : isSub anc var bnd a b = true := by
  induction h with
  | proc hl hs _ hk hks _ hb1 hb2 _ _ ih ihk ihb ihr =>
    exact (isSub_proc_iff anc var bnd).mpr ⟨hl, hs, ih, hk, hks, ihk, hb1, hb2, ihb, ihr⟩
  | name h hl _ _ ihu ihd => exact (isSub_name_iff anc var bnd).mpr (Or.inl ⟨_, h, hl, ihu, ihd⟩)
  | varUp hb _ ih => exact isSub_var_of_name anc var bnd hb _ ih
  | app hl _ _ ihu ihd => exact (isSub_name_iff anc var bnd).mpr (Or.inr ⟨rfl, hl, ihu, ihd⟩)
  | tuple hl _ ih => exact (isSub_tuple_iff anc var bnd).mpr ⟨hl, ih⟩
  | array hv _ ih => exact (isSub_array_iff anc var bnd).mpr ⟨rfl, hv, ih⟩
  | record hk _ _ ih1 ih2 => exact (isSub_record_iff anc var bnd).mpr ⟨hk, ih1, ih2⟩
  | hash h0 h1 _ _ ihk ihv => exact (isSub_hash_iff anc var bnd).mpr ⟨rfl, h0, h1, ihk, ihv⟩
  | _ => unfold SteepSub.isSub; simp_all

theorem Alg.of_isSub_aux : ∀ n a b, sizeOf a + sizeOf b < n →
    SteepSub.isSub anc var bnd a b = true → Alg anc var bnd a b := by
  intro n
  induction n with
  | zero => intro a b hn; omega
  | succ n IH =>
  intro a b hn h0
  have h := h0
  unfold SteepSub.isSub at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · cases b <;> first | exact .top | simp at h
  · cases a <;> first | exact .bot | simp at h
  · cases a with
    | union a₁ a₂ =>
      simp only [Bool.and_eq_true] at h
      exact .unionL (IH _ _ (by simp at hn; omega) h.1) (IH _ _ (by simp at hn; omega) h.2)
    | inter a₁ a₂ =>
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · exact .interL₁ (IH _ _ (by simp at hn; omega) h)
      · exact .interL₂ (IH _ _ (by simp at hn; omega) h)
    | _ => simp at h
  · cases b with
    | union b₁ b₂ =>
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · exact .unionR₁ (IH _ _ (by simp at hn; omega) h)
      · exact .unionR₂ (IH _ _ (by simp at hn; omega) h)
    | inter b₁ b₂ =>
      simp only [Bool.and_eq_true] at h
      exact .interR (IH _ _ (by simp at hn; omega) h.1) (IH _ _ (by simp at hn; omega) h.2)
    | _ => simp at h
  · cases a <;> cases b <;> try simp only [Bool.false_eq_true] at h
    case var.var i j => simp at h; subst h; exact .var
    case var.name i y bs =>
      cases hb : bnd i with
      | none => simp [hb] at h
      | some c =>
        rw [isSub_var_name anc var bnd hb] at h0
        simp at hn
        refine .varUp hb ?_
        rcases (isSub_name_iff anc var bnd).mp h0 with ⟨ts, hxy, hl, hu, hd⟩ | ⟨rfl, hl, _, _⟩
        · refine .name hxy hl (fun i t q ht hq hv => ?_) (fun i t q ht hq hv => ?_)
          all_goals
            have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hq)
            have : sizeOf (t.inst []) ≤ 2 := sizeOf_inst [] t
          · exact IH _ _ (by omega) (hu i t q ht hq hv)
          · exact IH _ _ (by omega) (hd i t q ht hq hv)
        · exact .app hl (fun _ _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
    case atom.atom x y => simp at h; subst h; exact .atom
    case atom.name x y bs =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨rfl, h⟩ := h
      exact .atomUp h
    case tuple.tuple as bs =>
      simp at hn
      obtain ⟨hl, ht⟩ := (isSub_tuple_iff anc var bnd).mp h0
      refine .tuple hl fun i a b ha hb => ?_
      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ha)
      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hb)
      exact IH _ _ (by omega) (ht i a b ha hb)
    case tuple.name as y bs =>
      match bs, h, h0, hn with
      | [], h, _, _ => exact .tupleUp (by simpa using h)
      | [b], _, h0, hn =>
        simp at hn
        obtain ⟨rfl, hv, ht⟩ := (isSub_array_iff anc var bnd).mp h0
        refine .array hv fun i a ha => ?_
        have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ha)
        exact IH _ _ (by omega) (ht i a ha)
      | _ :: _ :: _, h, _, _ => simp at h
    case record.record fs gs =>
      simp at hn
      obtain ⟨hk, h1, h2⟩ := (isSub_record_iff anc var bnd).mp h0
      refine .record hk (fun k p q hp hq => ?_) (fun k q hq hr hm => ?_)
      · have := sizeOf_field hp
        have := sizeOf_field hq
        exact IH _ _ (by omega) (h1 k p q hp hq)
      · have := sizeOf_field hq
        exact IH _ _ (by simp; omega) (h2 k q hq hr hm)
    case record.name fs y bs =>
      match bs, h, h0, hn with
      | [], h, _, _ => exact .recordUp (by simpa using h)
      | [_], h, _, _ => simp at h
      | [k, v], _, h0, hn =>
        simp at hn
        obtain ⟨rfl, hk, hv, h1, h2⟩ := (isSub_hash_iff anc var bnd).mp h0
        refine .hash hk hv (fun hne => ?_) (fun l p hp => ?_)
        · have : 0 < sizeOf v := by cases v <;> simp <;> omega
          exact IH _ _ (by cases fs <;> simp at *; omega) (h1 hne)
        · have := sizeOf_field hp
          exact IH _ _ (by omega) (h2 l p hp)
      | _ :: _ :: _ :: _, h, _, _ => simp at h
    case name.name x as y bs =>
      simp at hn
      rcases (isSub_name_iff anc var bnd).mp h0 with ⟨ts, hxy, hl, hu, hd⟩ | ⟨rfl, hl, hu, hd⟩
      · refine .name hxy hl (fun i t q ht hq hv => ?_) (fun i t q ht hq hv => ?_)
        all_goals
          have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hq)
          have := sizeOf_inst as t
        · exact IH _ _ (by omega) (hu i t q ht hq hv)
        · exact IH _ _ (by omega) (hd i t q ht hq hv)
      · refine .app hl (fun i p q hp hq hv => ?_) (fun i p q hp hq hv => ?_)
        all_goals
          have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hp)
          have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hq)
        · exact IH _ _ (by omega) (hu i p q hp hq hv)
        · exact IH _ _ (by omega) (hd i p q hp hq hv)
    case proc.proc req opt rest kreq kopt krest blk r req' opt' rest' kreq' kopt' krest' blk' r' =>
      obtain ⟨hl, hs, ht, hk, hks, hkt, hb1, hb2, hbt, hr⟩ := (isSub_proc_iff anc var bnd).mp h0
      simp at hn
      refine .proc hl hs (fun i u t hu ht' => ?_) hk hks (fun k u t hu ht' => ?_) hb1 hb2
        (fun u t hu ht' => ?_) (IH _ _ (by omega) hr)
      · have := sizeOf_slot hu
        have := sizeOf_slot ht'
        exact IH _ _ (by omega) (ht i u t hu ht')
      · have := sizeOf_kslot hu
        have := sizeOf_kslot ht'
        exact IH _ _ (by omega) (hkt k u t hu ht')
      · subst hu ht'
        have : sizeOf u.2 < sizeOf u := by cases u; simp
        have : sizeOf t.2 < sizeOf t := by cases t; simp
        exact IH _ _ (by simp at hn; omega) (hbt _ _ rfl rfl)

theorem Alg.of_isSub {a b : Ty} (h : SteepSub.isSub anc var bnd a b = true) : Alg anc var bnd a b :=
  Alg.of_isSub_aux anc var bnd _ a b (Nat.lt_succ_self _) h

/-! ## `Alg` is reflexive and transitive -/

theorem Alg.refl : ∀ t, Alg anc var bnd t t
  | .top => .top
  | .bot => .bot
  | .var _ => .var
  | .atom _ => .atom
  | .tuple as => .tuple rfl (fun i p q hp hq => by
        have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hp)
        rw [hp] at hq; cases hq; exact Alg.refl p)
  | .record fs => .record (fun _ h => h)
      (fun k p q hp hq => by
        have := sizeOf_field hp
        rw [hp] at hq; cases hq; exact Alg.refl p.2)
      (fun k q hq h1 h2 => by simp [lacks, hq, h1] at h2)
  | .name x as => .app rfl
      (fun i p q hp hq _ => by
        have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hp)
        rw [hp] at hq; cases hq; exact Alg.refl p)
      (fun i p q hp hq _ => by
        have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hp)
        rw [hp] at hq; cases hq; exact Alg.refl p)
  | .union a b => .unionL (.unionR₁ (Alg.refl a)) (.unionR₂ (Alg.refl b))
  | .inter a b => .interR (.interL₁ (Alg.refl a)) (.interL₂ (Alg.refl b))
  | .proc req opt rest kreq kopt krest blk r => .proc (Nat.le_refl _) (fun _ h => h)
      (fun i u t hu ht => by
        have := sizeOf_slot hu
        rw [hu] at ht; cases ht; exact Alg.refl u)
      (fun _ h => h) (fun _ h => h)
      (fun k u t hu ht => by
        have := sizeOf_kslot hu
        rw [hu] at ht; cases ht; exact Alg.refl u)
      id id
      (fun u t hu ht => by
        have : sizeOf u.2 < sizeOf blk := by rw [hu]; cases u; simp; omega
        rw [hu] at ht; cases ht; exact Alg.refl u.2)
      (Alg.refl r)
termination_by t => sizeOf t
decreasing_by all_goals simp_wf; omega

variable {anc var} in
theorem Wf.isA_trans (wf : Wf anc var) {x y z : String} {us : List Arg}
    (hx : x ∈ ["Array", "Hash", "NilClass", "Symbol"]) (hxy : isA anc x y = true) (hyz : anc y z = some us) :
    us = [] ∧ isA anc x z = true := by
  simp only [isA, Bool.or_eq_true, beq_iff_eq] at hxy ⊢
  rcases hxy with rfl | hxy
  · cases wf.leaf hx hyz; exact ⟨rfl, .inr hyz⟩
  · obtain ⟨hxz, _⟩ := wf.comp hxy hyz
    have := wf.leaf hx hxz
    rw [this] at hxz
    exact ⟨by simpa using this, .inr hxz⟩

/-- Cut elimination, by induction on the size of the middle type. -/
theorem Alg.trans_aux (wf : Wf anc var) :
    ∀ n b, sizeOf b < n → ∀ {a c}, Alg anc var bnd a b → Alg anc var bnd b c → Alg anc var bnd a c := by
  intro n
  induction n with
  | zero => intro b hb; omega
  | succ n IH =>
    intro b hb a c h1 h2
    induction h1 generalizing c with
    | bot => exact .bot
    | var => exact h2
    | atom => exact h2
    | varUp hc _ ih => exact .varUp hc (ih hb h2)
    | unionL _ _ ih1 ih2 => exact .unionL (ih1 hb h2) (ih2 hb h2)
    | interL₁ _ ih => exact .interL₁ (ih hb h2)
    | interL₂ _ ih => exact .interL₂ (ih hb h2)
    | top =>
      generalize hB : Ty.top = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih => exact .unionR₁ (ih hB)
      | unionR₂ _ ih => exact .unionR₂ (ih hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | _ => cases hB
    | @unionR₁ a b₁ b₂ h ih =>
      generalize hB : Ty.union b₁ b₂ = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | unionL h' _ =>
        cases hB; exact IH b₁ (by simp at hb; omega) h h'
      | _ => cases hB
    | @unionR₂ a b₂ b₁ h ih =>
      generalize hB : Ty.union b₁ b₂ = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | unionL _ h' =>
        cases hB; exact IH b₂ (by simp at hb; omega) h h'
      | _ => cases hB
    | @interR a b₁ b₂ ha hb' _ _ =>
      generalize hB : Ty.inter b₁ b₂ = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | interL₁ h' =>
        cases hB; exact IH b₁ (by simp at hb; omega) ha h'
      | interL₂ h' =>
        cases hB; exact IH b₂ (by simp at hb; omega) hb' h'
      | _ => cases hB
    | @name x y ts bs as hxy hl₁ hu₁ hd₁ _ _ =>
      generalize hB : Ty.name y bs = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | @name _ z us cs _ hyz hl₂ hu₂ hd₂ =>
        cases hB
        simp at hb
        obtain ⟨hxz, hrange⟩ := wf.comp hxy hyz
        refine .name hxz (by simp [hl₂]) (fun j t c ht hc hv => ?_) (fun j t c ht hc hv => ?_)
        all_goals
          rw [List.getElem?_map, Option.map_eq_some_iff] at ht
          obtain ⟨u, hu, rfl⟩ := ht
          cases u with
          | const c' => first | exact hu₂ j _ c hu hc hv | exact hd₂ j _ c hu hc hv
          | param i =>
            have hi := hrange i (List.mem_of_getElem? hu)
            have ht := List.getElem?_eq_getElem hi
            have hm := List.getElem?_eq_getElem (hl₁ ▸ hi)
            have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hm)
            have hmono := wf.mono hyz hu
            simp only [Arg.subst, ht, Option.getD_some]
            first
            | have h := hu₂ j _ c hu hc hv
              simp only [Arg.inst, hm, Option.getD_some] at h
              exact IH _ (by omega) (hu₁ i _ _ ht hm (hmono.1 hv)) h
            | have h := hd₂ j _ c hu hc hv
              simp only [Arg.inst, hm, Option.getD_some] at h
              exact IH _ (by omega) h (hd₁ i _ _ ht hm (hmono.2 hv))
      | app hl₂ hu₂ hd₂ =>
        cases hB
        simp at hb
        refine .name hxy (hl₁.trans hl₂) (fun i t c ht hc hv => ?_) (fun i t c ht hc hv => ?_)
        all_goals
          have hm := List.getElem?_eq_getElem (hl₁ ▸ (List.getElem?_eq_some_iff.mp ht).1)
          have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hm)
        · exact IH _ (by omega) (hu₁ i t _ ht hm hv) (hu₂ i _ c hm hc hv)
        · exact IH _ (by omega) (hd₂ i _ c hm hc hv) (hd₁ i t _ ht hm hv)
      | _ => cases hB
    | @atomUp y x hxy =>
      generalize hB : Ty.name y [] = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | @name _ _ us cs _ hyz hl =>
        cases hB
        obtain ⟨rfl, h⟩ := wf.isA_trans (by cases x <;> simp [Atom.cls]) hxy hyz
        cases cs with
        | nil => exact .atomUp h
        | cons => simp at hl
      | @app _ cs _ hl =>
        cases hB
        cases cs with
        | nil => exact .atomUp hxy
        | cons => simp at hl
      | _ => cases hB
    | @tupleUp y as hxy =>
      generalize hB : Ty.name y [] = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | @name _ _ us cs _ hyz hl =>
        cases hB
        obtain ⟨hxz, _⟩ := wf.comp hxy hyz
        have := wf.leaf (by simp) hxz
        rw [this] at hxz
        cases cs with
        | nil => exact .tupleUp hxz
        | cons => simp_all
      | @app _ cs _ hl =>
        cases hB
        cases cs with
        | nil => exact .tupleUp hxy
        | cons => simp at hl
      | _ => cases hB
    | @recordUp y fs hxy =>
      generalize hB : Ty.name y [] = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | @name _ _ us cs _ hyz hl =>
        cases hB
        obtain ⟨hxz, _⟩ := wf.comp hxy hyz
        have := wf.leaf (by simp) hxz
        rw [this] at hxz
        cases cs with
        | nil => exact .recordUp hxz
        | cons => simp_all
      | @app _ cs _ hl =>
        cases hB
        cases cs with
        | nil => exact .recordUp hxy
        | cons => simp at hl
      | _ => cases hB
    | @tuple as bs hl₁ ht₁ _ =>
      generalize hB : Ty.tuple bs = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | tupleUp h => cases hB; exact .tupleUp h
      | array hv h' =>
        cases hB
        simp at hb
        refine .array hv fun i a ha => ?_
        have hi := hl₁ ▸ (List.getElem?_eq_some_iff.mp ha).1
        have hm := List.getElem?_eq_getElem hi
        have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hm)
        exact IH _ (by omega) (ht₁ i a _ ha hm) (h' i _ hm)
      | tuple hl₂ ht₂ =>
        cases hB
        simp at hb
        refine .tuple (hl₁.trans hl₂) fun i a c ha hc => ?_
        have hi := hl₁ ▸ (List.getElem?_eq_some_iff.mp ha).1
        have hm := List.getElem?_eq_getElem hi
        have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hm)
        exact IH _ (by omega) (ht₁ i a _ ha hm) (ht₂ i _ c hm hc)
      | _ => cases hB
    | @array as b hv ht₁ _ =>
      generalize hB : Ty.name "Array" [b] = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | @name _ _ us cs _ h hl =>
        cases hB
        cases wf.leaf (by simp) h
        cases cs with
        | nil => exact .tupleUp h
        | cons => simp at hl
      | @app _ cs _ hl hu _ =>
        cases hB
        simp at hb
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hl.symm
        exact .array hv fun i a ha =>
          IH b (by omega) (ht₁ i a ha) (hu 0 b c rfl rfl hv)
      | _ => cases hB
    | @record fs gs hk₁ h₁ hn₁ _ _ =>
      generalize hB : Ty.record gs = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | recordUp h => cases hB; exact .recordUp h
      | hash h0 h1 hk hv =>
        cases hB
        simp at hb
        refine .hash h0 h1 (fun hne => hk ?_) (fun l p hp => ?_)
        · rintro rfl
          obtain ⟨f, _, rfl⟩ := List.exists_cons_of_ne_nil hne
          have := hk₁ f.1 (by simp [field])
          simp [field] at this
        · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hk₁ l (by simp [hp]))
          have := sizeOf_field hq
          exact IH _ (by omega) (h₁ l p q hp hq) (hv l q hq)
      | record hk₂ h₂ hn₂ =>
        cases hB
        simp at hb
        refine .record (fun k h => hk₂ k (hk₁ k h)) (fun k p r hp hr => ?_) (fun k r hr h1 h2 => ?_)
        · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hk₁ k (by simp [hp]))
          have := sizeOf_field hq
          exact IH _ (by omega) (h₁ k p q hp hq) (h₂ k q r hq hr)
        · cases hl : lacks gs k
          · obtain ⟨q, hq, hq1⟩ : ∃ q, field gs k = some q ∧ q.1 = true := by
              cases hq : field gs k <;> simp_all [lacks]
            have := sizeOf_field hq
            exact IH _ (by omega) (hn₁ k q hq hq1 h2) (h₂ k q r hq hr)
          · exact hn₂ k r hr h1 hl
      | _ => cases hB
    | @hash fs k v h0 h1 hk hv _ _ =>
      generalize hB : Ty.name "Hash" [k, v] = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | @name _ _ us cs _ h hl =>
        cases hB
        cases wf.leaf (by simp) h
        cases cs with
        | nil => exact .recordUp h
        | cons => simp at hl
      | @app _ cs _ hl hu _ =>
        cases hB
        simp at hb
        obtain ⟨k', v', rfl⟩ : ∃ k' v', cs = [k', v'] := by
          match cs, hl with
          | [k', v'], _ => exact ⟨k', v', rfl⟩
        exact .hash h0 h1 (fun hne => IH k (by omega) (hk hne) (hu 0 k k' rfl rfl h0))
          (fun l p hp => IH v (by omega) (hv l p hp) (hu 1 v v' rfl rfl h1))
      | _ => cases hB
    | @app as bs x hl₁ hu₁ hd₁ _ _ =>
      generalize hB : Ty.name x bs = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | name hyz hl₂ hu₂ hd₂ =>
        cases hB
        simp at hb
        refine .name hyz hl₂ (fun j t c ht hc hv => ?_) (fun j t c ht hc hv => ?_)
        all_goals
          cases t with
          | const c' => first | exact hu₂ j _ c ht hc hv | exact hd₂ j _ c ht hc hv
          | param i =>
            have hmono := wf.mono hyz ht
            rcases Nat.lt_or_ge i as.length with hi | hi
            · have hp := List.getElem?_eq_getElem hi
              have hm := List.getElem?_eq_getElem (hl₁ ▸ hi)
              have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hm)
              first
              | have h := hu₂ j _ c ht hc hv
                simp only [Arg.inst, hm, hp, Option.getD_some] at h ⊢
                exact IH _ (by omega) (hu₁ i _ _ hp hm (hmono.1 hv)) h
              | have h := hd₂ j _ c ht hc hv
                simp only [Arg.inst, hm, hp, Option.getD_some] at h ⊢
                exact IH _ (by omega) h (hd₁ i _ _ hp hm (hmono.2 hv))
            · have h1 : (Arg.param i).inst as = .top := by simp [Arg.inst, List.getElem?_eq_none hi]
              have h2 : (Arg.param i).inst bs = .top := by simp [Arg.inst, List.getElem?_eq_none (hl₁ ▸ hi)]
              rw [h1, ← h2]
              first | exact hu₂ j _ c ht hc hv | exact hd₂ j _ c ht hc hv
      | app hl₂ hu₂ hd₂ =>
        cases hB
        simp at hb
        refine .app (hl₁.trans hl₂) (fun i p q hp hq hv => ?_) (fun i p q hp hq hv => ?_)
        all_goals
          obtain ⟨m, hm⟩ : ∃ m, bs[i]? = some m := by
            have : i < bs.length := by
              rcases Nat.lt_or_ge i bs.length with h | h
              · exact h
              · simp [List.getElem?_eq_none (hl₁ ▸ h)] at hp
            exact ⟨_, List.getElem?_eq_getElem this⟩
          have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hm)
        · exact IH m (by omega) (hu₁ i p m hp hm hv) (hu₂ i m q hm hq hv)
        · exact IH m (by omega) (hd₂ i m q hm hq hv) (hd₁ i p m hp hm hv)
      | _ => cases hB
    | @proc req' opt' rest' req opt rest kreq' kopt' krest' kreq kopt krest blk' blk r r'
        hl₁ hs₁ ht₁ hk₁ hks₁ hkt₁ hb₁ hbs₁ hbt₁ hr₁ _ _ _ _ =>
      generalize hB : Ty.proc req' opt' rest' kreq' kopt' krest' blk' r' = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | proc hl₂ hs₂ ht₂ hk₂ hks₂ hkt₂ hb₂ hbs₂ hbt₂ hr₂ =>
        cases hB
        simp at hb
        refine .proc (Nat.le_trans hl₁ hl₂) (fun i h => hs₁ i (hs₂ i h)) (fun i u t hu ht => ?_)
          (fun k h => hk₂ k (hk₁ k h)) (fun k h => hks₁ k (hks₂ k h)) (fun k u t hu ht => ?_)
          (fun h => hb₂ (hb₁ h)) (fun h => hbs₁ (hbs₂ h)) (fun u t hu ht => ?_)
          (IH _ (by omega) hr₁ hr₂)
        · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hs₂ i (by simp [hu]))
          have := sizeOf_slot hm
          exact IH m (by omega) (ht₂ i u m hu hm) (ht₁ i m t hm ht)
        · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hks₂ k (by simp [hu]))
          have := sizeOf_kslot hm
          exact IH m (by omega) (hkt₂ k u m hu hm) (hkt₁ k m t hm ht)
        · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hbs₂ (by simp [hu]))
          have : sizeOf m.2 < sizeOf blk' := by subst hm; cases m; simp; omega
          exact IH m.2 (by omega) (hbt₂ u m hu hm) (hbt₁ m t hm ht)
      | _ => cases hB

theorem Alg.trans (wf : Wf anc var)
    {a b c : Ty} (h1 : Alg anc var bnd a b) (h2 : Alg anc var bnd b c) : Alg anc var bnd a c :=
  Alg.trans_aux anc var bnd wf _ b (Nat.lt_succ_self _) h1 h2

/-! ## `Sub` and `Alg` agree -/

theorem Alg.toSub {a b : Ty} (h : Alg anc var bnd a b) : Sub anc var bnd a b := by
  induction h with
  | var => exact .refl
  | atom => exact .refl
  | varUp hb _ ih => exact .varUp hb ih
  | top => exact .top
  | bot => exact .bot
  | name h hl _ _ ihu ihd => exact .name h hl ihu ihd
  | atomUp h => exact .atomUp h
  | tuple hl _ ih => exact .tuple hl ih
  | array hv _ ih => exact .array hv ih
  | tupleUp h => exact .tupleUp h
  | record hk _ _ ih1 ih2 => exact .record hk ih1 ih2
  | hash h0 h1 _ _ ihk ihv => exact .hash h0 h1 ihk ihv
  | recordUp h => exact .recordUp h
  | app hl _ _ ihu ihd => exact .app hl ihu ihd
  | unionL _ _ ih1 ih2 => exact .unionL ih1 ih2
  | unionR₁ _ ih => exact .unionR₁ ih
  | unionR₂ _ ih => exact .unionR₂ ih
  | interL₁ _ ih => exact .interL₁ ih
  | interL₂ _ ih => exact .interL₂ ih
  | interR _ _ ih1 ih2 => exact .interR ih1 ih2
  | proc hl hs _ hk hks _ hb1 hb2 _ _ ih ihk ihb ihr => exact .proc hl hs ih hk hks ihk hb1 hb2 ihb ihr

theorem Sub.toAlg (wf : Wf anc var)
    {a b : Ty} (h : Sub anc var bnd a b) : Alg anc var bnd a b := by
  induction h with
  | refl => exact Alg.refl anc var bnd _
  | trans _ _ ih1 ih2 => exact Alg.trans anc var bnd wf ih1 ih2
  | varUp hb _ ih => exact .varUp hb ih
  | top => exact .top
  | bot => exact .bot
  | name h hl _ _ ihu ihd => exact .name h hl ihu ihd
  | atomUp h => exact .atomUp h
  | tuple hl _ ih => exact .tuple hl ih
  | array hv _ ih => exact .array hv ih
  | tupleUp h => exact .tupleUp h
  | record hk _ _ ih1 ih2 => exact .record hk ih1 ih2
  | hash h0 h1 _ _ ihk ihv => exact .hash h0 h1 ihk ihv
  | recordUp h => exact .recordUp h
  | app hl _ _ ihu ihd => exact .app hl ihu ihd
  | unionL _ _ ih1 ih2 => exact .unionL ih1 ih2
  | unionR₁ _ ih => exact .unionR₁ ih
  | unionR₂ _ ih => exact .unionR₂ ih
  | interL₁ _ ih => exact .interL₁ ih
  | interL₂ _ ih => exact .interL₂ ih
  | interR _ _ ih1 ih2 => exact .interR ih1 ih2
  | proc hl hs _ hk hks _ hb1 hb2 _ _ ih ihk ihb ihr => exact .proc hl hs ih hk hks ihk hb1 hb2 ihb ihr

/-! ## Main results -/

section
variable (wf : Wf anc var)
include wf

/-- The checker is sound and complete for the declarative rules. -/
theorem isSub_iff_Sub {a b : Ty} : isSub anc var bnd a b = true ↔ Sub anc var bnd a b :=
  ⟨fun h => (Alg.of_isSub anc var bnd h).toSub, fun h => (h.toAlg anc var bnd wf).isSub_eq_true⟩

end

theorem isSub_trans (wf : Wf anc var)
    {a b c : Ty} (h1 : isSub anc var bnd a b = true) (h2 : isSub anc var bnd b c = true) :
    isSub anc var bnd a c = true :=
  (Alg.trans anc var bnd wf (Alg.of_isSub anc var bnd h1) (Alg.of_isSub anc var bnd h2)).isSub_eq_true

theorem isSub_refl (t : Ty) : isSub anc var bnd t t = true :=
  (Alg.refl anc var bnd t).isSub_eq_true

end SteepSub
