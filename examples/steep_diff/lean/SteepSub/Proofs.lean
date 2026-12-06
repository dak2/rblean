import SteepSub.Basic

namespace SteepSub

variable (anc : String → String → Bool)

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

theorem isSub_proc_iff {req opt req' opt' : List Ty} {rest rest' : Option Ty} {r r' : Ty} :
    isSub anc (.proc req opt rest r) (.proc req' opt' rest' r') = true ↔
      req.length ≤ req'.length ∧
      (∀ i, (slot (req' ++ opt') rest' i).isSome → (slot (req ++ opt) rest i).isSome) ∧
      (∀ i u t, slot (req' ++ opt') rest' i = some u → slot (req ++ opt) rest i = some t →
        isSub anc u t = true) ∧
      isSub anc r r' = true := by
  rw [isSub]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.false_eq_true, or_false, false_or, decide_eq_true_eq]
  have hN : (req ++ opt).length ≤ (req ++ opt).length + (req' ++ opt').length := by omega
  have hN' : (req' ++ opt').length ≤ (req ++ opt).length + (req' ++ opt').length := by omega
  constructor
  · rintro ⟨⟨hl, hall⟩, hr⟩
    have key : ∀ i, (match hu : slot (req' ++ opt') rest' i, ht : slot (req ++ opt) rest i with
        | none, _ => true
        | some _, none => false
        | some u, some t => isSub anc u t) = true := by
      intro i
      have := hall (min i ((req ++ opt).length + (req' ++ opt').length)) (by omega)
      rwa [slot_min hN, slot_min hN'] at this
    refine ⟨hl, fun i hi => ?_, fun i u t hu ht => ?_, hr⟩
    · have := key i
      split at this <;> simp_all
    · have := key i
      split at this <;> simp_all
  · rintro ⟨hl, hs, ht, hr⟩
    refine ⟨⟨hl, fun i _ => ?_⟩, hr⟩
    split
    · rfl
    · rename_i h1 h2; have := hs i; simp_all
    · rename_i h1 h2; exact ht _ _ _ h1 h2

theorem Alg.isSub_eq_true {a b : Ty} (h : Alg anc a b) : isSub anc a b = true := by
  induction h with
  | proc hl hs _ _ ih ihr => exact (isSub_proc_iff anc).mpr ⟨hl, hs, ih, ihr⟩
  | _ => unfold SteepSub.isSub; simp_all

theorem Alg.of_isSub_aux : ∀ n a b, sizeOf a + sizeOf b < n →
    SteepSub.isSub anc a b = true → Alg anc a b := by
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
  · cases a <;> cases b <;> simp only [Bool.false_eq_true] at h
    case name.name x y => exact .name h
    case proc.proc req opt rest r req' opt' rest' r' =>
      obtain ⟨hl, hs, ht, hr⟩ := (isSub_proc_iff anc).mp h0
      simp at hn
      refine .proc hl hs (fun i u t hu ht' => ?_) (IH _ _ (by omega) hr)
      have := sizeOf_slot hu
      have := sizeOf_slot ht'
      exact IH _ _ (by omega) (ht i u t hu ht')

theorem Alg.of_isSub {a b : Ty} (h : SteepSub.isSub anc a b = true) : Alg anc a b :=
  Alg.of_isSub_aux anc _ a b (Nat.lt_succ_self _) h

/-! ## `Alg` is reflexive and transitive -/

theorem Alg.refl (hr : ∀ x, anc x x = true) : ∀ t, Alg anc t t
  | .top => .top
  | .bot => .bot
  | .name x => .name (hr x)
  | .union a b => .unionL (.unionR₁ (Alg.refl hr a)) (.unionR₂ (Alg.refl hr b))
  | .inter a b => .interR (.interL₁ (Alg.refl hr a)) (.interL₂ (Alg.refl hr b))
  | .proc req opt rest r => .proc (Nat.le_refl _) (fun _ h => h) (fun i u t hu ht => by
      have := sizeOf_slot hu
      rw [hu] at ht; cases ht; exact Alg.refl hr u) (Alg.refl hr r)
termination_by t => sizeOf t
decreasing_by all_goals simp_wf; omega

/-- Cut elimination, by induction on the size of the middle type. -/
theorem Alg.trans_aux (ht : ∀ x y z, anc x y = true → anc y z = true → anc x z = true) :
    ∀ n b, sizeOf b < n → ∀ {a c}, Alg anc a b → Alg anc b c → Alg anc a c := by
  intro n
  induction n with
  | zero => intro b hb; omega
  | succ n IH =>
    intro b hb a c h1 h2
    induction h1 generalizing c with
    | bot => exact .bot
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
    | @name x y hxy =>
      generalize hB : Ty.name y = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | name hyz => cases hB; exact .name (ht _ _ _ hxy hyz)
      | _ => cases hB
    | @proc req' opt' rest' req opt rest r r' hl₁ hs₁ ht₁ hr₁ _ _ =>
      generalize hB : Ty.proc req' opt' rest' r' = B at h2
      induction h2 with
      | top => exact .top
      | unionR₁ _ ih' => exact .unionR₁ (ih' hB)
      | unionR₂ _ ih' => exact .unionR₂ (ih' hB)
      | interR _ _ ih1 ih2 => exact .interR (ih1 hB) (ih2 hB)
      | proc hl₂ hs₂ ht₂ hr₂ =>
        cases hB
        simp at hb
        refine .proc (Nat.le_trans hl₁ hl₂) (fun i h => hs₁ i (hs₂ i h)) (fun i u t hu ht => ?_)
          (IH _ (by omega) hr₁ hr₂)
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hs₂ i (by simp [hu]))
        have := sizeOf_slot hm
        exact IH m (by omega) (ht₂ i u m hu hm) (ht₁ i m t hm ht)
      | _ => cases hB

theorem Alg.trans (ht : ∀ x y z, anc x y = true → anc y z = true → anc x z = true)
    {a b c : Ty} (h1 : Alg anc a b) (h2 : Alg anc b c) : Alg anc a c :=
  Alg.trans_aux anc ht _ b (Nat.lt_succ_self _) h1 h2

/-! ## `Sub` and `Alg` agree -/

theorem Alg.toSub {a b : Ty} (h : Alg anc a b) : Sub anc a b := by
  induction h with
  | top => exact .top
  | bot => exact .bot
  | name h => exact .name h
  | unionL _ _ ih1 ih2 => exact .unionL ih1 ih2
  | unionR₁ _ ih => exact .unionR₁ ih
  | unionR₂ _ ih => exact .unionR₂ ih
  | interL₁ _ ih => exact .interL₁ ih
  | interL₂ _ ih => exact .interL₂ ih
  | interR _ _ ih1 ih2 => exact .interR ih1 ih2
  | proc hl hs _ _ ih ihr => exact .proc hl hs ih ihr

theorem Sub.toAlg (hr : ∀ x, anc x x = true)
    (ht : ∀ x y z, anc x y = true → anc y z = true → anc x z = true)
    {a b : Ty} (h : Sub anc a b) : Alg anc a b := by
  induction h with
  | refl => exact Alg.refl anc hr _
  | trans _ _ ih1 ih2 => exact Alg.trans anc ht ih1 ih2
  | top => exact .top
  | bot => exact .bot
  | name h => exact .name h
  | unionL _ _ ih1 ih2 => exact .unionL ih1 ih2
  | unionR₁ _ ih => exact .unionR₁ ih
  | unionR₂ _ ih => exact .unionR₂ ih
  | interL₁ _ ih => exact .interL₁ ih
  | interL₂ _ ih => exact .interL₂ ih
  | interR _ _ ih1 ih2 => exact .interR ih1 ih2
  | proc hl hs _ _ ih ihr => exact .proc hl hs ih ihr

/-! ## Main results -/

section
variable (hr : ∀ x, anc x x = true)
  (ht : ∀ x y z, anc x y = true → anc y z = true → anc x z = true)
include hr ht

/-- The checker is sound and complete for the declarative rules. -/
theorem isSub_iff_Sub {a b : Ty} : isSub anc a b = true ↔ Sub anc a b :=
  ⟨fun h => (Alg.of_isSub anc h).toSub, fun h => (h.toAlg anc hr ht).isSub_eq_true⟩

end

theorem isSub_trans (ht : ∀ x y z, anc x y = true → anc y z = true → anc x z = true)
    {a b c : Ty} (h1 : isSub anc a b = true) (h2 : isSub anc b c = true) :
    isSub anc a c = true :=
  (Alg.trans anc ht (Alg.of_isSub anc h1) (Alg.of_isSub anc h2)).isSub_eq_true

theorem isSub_refl (hr : ∀ x, anc x x = true) (t : Ty) : isSub anc t t = true :=
  (Alg.refl anc hr t).isSub_eq_true

end SteepSub
