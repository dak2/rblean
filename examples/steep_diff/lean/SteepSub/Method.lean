import SteepSub.Proofs

namespace SteepSub

variable (anc : String → String → Option (List Arg)) (var : String → Nat → Variance)

/-- A method type `[X₀ < b₀, ...] body`: `.var i` in `body`, a proc, is `Xᵢ`. A `none` bound is no bound. -/
structure Method where
  bounds : List (Option String)
  body   : Ty
  deriving Repr, Inhabited

/-- The bound of type param `i`. -/
def bndOf (bs : List (Option String)) (i : Nat) : Option String :=
  bs[i]?.bind id

/-- Each param that `bs` bounds, `bs'` bounds by a subclass. -/
def BoundsSub (bs bs' : List (Option String)) : Prop :=
  ∀ i c, bndOf bs i = some c → ∃ c', bndOf bs' i = some c' ∧ isA anc c' c = true

/-- A method may replace another with the same number of type params, or with none,
when each of its bounds is wider and its body is a subtype under the other's bounds:
it must accept every type arg the other accepts. -/
def SubMethod (m m' : Method) : Prop :=
  (m.bounds = [] ∨ m.bounds.length = m'.bounds.length) ∧ BoundsSub anc m.bounds m'.bounds ∧
    Sub anc var (bndOf m'.bounds) m.body m'.body

/-- The checker for `SubMethod`. -/
def isSubMethod (m m' : Method) : Bool :=
  (m.bounds.isEmpty || m.bounds.length == m'.bounds.length) &&
  (List.range m.bounds.length).all (fun i =>
    match bndOf m.bounds i, bndOf m'.bounds i with
    | none, _ => true
    | some _, none => false
    | some c, some c' => isA anc c' c) &&
  isSub anc var (bndOf m'.bounds) m.body m'.body

theorem bndOf_ge {bs : List (Option String)} {i : Nat} (h : bs.length ≤ i) : bndOf bs i = none := by
  simp [bndOf, List.getElem?_eq_none h]

theorem bounds_iff {bs bs' : List (Option String)} :
    ((List.range bs.length).all (fun i =>
      match bndOf bs i, bndOf bs' i with
      | none, _ => true
      | some _, none => false
      | some c, some c' => isA anc c' c) = true) ↔ BoundsSub anc bs bs' := by
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i c hc
    have hi : i < bs.length := by
      rcases Nat.lt_or_ge i bs.length with hi | hi
      · exact hi
      · simp [bndOf_ge hi] at hc
    have := h i hi
    rw [hc] at this
    split at this
    · simp_all
    · simp_all
    · rename_i c₁ c' h1 h2; cases h1; exact ⟨c', h2, this⟩
  · intro h i _
    split
    · rfl
    · rename_i c h1 h2; obtain ⟨c', h3, _⟩ := h i c h1; simp_all
    · rename_i c c' h1 h2; obtain ⟨c'', h3, h4⟩ := h i c h1; rw [h2] at h3; cases h3; exact h4

theorem isA_trans (wf : Wf anc var) {x y z : String} (h₁ : isA anc x y = true) (h₂ : isA anc y z = true) :
    isA anc x z = true := by
  simp only [isA, Bool.or_eq_true, beq_iff_eq] at *
  rcases h₁ with rfl | h₁
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact .inr h₁
    · exact .inr (wf.comp h₁ h₂).1

/-- Narrowing: a subtyping still holds when each bound becomes a subclass. -/
theorem Alg.narrow (wf : Wf anc var)
    {bnd bnd' : Nat → Option String}
    (hn : ∀ i c, bnd i = some c → ∃ c', bnd' i = some c' ∧ isA anc c' c = true)
    {a b : Ty} (h : Alg anc var bnd a b) : Alg anc var bnd' a b := by
  induction h with
  | var => exact .var
  | atom => exact .atom
  | varUp hb _ ih =>
    obtain ⟨c', hb', hc⟩ := hn _ _ hb
    refine .varUp hb' ?_
    simp only [isA, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hc
    · exact ih
    · exact Alg.trans anc var bnd' wf (.name hc rfl (fun _ _ _ h => by simp at h) (fun _ _ _ h => by simp at h)) ih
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

section
variable (wf : Wf anc var)
include wf

theorem isSubMethod_iff_SubMethod {m m' : Method} : isSubMethod anc var m m' = true ↔ SubMethod anc var m m' := by
  simp only [isSubMethod, SubMethod, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq,
    bounds_iff, isSub_iff_Sub anc var _ wf, and_assoc]

theorem isSubMethod_trans {m₁ m₂ m₃ : Method}
    (h₁ : isSubMethod anc var m₁ m₂ = true) (h₂ : isSubMethod anc var m₂ m₃ = true) :
    isSubMethod anc var m₁ m₃ = true := by
  rw [isSubMethod_iff_SubMethod anc var wf] at *
  obtain ⟨hl₁, hb₁, hs₁⟩ := h₁
  obtain ⟨hl₂, hb₂, hs₂⟩ := h₂
  refine ⟨?_, fun i c hc => ?_, ?_⟩
  · rcases hl₁ with h | h
    · exact .inl h
    · rcases hl₂ with h' | h'
      · left; rw [h', List.length_nil, List.length_eq_zero_iff] at h; exact h
      · exact .inr (h.trans h')
  · obtain ⟨c₂, h₂, hc₂⟩ := hb₁ i c hc
    obtain ⟨c₃, h₃, hc₃⟩ := hb₂ i c₂ h₂
    exact ⟨c₃, h₃, isA_trans anc var wf hc₃ hc₂⟩
  · have a₁ := Alg.narrow anc var wf hb₂ (hs₁.toAlg anc var _ wf)
    exact (Alg.trans anc var _ wf a₁ (hs₂.toAlg anc var _ wf)).toSub

end

theorem isSubMethod_refl (m : Method) : isSubMethod anc var m m = true := by
  simp only [isSubMethod, Bool.and_eq_true, Bool.or_eq_true, beq_self_eq_true, or_true, true_and,
    isSub_refl anc var _, and_true]
  rw [bounds_iff]
  intro i c hc
  exact ⟨c, hc, by simp [isA]⟩

end SteepSub
