module

public import Eppdc.Matchings.Choices

/-!
# Suppressing a link (Lemma `lem:link`)

Ports `S₁`, `S₂` with artificial ports `p₁ : S₁`, `p₂ : S₂`.  The remaining ports are
`LinkPorts p₁ p₂ = {x // x ≠ p₁} ⊕ {y // y ≠ p₂}`.

* `PerfMatching.splice p₁ p₂ A₁ A₂`: the pairs of `A₁` and `A₂` that avoid `p₁`, `p₂`,
  together with the pair `{A₁.mate p₁, A₂.mate p₂}`.
* `PerfMatching.addLink M`: the exterior matching `M` together with the artificial link
  `{p₁, p₂}`.
-/

@[expose] public section

namespace Eppdc

variable {S₁ S₂ : Type*}

/-- The ports that remain after the artificial ports `p₁` and `p₂` are removed. -/
abbrev LinkPorts (p₁ : S₁) (p₂ : S₂) : Type _ := {x : S₁ // x ≠ p₁} ⊕ {y : S₂ // y ≠ p₂}

/-- The inclusion of the remaining ports. -/
def LinkPorts.incl {p₁ : S₁} {p₂ : S₂} : LinkPorts p₁ p₂ → S₁ ⊕ S₂ :=
  Sum.map Subtype.val Subtype.val

namespace LinkPorts

variable {p₁ : S₁} {p₂ : S₂}

@[simp] theorem incl_inl (x : {x : S₁ // x ≠ p₁}) :
    incl (p₂ := p₂) (Sum.inl x) = Sum.inl x.1 := rfl

@[simp] theorem incl_inr (y : {y : S₂ // y ≠ p₂}) :
    incl (p₁ := p₁) (Sum.inr y) = Sum.inr y.1 := rfl

theorem incl_injective : Function.Injective (incl : LinkPorts p₁ p₂ → S₁ ⊕ S₂) :=
  Subtype.val_injective.sumMap Subtype.val_injective

theorem incl_ne_left (z : LinkPorts p₁ p₂) : incl z ≠ Sum.inl p₁ := by
  rcases z with ⟨x, hx⟩ | y
  · simpa using hx
  · simp

theorem incl_ne_right (z : LinkPorts p₁ p₂) : incl z ≠ Sum.inr p₂ := by
  rcases z with x | ⟨y, hy⟩
  · simp
  · simpa using hy

/-- Every port is artificial or a remaining port. -/
theorem cases_incl (p₁ : S₁) (p₂ : S₂) (z : S₁ ⊕ S₂) :
    z = Sum.inl p₁ ∨ z = Sum.inr p₂ ∨ ∃ w : LinkPorts p₁ p₂, incl w = z := by
  rcases z with x | y
  · by_cases h : x = p₁
    · exact Or.inl (h ▸ rfl)
    · exact Or.inr (Or.inr ⟨Sum.inl ⟨x, h⟩, rfl⟩)
  · by_cases h : y = p₂
    · exact Or.inr (Or.inl (h ▸ rfl))
    · exact Or.inr (Or.inr ⟨Sum.inr ⟨y, h⟩, rfl⟩)

end LinkPorts

namespace PerfMatching

open LinkPorts

variable {p₁ : S₁} {p₂ : S₂}

open Classical in
/-- The spliced matching of `lem:link`: the pairs of `A₁` and `A₂` other than those of the
artificial ports `p₁` and `p₂`, together with the pair `{A₁.mate p₁, A₂.mate p₂}`. -/
noncomputable def splice (p₁ : S₁) (p₂ : S₂) (A₁ : PerfMatching S₁) (A₂ : PerfMatching S₂) :
    PerfMatching (LinkPorts p₁ p₂) where
  mate
    | Sum.inl x => if h : A₁.mate x.1 = p₁ then Sum.inr ⟨A₂.mate p₂, A₂.mate_ne _⟩
        else Sum.inl ⟨A₁.mate x.1, h⟩
    | Sum.inr y => if h : A₂.mate y.1 = p₂ then Sum.inl ⟨A₁.mate p₁, A₁.mate_ne _⟩
        else Sum.inr ⟨A₂.mate y.1, h⟩
  mate_mate := by
    rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · by_cases h : A₁.mate x = p₁
      · simp [h, ← A₁.mate_eq_iff.1 h]
      · simp [h, hx]
    · by_cases h : A₂.mate y = p₂
      · simp [h, ← A₂.mate_eq_iff.1 h]
      · simp [h, hy]
  mate_ne := by
    rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · by_cases h : A₁.mate x = p₁ <;> simp [h]
    · by_cases h : A₂.mate y = p₂ <;> simp [h]

theorem splice_mate_inl_of_ne {A₁ : PerfMatching S₁} {A₂ : PerfMatching S₂}
    {x : {x : S₁ // x ≠ p₁}} (h : A₁.mate x.1 ≠ p₁) :
    (splice p₁ p₂ A₁ A₂).mate (Sum.inl x) = Sum.inl ⟨A₁.mate x.1, h⟩ := dite_eq_right h

theorem splice_mate_inl_of_eq {A₁ : PerfMatching S₁} {A₂ : PerfMatching S₂}
    {x : {x : S₁ // x ≠ p₁}} (h : A₁.mate x.1 = p₁) :
    (splice p₁ p₂ A₁ A₂).mate (Sum.inl x) = Sum.inr ⟨A₂.mate p₂, A₂.mate_ne _⟩ := dite_eq_left h

theorem splice_mate_inr_of_ne {A₁ : PerfMatching S₁} {A₂ : PerfMatching S₂}
    {y : {y : S₂ // y ≠ p₂}} (h : A₂.mate y.1 ≠ p₂) :
    (splice p₁ p₂ A₁ A₂).mate (Sum.inr y) = Sum.inr ⟨A₂.mate y.1, h⟩ := dite_eq_right h

theorem splice_mate_inr_of_eq {A₁ : PerfMatching S₁} {A₂ : PerfMatching S₂}
    {y : {y : S₂ // y ≠ p₂}} (h : A₂.mate y.1 = p₂) :
    (splice p₁ p₂ A₁ A₂).mate (Sum.inr y) = Sum.inl ⟨A₁.mate p₁, A₁.mate_ne _⟩ := dite_eq_left h

open Classical in
/-- The exterior matching `M` of the remaining ports together with the artificial link
`{p₁, p₂}`. -/
noncomputable def addLink (M : PerfMatching (LinkPorts p₁ p₂)) : PerfMatching (S₁ ⊕ S₂) where
  mate
    | Sum.inl x => if h : x = p₁ then Sum.inr p₂ else incl (M.mate (Sum.inl ⟨x, h⟩))
    | Sum.inr y => if h : y = p₂ then Sum.inl p₁ else incl (M.mate (Sum.inr ⟨y, h⟩))
  mate_mate := by
    have key : ∀ z w : LinkPorts p₁ p₂, M.mate z = w → M.mate w = z :=
      fun z w h => M.mate_eq_comm.1 h
    rintro (x | y)
    · by_cases h : x = p₁
      · simp [h]
      · rcases hz : M.mate (Sum.inl ⟨x, h⟩) with ⟨w, hw⟩ | ⟨w, hw⟩ <;>
          simp [h, hz, hw, key _ _ hz]
    · by_cases h : y = p₂
      · simp [h]
      · rcases hz : M.mate (Sum.inr ⟨y, h⟩) with ⟨w, hw⟩ | ⟨w, hw⟩ <;>
          simp [h, hz, hw, key _ _ hz]
  mate_ne := by
    rintro (x | y)
    · by_cases h : x = p₁
      · simp [h]
      · simp only [h, dite_false]
        exact fun h' => M.mate_ne _ (incl_injective (h'.trans (incl_inl ⟨x, h⟩).symm))
    · by_cases h : y = p₂
      · simp [h]
      · simp only [h, dite_false]
        exact fun h' => M.mate_ne _ (incl_injective (h'.trans (incl_inr ⟨y, h⟩).symm))

@[simp] theorem addLink_mate_left (M : PerfMatching (LinkPorts p₁ p₂)) :
    (addLink M).mate (Sum.inl p₁) = Sum.inr p₂ := dite_eq_left rfl

@[simp] theorem addLink_mate_right (M : PerfMatching (LinkPorts p₁ p₂)) :
    (addLink M).mate (Sum.inr p₂) = Sum.inl p₁ := dite_eq_left rfl

@[simp] theorem addLink_mate_incl (M : PerfMatching (LinkPorts p₁ p₂)) (z : LinkPorts p₁ p₂) :
    (addLink M).mate (incl z) = incl (M.mate z) := by
  rcases z with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact dite_eq_right hx
  · exact dite_eq_right hy

open Classical in
/-- **Lemma `lem:link` (Suppressing a link).**  The spliced matching closes `M` iff
`A₁ ∪ A₂` closes `M ∪ {{p₁, p₂}}`. -/
theorem splice_closes_iff {A₁ : PerfMatching S₁} {A₂ : PerfMatching S₂}
    {M : PerfMatching (LinkPorts p₁ p₂)} :
    (splice p₁ p₂ A₁ A₂).Closes M ↔ (A₁.sum A₂).Closes (addLink M) := by
  let q₁ : LinkPorts p₁ p₂ := Sum.inl ⟨A₁.mate p₁, A₁.mate_ne _⟩
  let q₂ : LinkPorts p₁ p₂ := Sum.inr ⟨A₂.mate p₂, A₂.mate_ne _⟩
  have hq₁ : (splice p₁ p₂ A₁ A₂).mate q₁ = q₂ := splice_mate_inl_of_eq (A₁.mate_mate p₁)
  have hq₂ : (splice p₁ p₂ A₁ A₂).mate q₂ = q₁ := splice_mate_inr_of_eq (A₂.mate_mate p₂)
  -- the collapse of `p₁` to `q₁` and of `p₂` to `q₂`
  let c : S₁ ⊕ S₂ → LinkPorts p₁ p₂ := fun z =>
    Sum.elim (fun x => if h : x = p₁ then q₁ else Sum.inl ⟨x, h⟩)
      (fun y => if h : y = p₂ then q₂ else Sum.inr ⟨y, h⟩) z
  have hcp₁ : c (Sum.inl p₁) = q₁ := dite_eq_left rfl
  have hcp₂ : c (Sum.inr p₂) = q₂ := dite_eq_left rfl
  have hci : ∀ z, c (incl z) = z := by
    rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · exact dite_eq_right hx
    · exact dite_eq_right hy
  -- the path `q₁ p₁ p₂ q₂`
  have e₁ : AltReach (A₁.sum A₂).mate (addLink M).mate (Sum.inl p₁) (incl q₁) :=
    AltReach.left (A₁.sum A₂).mate (addLink M).mate (Sum.inl p₁)
  have e₂ : AltReach (A₁.sum A₂).mate (addLink M).mate (Sum.inr p₂) (incl q₂) :=
    AltReach.left (A₁.sum A₂).mate (addLink M).mate (Sum.inr p₂)
  have e₃ : AltReach (A₁.sum A₂).mate (addLink M).mate (Sum.inl p₁) (Sum.inr p₂) := by
    simpa using AltReach.right (A₁.sum A₂).mate (addLink M).mate (Sum.inl p₁)
  have e₄ : AltReach (A₁.sum A₂).mate (addLink M).mate (incl q₁) (incl q₂) :=
    (reach_symm e₁).trans (e₃.trans e₂)
  refine closes_iff_of_collapse incl c hci ?_ ?_ ?_ ?_ ?_
  · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · by_cases h : A₁.mate x = p₁
      · obtain rfl : x = A₁.mate p₁ := A₁.mate_eq_iff.1 h
        change AltReach _ _ (incl q₁) (incl ((splice p₁ p₂ A₁ A₂).mate q₁))
        rw [hq₁]; exact e₄
      · rw [splice_mate_inl_of_ne h]
        exact AltReach.left (A₁.sum A₂).mate (addLink M).mate (Sum.inl x)
    · by_cases h : A₂.mate y = p₂
      · obtain rfl : y = A₂.mate p₂ := A₂.mate_eq_iff.1 h
        change AltReach _ _ (incl q₂) (incl ((splice p₁ p₂ A₁ A₂).mate q₂))
        rw [hq₂]; exact reach_symm e₄
      · rw [splice_mate_inr_of_ne h]
        exact AltReach.left (A₁.sum A₂).mate (addLink M).mate (Sum.inr y)
  · intro z
    rw [← addLink_mate_incl]
    exact AltReach.right _ _ _
  · rintro (x | y)
    · by_cases hx : x = p₁
      · subst hx
        rw [hcp₁, sum_mate_inl]
        exact (hci q₁).symm ▸ AltReach.refl _
      · by_cases h : A₁.mate x = p₁
        · rw [sum_mate_inl, h, hcp₁]
          obtain rfl : x = A₁.mate p₁ := A₁.mate_eq_iff.1 h
          exact (hci q₁).symm ▸ AltReach.refl _
        · rw [sum_mate_inl, show c (Sum.inl x) = Sum.inl ⟨x, hx⟩ from dite_eq_right hx,
            show c (Sum.inl (A₁.mate x)) = Sum.inl ⟨A₁.mate x, h⟩ from dite_eq_right h,
            ← splice_mate_inl_of_ne (p₂ := p₂) (A₂ := A₂) (x := ⟨x, hx⟩) h]
          exact AltReach.left _ _ _
    · by_cases hy : y = p₂
      · subst hy
        rw [hcp₂, sum_mate_inr]
        exact (hci q₂).symm ▸ AltReach.refl _
      · by_cases h : A₂.mate y = p₂
        · rw [sum_mate_inr, h, hcp₂]
          obtain rfl : y = A₂.mate p₂ := A₂.mate_eq_iff.1 h
          exact (hci q₂).symm ▸ AltReach.refl _
        · rw [sum_mate_inr, show c (Sum.inr y) = Sum.inr ⟨y, hy⟩ from dite_eq_right hy,
            show c (Sum.inr (A₂.mate y)) = Sum.inr ⟨A₂.mate y, h⟩ from dite_eq_right h,
            ← splice_mate_inr_of_ne (p₁ := p₁) (A₁ := A₁) (y := ⟨y, hy⟩) h]
          exact AltReach.left _ _ _
  · intro z
    rcases cases_incl p₁ p₂ z with rfl | rfl | ⟨w, rfl⟩
    · rw [addLink_mate_left, hcp₁, hcp₂, ← hq₁]; exact AltReach.left _ _ _
    · rw [addLink_mate_right, hcp₁, hcp₂, ← hq₂]; exact AltReach.left _ _ _
    · rw [addLink_mate_incl, hci, hci]; exact AltReach.right _ _ _
  · intro z
    rcases cases_incl p₁ p₂ z with rfl | rfl | ⟨w, rfl⟩
    · rw [hcp₁]; exact e₁
    · rw [hcp₂]; exact e₂
    · rw [hci]; exact AltReach.refl _

/-- **Lemma `lem:link` with `lem:choices`.**  If `𝒜₁` and `𝒜₂` are flexible and `𝒜₂` is
nonempty, then every perfect matching `M` of the remaining ports is closed by the splice of
some `A₁ ∈ 𝒜₁` and `A₂ ∈ 𝒜₂`. -/
theorem exists_splice_closes [Finite S₁] [Finite S₂] {𝒜₁ : Set (PerfMatching S₁)}
    {𝒜₂ : Set (PerfMatching S₂)} (h₁ : Flexible 𝒜₁) (h₂ : Flexible 𝒜₂) (hne : 𝒜₂.Nonempty)
    (p₁ : S₁) (p₂ : S₂) (M : PerfMatching (LinkPorts p₁ p₂)) :
    ∃ A₁ ∈ 𝒜₁, ∃ A₂ ∈ 𝒜₂, (splice p₁ p₂ A₁ A₂).Closes M := by
  obtain ⟨A₁, hA₁, A₂, hA₂, hc⟩ := exists_sum_closes h₁ h₂ hne (M := addLink M)
    ⟨p₁, p₂, addLink_mate_left M⟩
  exact ⟨A₁, hA₁, A₂, hA₂, splice_closes_iff.2 hc⟩

/-- The set of all splices of two flexible sets is flexible. -/
theorem flexible_splice [Finite S₁] [Finite S₂] {𝒜₁ : Set (PerfMatching S₁)}
    {𝒜₂ : Set (PerfMatching S₂)} (h₁ : Flexible 𝒜₁) (h₂ : Flexible 𝒜₂) (hne : 𝒜₂.Nonempty)
    (p₁ : S₁) (p₂ : S₂) : Flexible (Set.image2 (splice p₁ p₂) 𝒜₁ 𝒜₂) := by
  intro M
  obtain ⟨A₁, hA₁, A₂, hA₂, hc⟩ := exists_splice_closes h₁ h₂ hne p₁ p₂ M
  exact ⟨_, Set.mem_image2_of_mem hA₁ hA₂, hc⟩

end PerfMatching

end Eppdc
