module

public import Eppdc.Matchings.Subset

/-!
# Reopening a pair (Lemma `joining:reopen`)

The set `S₁` of ports is given by an injective map `i : S₁ → S` into the set of all ports (for
a subset take `Subtype.val`, for `S = S₁ ⊕ S₂` take `Sum.inl`); `S₂` is the complement of its
range.

* `Reopened i A a x`: `x` belongs to `S₂ ∪ p`, where `p` is the pair of `A` at `a`.
* `PerfMatching.dropPair A i hi a`: the matching `A \ {p}`, on the ports outside `S₂ ∪ p`.
* `exists_reopen_noCycle`: part (i); `exists_reopen_closes`: part (ii).
* `exists_reopen_closes_of_embedding`: both parts together, for a set `S₂ ∪ p` that is given as
  the range of an injective map.
-/

@[expose] public section

namespace Eppdc

variable {S S₁ : Type*}

/-- The ports of `S₂ ∪ p`, where `S₂` is the complement of the range of `i : S₁ → S` and `p` is
the pair of `A` at `a`. -/
def Reopened (i : S₁ → S) (A : PerfMatching S₁) (a : S₁) (x : S) : Prop :=
  ∀ z, i z = x → z = a ∨ z = A.mate a

theorem reopened_apply_iff {i : S₁ → S} (hi : Function.Injective i) {A : PerfMatching S₁}
    {a z : S₁} : Reopened i A a (i z) ↔ z = a ∨ z = A.mate a :=
  ⟨fun h => h z rfl, fun h _ hw => hi hw ▸ h⟩

theorem reopened_of_notMem_range {i : S₁ → S} {A : PerfMatching S₁} {a : S₁} {x : S}
    (h : x ∉ Set.range i) : Reopened i A a x := fun z hz => absurd ⟨z, hz⟩ h

/-- For a set of ports given by a predicate, `S₂ ∪ p` consists of the ports without the
predicate and the two ports of `p`. -/
theorem reopened_val_iff {p : S → Prop} {A : PerfMatching {x // p x}} {a : {x // p x}} {x : S} :
    Reopened Subtype.val A a x ↔ ¬ p x ∨ x = a.1 ∨ x = (A.mate a).1 := by
  constructor
  · intro h
    by_cases hx : p x
    · exact Or.inr ((h ⟨x, hx⟩ rfl).imp (congrArg Subtype.val) (congrArg Subtype.val))
    · exact Or.inl hx
  · rintro h z rfl
    rcases h with h | h | h
    · exact absurd z.2 h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

namespace PerfMatching

/-- The ports of `S₁` outside the pair of `a` are the ports outside `S₂ ∪ p`. -/
noncomputable def dropEquiv (A : PerfMatching S₁) (i : S₁ → S) (hi : Function.Injective i)
    (a : S₁) : {z // z ≠ a ∧ z ≠ A.mate a} ≃ {x // ¬ Reopened i A a x} :=
  Equiv.ofBijective
    (fun z => ⟨i z.1, fun h => ((reopened_apply_iff hi).1 h).elim z.2.1 z.2.2⟩) (by
      constructor
      · intro z w h
        exact Subtype.ext (hi (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        simp only [Reopened, not_forall] at hx
        obtain ⟨z, rfl, hz⟩ := hx
        exact ⟨⟨z, not_or.1 hz⟩, rfl⟩)

/-- The matching `A \ {p}`, where `p` is the pair of `A` at `a`, as a perfect matching of the
ports of `S` outside `S₂ ∪ p`. -/
noncomputable def dropPair (A : PerfMatching S₁) (i : S₁ → S) (hi : Function.Injective i)
    (a : S₁) : PerfMatching {x // ¬ Reopened i A a x} :=
  (A.removePair a (A.mate a) rfl).map (A.dropEquiv i hi a)

theorem dropPair_mate_val (A : PerfMatching S₁) {i : S₁ → S} (hi : Function.Injective i)
    (a z : S₁) (h : ¬ Reopened i A a (i z)) :
    ((A.dropPair i hi a).mate ⟨i z, h⟩).1 = i (A.mate z) := by
  have hz : z ≠ a ∧ z ≠ A.mate a := not_or.1 fun h' => h ((reopened_apply_iff hi).2 h')
  have := map_mate_apply (A.dropEquiv i hi a) (A.removePair a (A.mate a) rfl) ⟨z, hz⟩
  exact congrArg Subtype.val this

end PerfMatching

open PerfMatching

variable [Finite S]

/-- **Lemma `joining:reopen` (i) (Reopening a pair).**  Let `𝒜` be a flexible set of perfect
matchings of `S₁`, let the complement `S₂` of `S₁` in `S` have a perfect matching (that is, an
even number of ports), and let `M` be a perfect matching of `S`.  Some `A ∈ 𝒜` has the property
that `(S, M ⊔ (A \ {p}))` has no cycle for every pair `p` of `A`. -/
theorem exists_reopen_noCycle {i : S₁ → S} (hi : Function.Injective i)
    {𝒜 : Set (PerfMatching S₁)} (h𝒜 : Flexible 𝒜)
    (h₂ : Nonempty (PerfMatching {x // ¬ x ∈ Set.range i})) (M : PerfMatching S) :
    ∃ A ∈ 𝒜, ∀ a, NoCycleOn M (A.dropPair i hi a) := by
  obtain ⟨B₀⟩ := h₂
  let e : S₁ ≃ {x // x ∈ Set.range i} := Equiv.ofInjective i hi
  obtain ⟨A, hA, hc⟩ := h𝒜 ((M.inducedOn B₀).map e.symm)
  refine ⟨A, hA, fun a => noCycleOn_iff_closed_sets.2 fun X hX hXM hXA => ?_⟩
  by_contra hne
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.1 hne
  have hrange : ∀ y ∈ X, ∃ z, i z = y := fun y hy => by
    by_contra h
    exact hX y hy (reopened_of_notMem_range h)
  obtain ⟨z, rfl⟩ := hrange x hx
  have hY := closes_iff_closed_sets.1 hc {z | i z ∈ X} ⟨z, hx⟩ ?_ ?_
  · have ha : i a ∈ X := (hY ▸ Set.mem_univ a : a ∈ {z | i z ∈ X})
    exact hX _ ha ((reopened_apply_iff hi).2 (Or.inl rfl))
  · intro w hw
    have := hXA _ (hX _ hw) hw
    rwa [dropPair_mate_val] at this
  · intro w hw
    obtain ⟨v, hv⟩ := hrange _ (hXM _ hw)
    have h1 : (M.inducedOn B₀).mate (e w) = e v := by
      rw [inducedOn_mate_of_pos B₀ (x := e w) (show M.mate (i w) ∈ Set.range i from ⟨v, hv⟩)]
      exact Subtype.ext hv.symm
    change i (((M.inducedOn B₀).map e.symm).mate w) ∈ X
    rw [map_mate, Equiv.symm_symm, h1, Equiv.symm_apply_apply, hv]
    exact hXM _ hw

/-- **Lemma `joining:reopen` (ii).**  Let `(S, M ⊔ (A \ {p}))` have no cycle, where `p` is the
pair of `A` at `a`, and let `ℬ` be a flexible set of perfect matchings of `S₂ ∪ p`.  Then
`(A \ {p}) ∪ B` closes `M` for some `B ∈ ℬ`. -/
theorem exists_reopen_closes {i : S₁ → S} (hi : Function.Injective i) {A : PerfMatching S₁}
    {a : S₁} {M : PerfMatching S} (hn : NoCycleOn M (A.dropPair i hi a))
    {ℬ : Set (PerfMatching {x // Reopened i A a x})} (hℬ : Flexible ℬ) :
    ∃ B ∈ ℬ, (glue B (A.dropPair i hi a)).Closes M :=
  exists_glue_closes_of_noCycleOn ⟨i a, (reopened_apply_iff hi).2 (Or.inl rfl)⟩ hℬ hn

/-- **Lemma `joining:reopen`, for arbitrary port types.**  Let `i : S₁ → S` be injective and let
its complement `S₂` have a perfect matching.  Let `𝒜` be flexible on `S₁`.  Then there is
`A ∈ 𝒜` such that for every `a` (with pair `p`), every injective map `j : T → S` with range
`S₂ ∪ p` and every flexible set `ℬ` on `T` there is `B ∈ ℬ` such that `(A \ {p}) ∪ B` closes `M`.
The matching `(A \ {p}) ∪ B` is any `R` that agrees with `B` along `j` and with `A` along `i`
outside `p`. -/
theorem exists_reopen_closes_of_embedding {i : S₁ → S} (hi : Function.Injective i)
    {𝒜 : Set (PerfMatching S₁)} (h𝒜 : Flexible 𝒜)
    (h₂ : Nonempty (PerfMatching {x // ¬ x ∈ Set.range i})) (M : PerfMatching S) :
    ∃ A ∈ 𝒜, ∀ (a : S₁) {T : Type*} (j : T → S), Function.Injective j →
      (∀ x, x ∈ Set.range j ↔ Reopened i A a x) →
      ∀ ℬ : Set (PerfMatching T), Flexible ℬ → ∃ B ∈ ℬ, ∀ R : PerfMatching S,
        (∀ t, R.mate (j t) = j (B.mate t)) →
        (∀ z, z ≠ a → z ≠ A.mate a → R.mate (i z) = i (A.mate z)) → R.Closes M := by
  obtain ⟨A, hA, hn⟩ := exists_reopen_noCycle hi h𝒜 h₂ M
  refine ⟨A, hA, fun a T j hj hrange ℬ hℬ => ?_⟩
  let e : T ≃ {x // Reopened i A a x} :=
    (Equiv.ofInjective j hj).trans (Equiv.subtypeEquivRight hrange)
  have he : ∀ t, (e t).1 = j t := fun _ => rfl
  obtain ⟨_, ⟨B, hB, rfl⟩, hc⟩ :=
    exists_reopen_closes hi (hn a) ((flexible_image_map e).2 hℬ)
  refine ⟨B, hB, fun R hR₁ hR₂ => ?_⟩
  convert hc using 1
  symm
  refine glue_eq_iff.2 ⟨fun x => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := e.surjective x
    rw [map_mate_apply, he, he, hR₁]
  · rintro ⟨x, hx⟩
    have hx' := hx
    simp only [Reopened, not_forall] at hx'
    obtain ⟨z, rfl, hz⟩ := hx'
    rw [dropPair_mate_val]
    exact hR₂ z (fun h => hz (Or.inl h)) (fun h => hz (Or.inr h))

/-- **Lemma `joining:reopen`, for `S = S₁ ⊕ S₂`.**  The ports `S₂ ∪ p` are
`{z // z = a ∨ z = A.mate a} ⊕ S₂`. -/
theorem exists_reopen_closes_sum {S₁ S₂ : Type*} [Finite S₁] [Finite S₂]
    {𝒜 : Set (PerfMatching S₁)} (h𝒜 : Flexible 𝒜) (h₂ : Nonempty (PerfMatching S₂))
    (M : PerfMatching (S₁ ⊕ S₂)) :
    ∃ A ∈ 𝒜, ∀ (a : S₁) (ℬ : Set (PerfMatching ({z // z = a ∨ z = A.mate a} ⊕ S₂))),
      Flexible ℬ → ∃ B ∈ ℬ, ∀ R : PerfMatching (S₁ ⊕ S₂),
        (∀ t, R.mate (Sum.map Subtype.val id t) = Sum.map Subtype.val id (B.mate t)) →
        (∀ z, z ≠ a → z ≠ A.mate a → R.mate (Sum.inl z) = Sum.inl (A.mate z)) →
        R.Closes M := by
  have e : S₂ ≃ {x : S₁ ⊕ S₂ // ¬ x ∈ Set.range (Sum.inl : S₁ → S₁ ⊕ S₂)} :=
    Equiv.ofBijective (fun y => ⟨Sum.inr y, by simp⟩) (by
      constructor
      · intro y z h; exact Sum.inr_injective (congrArg Subtype.val h)
      · rintro ⟨x | y, hy⟩
        · exact absurd ⟨x, rfl⟩ hy
        · exact ⟨y, rfl⟩)
  obtain ⟨A, hA, h⟩ := exists_reopen_closes_of_embedding (i := (Sum.inl : S₁ → S₁ ⊕ S₂))
    Sum.inl_injective h𝒜 (h₂.map (map e)) M
  refine ⟨A, hA, fun a ℬ hℬ => h a (Sum.map Subtype.val id)
    (Subtype.val_injective.sumMap Function.injective_id) ?_ ℬ hℬ⟩
  rintro (x | y)
  · rw [reopened_apply_iff Sum.inl_injective]
    simp
  · exact iff_of_true ⟨Sum.inr y, rfl⟩ (reopened_of_notMem_range (by simp))

/-- A finite set of ports of even size has a perfect matching (`Nat.card` form, for the
hypothesis on `S₂` in `joining:reopen`). -/
theorem PerfMatching.nonempty_of_even_natCard {T : Type*} [Finite T] (h : Even (Nat.card T)) :
    Nonempty (PerfMatching T) := by
  have := Fintype.ofFinite T
  exact PerfMatching.nonempty_of_even (by rwa [Nat.card_eq_fintype_card] at h)

end Eppdc
