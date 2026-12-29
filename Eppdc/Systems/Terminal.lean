module

public import Eppdc.Systems.Order

/-!
# Terminal matchings of systems

* `card_filter_starts_eq_two`: counting two starts.
* `IsSystem.terminalMatching`: the terminal matching `A(Σ)` of Definition `def:system`.
* `IsSystem.closes_iff`: `A(Σ)` closes `M` iff `SysCloses D σ M`.
* `flexibleSet_iff`, `isFlexible_iff`: flexibility in terms of terminal matchings, that is,
  Definition `def:flexible`.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

variable {V : Type u} {D : OGraph V} {σ : Start V → List V} {v : V}

/-- Exactly two starts have the property `p`, in terms of ports. -/
theorem card_filter_starts_eq_two (D : OGraph V) (p : Start V → Prop) [DecidablePred p] :
    (D.starts.filter p).card = 2 ↔
      ∃ s t : D.Port, s ≠ t ∧ ∀ r : D.Port, p r.1 ↔ r = s ∨ r = t := by
  classical
  rw [Finset.card_eq_two]
  constructor
  · rintro ⟨s, t, hst, h⟩
    have hs : s ∈ D.starts.filter p := by rw [h]; simp
    have ht : t ∈ D.starts.filter p := by rw [h]; simp
    refine ⟨⟨s, by simpa using (Finset.mem_filter.1 hs).1⟩,
      ⟨t, by simpa using (Finset.mem_filter.1 ht).1⟩, fun e => hst (congrArg Subtype.val e),
      fun r => ?_⟩
    have := Finset.ext_iff.1 h r.1
    simpa [r.2, Subtype.ext_iff] using this
  · rintro ⟨s, t, hst, h⟩
    refine ⟨s.1, t.1, fun e => hst (Subtype.ext e), Finset.ext fun r => ?_⟩
    simp only [Finset.mem_filter, OGraph.mem_starts, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hp⟩
      simpa [Subtype.ext_iff] using (h ⟨r, hr⟩).1 hp
    · rintro (rfl | rfl)
      · exact ⟨s.2, (h s).2 (Or.inl rfl)⟩
      · exact ⟨t.2, (h t).2 (Or.inr rfl)⟩

namespace IsSystem

variable [DecidableEq V]

/-- Every arm of a system has a terminal vertex in the vertex set. -/
theorem exists_last (hσ : IsSystem D σ) (s : D.Port) :
    ∃ v ∈ D.verts, (σ s.1).getLast? = some v :=
  (hσ.arm s.1 (by simpa using s.2)).exists_last s.2

/-- For every start there is exactly one other start whose arm has the same terminal vertex. -/
theorem existsUnique_mate (hσ : IsSystem D σ) (s : D.Port) :
    ∃! t : D.Port, t ≠ s ∧ (σ t.1).getLast? = (σ s.1).getLast? := by
  obtain ⟨v, hv, hs⟩ := hσ.exists_last s
  obtain ⟨a, b, hab, h⟩ := (card_filter_starts_eq_two D _).1 (hσ.term_twice v hv)
  rw [hs]
  rcases (h s).1 hs with rfl | rfl
  · exact ⟨b, ⟨hab.symm, (h b).2 (Or.inr rfl)⟩, fun t ht => ((h t).1 ht.2).resolve_left ht.1⟩
  · exact ⟨a, ⟨hab, (h a).2 (Or.inl rfl)⟩, fun t ht => ((h t).1 ht.2).resolve_right ht.1⟩

/-- The terminal matching `A(Σ)` of a system (Definition `def:system`): two different starts are
paired if their arms end at the same vertex. -/
noncomputable def terminalMatching (hσ : IsSystem D σ) : PerfMatching D.Port where
  mate s := (hσ.existsUnique_mate s).choose
  mate_mate s := by
    obtain ⟨h1, h2⟩ := (hσ.existsUnique_mate s).choose_spec.1
    exact ((hσ.existsUnique_mate _).choose_spec.2 s ⟨h1.symm, h2.symm⟩).symm
  mate_ne s := (hσ.existsUnique_mate s).choose_spec.1.1

/-- The arms at paired starts have the same terminal vertex. -/
@[simp] theorem getLast?_mate (hσ : IsSystem D σ) (s : D.Port) :
    (σ (hσ.terminalMatching.mate s).1).getLast? = (σ s.1).getLast? :=
  (hσ.existsUnique_mate s).choose_spec.1.2

/-- Two different starts are paired iff their arms have the same terminal vertex. -/
theorem mate_eq_iff (hσ : IsSystem D σ) {s t : D.Port} :
    hσ.terminalMatching.mate s = t ↔ t ≠ s ∧ (σ t.1).getLast? = (σ s.1).getLast? := by
  constructor
  · rintro rfl
    exact ⟨hσ.terminalMatching.mate_ne s, hσ.getLast?_mate s⟩
  · exact fun h => ((hσ.existsUnique_mate s).choose_spec.2 t h).symm

/-- Two arms have the same terminal vertex iff their starts are equal or paired. -/
theorem getLast?_eq_iff (hσ : IsSystem D σ) {s t : D.Port} :
    (σ s.1).getLast? = (σ t.1).getLast? ↔ t = s ∨ t = hσ.terminalMatching.mate s := by
  constructor
  · intro h
    by_cases hst : t = s
    · exact Or.inl hst
    · exact Or.inr (hσ.mate_eq_iff.2 ⟨hst, h.symm⟩).symm
  · rintro (rfl | rfl)
    · rfl
    · exact (hσ.getLast?_mate s).symm

/-- The terminal matching closes `M` in the sense of `PerfMatching.Closes` iff the system closes
`M` in the sense of `SysCloses`. -/
theorem closes_iff (hσ : IsSystem D σ) (M : PerfMatching D.Port) :
    hσ.terminalMatching.Closes M ↔ SysCloses D σ M := by
  constructor
  · intro h x y
    have := h x y
    induction this with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      rcases hab with rfl | rfl
      · exact ih.tail (Or.inl (hσ.getLast?_mate _).symm)
      · exact ih.tail (Or.inr rfl)
  · intro h x y
    have := h x y
    induction this with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      rcases hab with hab | rfl
      · rcases hσ.getLast?_eq_iff.1 hab with rfl | rfl
        · exact ih
        · exact ih.tail (Or.inl rfl)
      · exact ih.tail (Or.inr rfl)

end IsSystem

variable [DecidableEq V]

/-- A set of systems is flexible iff the set of its terminal matchings is flexible
(Definition `def:flexible`). -/
theorem flexibleSet_iff {𝔖 : Set (Start V → List V)} (h𝔖 : ∀ σ ∈ 𝔖, IsSystem D σ) :
    FlexibleSet D 𝔖 ↔
      Flexible {A : PerfMatching D.Port | ∃ σ, ∃ h : σ ∈ 𝔖, A = (h𝔖 σ h).terminalMatching} := by
  constructor
  · intro h M
    obtain ⟨σ, hσ, hc⟩ := h.2 M
    exact ⟨_, ⟨σ, hσ, rfl⟩, ((h𝔖 σ hσ).closes_iff M).2 hc⟩
  · refine fun h => ⟨h𝔖, fun M => ?_⟩
    obtain ⟨_, ⟨σ, hσ, rfl⟩, hc⟩ := h M
    exact ⟨σ, hσ, ((h𝔖 σ hσ).closes_iff M).1 hc⟩

/-- The order of `D` is flexible iff the terminal matchings of all systems form a flexible set. -/
theorem isFlexible_iff : IsFlexible D ↔
    Flexible {A : PerfMatching D.Port | ∃ σ, ∃ h : IsSystem D σ, A = h.terminalMatching} :=
  isFlexible_iff_flexibleSet.trans (flexibleSet_iff fun _ h => h)

end Eppdc
