module

public import Eppdc.Matchings.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

/-!
# Two and four ports, and a computable test

* `flexible_of_card_two`, `closes_iff_ne_of_card_four`, `flexible_of_card_four`: the remarks
  after Definition `def:flexible`.
* `PerfMatching.closesB`: a computable test for `Closes`, with a `Decidable` instance, for
  use with `decide` on explicit small sets of ports.
-/

@[expose] public section

namespace Eppdc

variable {S : Type*}

namespace PerfMatching

/-- On two ports every perfect matching closes every perfect matching. -/
theorem closes_of_card_two [Fintype S] (h : Fintype.card S = 2) (A M : PerfMatching S) :
    A.Closes M := by
  classical
  intro x y
  have hu : ({x, A.mate x} : Finset S) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair (A.mate_ne x).symm, h])
  have hy : y ∈ ({x, A.mate x} : Finset S) := hu ▸ Finset.mem_univ y
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact AltReach.refl _
  · rw [Finset.mem_singleton.1 hy]; exact AltReach.left _ _ _

/-- On four ports `A` closes `M` iff `A ≠ M`. -/
theorem closes_iff_ne_of_card_four [Fintype S] (h : Fintype.card S = 4)
    {A M : PerfMatching S} : A.Closes M ↔ A ≠ M := by
  classical
  constructor
  · rintro hc rfl
    have : Nonempty S := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨x⟩ := ‹Nonempty S›
    have hsub : (Finset.univ : Finset S) ⊆ {x, A.mate x} := by
      intro y _
      refine (show AltReach A.mate A.mate x y from hc x y).induct
        (P := fun y => y ∈ ({x, A.mate x} : Finset S)) (by simp) ?_ ?_ <;>
      · intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with rfl | rfl <;> simp
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  · intro hne
    obtain ⟨x, hx⟩ : ∃ x, A.mate x ≠ M.mate x := by
      by_contra h
      push Not at h
      exact hne (ext h)
    have h1 : A.mate (M.mate x) ≠ x := fun h' => hx (A.mate_eq_iff.1 h').symm
    have hu : ({x, A.mate x, M.mate x, A.mate (M.mate x)} : Finset S) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair, h]
      · exact (A.mate_ne _).symm
      · simp [hx, (M.mate_ne x).symm]
      · simp [(A.mate_ne x).symm, (M.mate_ne x).symm, h1.symm]
    refine (closes_iff_base x).2 fun y => ?_
    have hy := hu ▸ Finset.mem_univ y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact AltReach.refl _
    · exact AltReach.left _ _ _
    · exact AltReach.right _ _ _
    · exact (AltReach.right _ _ _).trans (AltReach.left _ _ _)

/-! ### A computable test -/

/-- A computable test for `A.Closes M`: every port is `(M A)^k x` or `A (M A)^k x` for some
`k` below the number of ports. -/
def closesB [Fintype S] [DecidableEq S] (A M : PerfMatching S) : Bool :=
  decide (∀ x y : S, ∃ k : Fin (Fintype.card S),
    y = (fun a => M.mate (A.mate a))^[k] x ∨ y = A.mate ((fun a => M.mate (A.mate a))^[k] x))

theorem closesB_eq_true_iff [Fintype S] [DecidableEq S] {A M : PerfMatching S} :
    closesB A M = true ↔ A.Closes M := by
  rw [closesB, decide_eq_true_iff]
  set p : S → S := fun a => M.mate (A.mate a) with hp
  have hpinj : Function.Injective p := M.injective.comp A.injective
  constructor
  · intro h x y
    obtain ⟨k, hk⟩ := h x y
    have hr : ∀ k : ℕ, AltReach A.mate M.mate x (p^[k] x) := by
      intro k
      induction k with
      | zero => exact AltReach.refl _
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans ((AltReach.left _ _ _).trans (AltReach.right _ _ _))
    rcases hk with rfl | rfl
    · exact hr k
    · exact (hr k).trans (AltReach.left _ _ _)
  · intro h x y
    -- the exponent may be reduced modulo the minimal period
    have hper := Function.Injective.mem_periodicPts hpinj x
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hper
    have hle : Function.minimalPeriod p x ≤ Fintype.card S := Function.minimalPeriod_le_card
    have hred : ∀ k : ℕ, ∃ j : Fin (Fintype.card S), p^[j] x = p^[k] x := fun k =>
      ⟨⟨k % Function.minimalPeriod p x, (Nat.mod_lt _ hpos).trans_le hle⟩,
        Function.iterate_mod_minimalPeriod_eq⟩
    have key : ∃ k : ℕ, y = p^[k] x ∨ y = A.mate (p^[k] x) := by
      refine (show AltReach A.mate M.mate x y from h x y).induct
        (P := fun y => ∃ k : ℕ, y = p^[k] x ∨ y = A.mate (p^[k] x)) ⟨0, Or.inl rfl⟩ ?_ ?_
      · rintro a ⟨k, rfl | rfl⟩
        · exact ⟨k, Or.inr rfl⟩
        · exact ⟨k, Or.inl (A.mate_mate _)⟩
      · rintro a ⟨k, rfl | rfl⟩
        · -- `M (p^k x) = A (p^(k-1) x)`, with `k` replaced by a positive exponent
          have h0 : p^[k] x = p^[k + Function.minimalPeriod p x] x :=
            Function.iterate_add_minimalPeriod_eq.symm
          obtain ⟨j, hj⟩ : ∃ j, k + Function.minimalPeriod p x = j + 1 :=
            ⟨k + Function.minimalPeriod p x - 1, by omega⟩
          refine ⟨j, Or.inr ?_⟩
          rw [h0, hj, Function.iterate_succ_apply', hp]
          exact M.mate_mate _
        · exact ⟨k + 1, Or.inl (by rw [Function.iterate_succ_apply'])⟩
    obtain ⟨k, hk⟩ := key
    obtain ⟨j, hj⟩ := hred k
    exact ⟨j, by rwa [hj]⟩

instance [Fintype S] [DecidableEq S] (A M : PerfMatching S) : Decidable (A.Closes M) :=
  decidable_of_iff _ closesB_eq_true_iff

end PerfMatching

/-- On two ports every nonempty set of perfect matchings is flexible. -/
theorem flexible_of_card_two [Fintype S] (h : Fintype.card S = 2) {𝒜 : Set (PerfMatching S)}
    (hne : 𝒜.Nonempty) : Flexible 𝒜 :=
  fun M => let ⟨A, hA⟩ := hne; ⟨A, hA, PerfMatching.closes_of_card_two h A M⟩

/-- On four ports every set with two different perfect matchings is flexible. -/
theorem flexible_of_card_four [Fintype S] (h : Fintype.card S = 4) {𝒜 : Set (PerfMatching S)}
    {A B : PerfMatching S} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) (hAB : A ≠ B) : Flexible 𝒜 := by
  intro M
  by_cases hAM : A = M
  · exact ⟨B, hB, (PerfMatching.closes_iff_ne_of_card_four h).2 fun hBM => hAB (hAM.trans hBM.symm)⟩
  · exact ⟨A, hA, (PerfMatching.closes_iff_ne_of_card_four h).2 hAM⟩

end Eppdc
