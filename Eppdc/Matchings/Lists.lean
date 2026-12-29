module

public import Eppdc.Matchings.Rows
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Nested lists (Lemma `lem:lists`)

* `nestedLists s`: the bijections `f` of `Fin s` with `f i ≤ i + 1` (with indices from `0`; in
  the paper `x_i` is mapped to one of `y_1, …, y_{min(i+1, s)}`).
* `nestedListsOn e e'`: the same for sources `X` and targets `Y` numbered by `e : X ≃ Fin s` and
  `e' : Y ≃ Fin s`.
* `nestedListsOn_nonempty`, `targetGraph_nestedListsOn_preconnected`: the lemma, in the form of
  the two hypotheses of `lem:rows` (ii).
-/

@[expose] public section

namespace Eppdc

variable {X Y Pt St : Type*} {s : ℕ}

/-- The allowed assignments of a row with nested lists, the sources and the targets being
numbered by `e` and `e'`. -/
def nestedListsOn (e : X ≃ Fin s) (e' : Y ≃ Fin s) : Set (X ≃ Y) :=
  {f | ∀ x, (e' (f x) : ℕ) ≤ (e x : ℕ) + 1}

/-- The allowed assignments of a row with nested lists on `Fin s`. -/
def nestedLists (s : ℕ) : Set (Fin s ≃ Fin s) := {f | ∀ i, (f i : ℕ) ≤ (i : ℕ) + 1}

theorem nestedListsOn_refl : nestedListsOn (Equiv.refl (Fin s)) (Equiv.refl _) = nestedLists s :=
  rfl

/-- **Lemma `lem:lists`, first part**: the assignment `x_i ↦ y_i` is allowed. -/
theorem trans_symm_mem_nestedListsOn (e : X ≃ Fin s) (e' : Y ≃ Fin s) :
    e.trans e'.symm ∈ nestedListsOn e e' := fun x => by simp

theorem nestedListsOn_nonempty (e : X ≃ Fin s) (e' : Y ≃ Fin s) :
    (nestedListsOn e e').Nonempty := ⟨_, trans_symm_mem_nestedListsOn e e'⟩

/-- **Lemma `lem:lists` (Nested lists).**  Exchanges connect a row with nested lists at every
allowed assignment. -/
theorem targetGraph_nestedListsOn_preconnected (e : X ≃ Fin s) (e' : Y ≃ Fin s) {f : X ≃ Y}
    (hf : f ∈ nestedListsOn e e') : (targetGraph (nestedListsOn e e') f).Preconnected := by
  classical
  -- `f (x_i)` is adjacent to `f (x_j)` for some `j > i`
  have hstep : ∀ x, (e x : ℕ) + 1 < s → ∃ x', (e x : ℕ) < e x' ∧
      (targetGraph (nestedListsOn e e') f).Adj (f x) (f x') := by
    intro x hx
    obtain ⟨x', hlt, hle⟩ : ∃ x', (e x : ℕ) < e x' ∧ (e' (f x') : ℕ) ≤ (e x : ℕ) + 1 := by
      by_contra h
      push Not at h
      have hcard := Finset.card_le_card_of_injOn (s := Finset.Ioi (e x))
        (t := Finset.Ioi (⟨(e x : ℕ) + 1, hx⟩ : Fin s)) (fun j => e' (f (e.symm j)))
        (by
          intro j hj
          have hj' : e x < j := by simpa using hj
          have := h (e.symm j) (by simpa using hj')
          simpa [Fin.lt_def] using this)
        (fun j _ k _ hjk => by simpa using hjk)
      rw [Fin.card_Ioi, Fin.card_Ioi] at hcard
      simp only at hcard
      omega
    refine ⟨x', hlt, targetGraph_adj_apply.2 ⟨fun h => by subst h; omega, ?_⟩⟩
    rw [exchangeable_iff]
    intro z
    rw [Equiv.trans_apply]
    by_cases h1 : z = x
    · rw [h1, Equiv.swap_apply_left]; exact hle
    by_cases h2 : z = x'
    · rw [h2, Equiv.swap_apply_right]
      have := hf x
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hf z
  -- hence every target is connected to `f (x_s)`
  have hlast : ∀ n x, s - (e x : ℕ) = n → ∀ l, (e l : ℕ) + 1 = s →
      (targetGraph (nestedListsOn e e') f).Reachable (f x) (f l) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hn l hl
      by_cases hx : (e x : ℕ) + 1 < s
      · obtain ⟨x', hlt, hadj⟩ := hstep x hx
        exact hadj.reachable.trans (ih (s - (e x' : ℕ)) (by omega) x' rfl l hl)
      · have hxl : x = l := e.injective (Fin.ext (by have := (e x).2; omega))
        rw [hxl]
  intro y y'
  have hs : 0 < s := (Nat.zero_le _).trans_lt (e' y).2
  have hl : ((e (e.symm ⟨s - 1, by omega⟩) : Fin s) : ℕ) + 1 = s := by
    rw [Equiv.apply_symm_apply]; exact Nat.sub_add_cancel hs
  have h1 := hlast _ (f.symm y) rfl _ hl
  have h2 := hlast _ (f.symm y') rfl _ hl
  rw [f.apply_symm_apply] at h1 h2
  exact h1.trans h2.symm

/-- **Lemma `lem:lists`** for `Fin s`: the identity is allowed. -/
theorem refl_mem_nestedLists : Equiv.refl (Fin s) ∈ nestedLists s := fun i => Nat.le_succ i

/-- **Lemma `lem:lists`** for `Fin s`: the target graph at every allowed assignment is
connected. -/
theorem targetGraph_nestedLists_connected [NeZero s] {f : Fin s ≃ Fin s}
    (hf : f ∈ nestedLists s) : (targetGraph (nestedLists s) f).Connected :=
  haveI : Nonempty (Fin s) := ⟨0⟩
  ⟨targetGraph_nestedListsOn_preconnected (Equiv.refl _) (Equiv.refl _) hf⟩

/-- **Lemmas `lem:rows` (ii) and `lem:lists`, one row.**  The matchings of the allowed
assignments of a row with nested lists form a flexible set. -/
theorem flexible_row_nestedLists [Finite Pt] (cl : Y ≃ Pt ⊕ (St × Bool)) (e : X ≃ Fin s)
    (e' : Y ≃ Fin s) : Flexible (rowMatching cl '' nestedListsOn e e') :=
  have : Finite X := Finite.of_equiv _ e.symm
  flexible_row_one cl (nestedListsOn_nonempty e e')
    fun _ => targetGraph_nestedListsOn_preconnected e e'

/-- **Lemmas `lem:rows` (ii) and `lem:lists`, two rows.**  Two rows with nested lists that share
a stop give one flexible set of matchings on the union of their ports. -/
theorem flexible_rows_nestedLists_two {X₁ X₂ Y₁ Y₂ : Type*} {s₁ s₂ : ℕ} [Finite Pt]
    (cl : Y₁ ⊕ Y₂ ≃ Pt ⊕ (St × Bool)) (e₁ : X₁ ≃ Fin s₁) (e₁' : Y₁ ≃ Fin s₁)
    (e₂ : X₂ ≃ Fin s₂) (e₂' : Y₂ ≃ Fin s₂)
    (hstop : ∃ (s : St) (b : Bool) (y₁ : Y₁) (y₂ : Y₂),
      cl (Sum.inl y₁) = Sum.inr (s, b) ∧ cl (Sum.inr y₂) = Sum.inr (s, !b)) :
    Flexible (Set.image2 (fun f₁ f₂ => rowMatching cl (Equiv.sumCongr f₁ f₂))
      (nestedListsOn e₁ e₁') (nestedListsOn e₂ e₂')) :=
  have : Finite X₁ := Finite.of_equiv _ e₁.symm
  have : Finite X₂ := Finite.of_equiv _ e₂.symm
  flexible_rows_two cl (nestedListsOn_nonempty e₁ e₁') (nestedListsOn_nonempty e₂ e₂')
    (fun _ => targetGraph_nestedListsOn_preconnected e₁ e₁')
    (fun _ => targetGraph_nestedListsOn_preconnected e₂ e₂') hstop

end Eppdc
