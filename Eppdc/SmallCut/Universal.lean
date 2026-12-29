module

public import Eppdc.Double.Count
public import Eppdc.Systems

/-!
# Universal vertices (Section `s:universal`)

* `sum_ec_add`: the number of edges of a word at a vertex `u`.
* `mem_arm_of_universal`: if `u` is adjacent to all other vertices of an ordered graph, then every
  arm that may contain `u` by the sign condition contains it.
* `flexibleSet_of_universal`: if the smallest vertex `v` has a universal neighbour, then the systems
  of a flexible order whose arm at `v⁺` is nontrivial form a flexible set.
-/

@[expose] public section

namespace Eppdc.SmallCut

open SimpleGraph Eppdc.Double

universe u

variable {V : Type u} [DecidableEq V] {D : OGraph V} {σ : Start V → List V} {u v : V}

/-- An inner occurrence of `u` in a word contributes two edges at `u`, an occurrence at an end
one. -/
theorem sum_ec_add {T : Finset V} (u : V) : ∀ {w : List V}, w ≠ [] → (∀ z ∈ w, z ∈ T) →
    w.Nodup → ∑ z ∈ T, ec w u z + (if w.head? = some u then 1 else 0) + lc w u = 2 * w.count u
  | [a], _, _, _ => by
    by_cases h : a = u
    · simp [h]
    · simp [h, Ne.symm h]
  | a :: b :: l, _, hT, hn => by
    have ih := sum_ec_add u (w := b :: l) (by simp) (fun z hz => hT z (by simp [hz]))
      (List.nodup_cons.1 hn).2
    have hab : a ≠ b := fun h => (List.nodup_cons.1 hn).1 (by simp [h])
    have e1 : lc (a :: b :: l) u = lc (b :: l) u := by simp [lc]
    have e2 : ∑ z ∈ T, (if (u = a ∧ z = b) ∨ (u = b ∧ z = a) then 1 else 0) =
        (if a = u then 1 else 0) + (if b = u then 1 else 0) := by
      by_cases h1 : a = u
      · subst h1
        simp [hab, hab.symm, hT b (by simp)]
      · by_cases h2 : b = u
        · subst h2
          simp [Ne.symm hab, hab, hT a (by simp)]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    simp only [ec_cons_cons, Finset.sum_add_distrib, e2, e1, List.head?_cons, Option.some.injEq]
    rw [List.count_cons (a := u) (b := a)]
    simp only [List.head?_cons, Option.some.injEq] at ih
    simp only [beq_iff_eq]
    omega

/-- **Universal vertices**: in a system every arm at a start `s` whose sign condition admits the
universal vertex `u` contains `u`. -/
theorem mem_arm_of_universal (hσ : IsSystem D σ) (hu : u ∈ D.verts)
    (huniv : ∀ w ∈ D.verts, w ≠ u → D.graph.Adj u w) {s : Start V} (hs : s.1 ∈ D.verts)
    (hsu : SignOK D s u) : u ∈ σ s := by
  by_contra hnot
  have harm : ∀ s ∈ D.starts, IsArm D s (σ s) := hσ.arm
  -- the total number of occurrences of `u`
  have h1 : ∑ s ∈ D.starts, 2 * (σ s).count u = 2 * (D.verts.card + 1) := by
    have h2 : ∀ s ∈ D.starts, 2 * (σ s).count u =
        ∑ z ∈ D.verts, ec (σ s) u z + (if s.1 = u then 1 else 0) + lc (σ s) u := fun s hs => by
      have h := harm s hs
      rw [← sum_ec_add (T := D.verts) u h.ne_nil (h.mem_verts (OGraph.mem_starts.1 hs)) h.nodup,
        h.head?]
      simp
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
    have h3 : ∀ z ∈ D.verts, ∑ s ∈ D.starts, ec (σ s) u z = if z = u then 0 else 2 := by
      intro z hz
      rw [← card_filter_usesEdge fun s hs => (harm s hs).nodup]
      split_ifs with h
      · subst h
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun s hs h => ((harm s hs).adj_of_usesEdge h).ne rfl
      · exact hσ.edge_twice u z (huniv z hz h)
    have h4 : ∑ z ∈ D.verts, (if z = u then 0 else 2) = 2 * (D.verts.card - 1) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_comm,
        Finset.filter_ne', Finset.card_erase_of_mem hu]
    have h5 : ∑ s ∈ D.starts, (if s.1 = u then 1 else 0) = 2 := by
      have h : ∀ w ∈ D.verts, ∑ ε : Bool, (if ((w, ε) : Start V).1 = u then 1 else 0) =
          if w = u then 2 else 0 := fun w _ => by
        rw [Fintype.sum_bool]; split_ifs <;> rfl
      rw [OGraph.starts, Finset.sum_product, Finset.sum_congr rfl h]
      simp [hu]
    have h6 : ∑ s ∈ D.starts, lc (σ s) u = 2 := by
      rw [← hσ.term_twice u hu, Finset.card_filter]
      rfl
    rw [Finset.sum_congr rfl h3, h4, h5, h6]
    have := Finset.card_pos.2 ⟨u, hu⟩
    omega
  -- the number of arms that may contain `u`
  have h2 : ∑ s ∈ D.starts, (if s.1 = u ∨ SignOK D s u then 1 else 0) = D.verts.card + 1 := by
    rw [OGraph.starts, Finset.sum_product]
    have : ∀ w ∈ D.verts, ∑ ε : Bool, (if w = u ∨ SignOK D (w, ε) u then 1 else 0) =
        1 + if w = u then 1 else 0 := by
      intro w hw
      rw [Fintype.sum_bool]
      by_cases h : w = u
      · simp [h]
      · have hne : D.rank w ≠ D.rank u := fun e => h (D.rank_injOn hw hu e)
        rcases lt_or_gt_of_ne hne with h' | h'
        · simp [h, h', h'.le]
        · simp [h, h', h'.le]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    simp [hu]
  have h3 : ∑ s ∈ D.starts, (σ s).count u <
      ∑ s ∈ D.starts, (if s.1 = u ∨ SignOK D s u then 1 else 0) := by
    refine Finset.sum_lt_sum (fun t ht => ?_) ⟨s, OGraph.mem_starts.2 hs, ?_⟩
    · have h := harm t ht
      by_cases hut : u ∈ σ t
      · rw [List.count_eq_one_of_mem h.nodup hut]
        rw [h.eq_cons, List.mem_cons] at hut
        rw [ite_eq_left (hut.imp Eq.symm (h.sign u))]
      · rw [List.count_eq_zero_of_not_mem hut]; exact Nat.zero_le _
    · rw [List.count_eq_zero_of_not_mem hnot, ite_eq_left (Or.inr hsu)]; exact Nat.one_pos
  rw [← Finset.mul_sum] at h1
  omega

/-- If the smallest vertex `v` is smaller than a universal vertex `u`, then the arm at `v⁺` is
nontrivial in every system. -/
theorem flexibleSet_of_universal (h : IsFlexible D) (hv : v ∈ D.verts) (hu : u ∈ D.verts)
    (huniv : ∀ w ∈ D.verts, w ≠ u → D.graph.Adj u w) (hvu : D.rank v < D.rank u) :
    FlexibleSet D {σ | IsSystem D σ ∧ σ (v, true) ≠ [v]} := by
  refine ⟨fun σ hσ => hσ.1, fun M => ?_⟩
  obtain ⟨σ, hσ, hM⟩ := h M
  refine ⟨σ, ⟨hσ, fun e => ?_⟩, hM⟩
  have := mem_arm_of_universal hσ hu huniv (s := (v, true)) hv (signOK_true.2 hvu)
  rw [e, List.mem_singleton] at this
  exact hvu.ne (by rw [this])

end Eppdc.SmallCut
