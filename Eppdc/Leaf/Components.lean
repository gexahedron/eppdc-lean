module

public import Eppdc.TwoConn.Orders
public import Eppdc.StepStatements
public import Eppdc.Main.Eligible
public import Eppdc.Compute.Transport

/-!
# The components at a cut vertex

* `exists_compList`: the list of the components of `G - v`.
* `two_neighbours`: Lemma `ind:contacts`.
* `Conn.sdiff_comp`: deleting a component of `G - v` leaves a connected graph.
* `exists_order_of_not_complete`: Lemma `lem:eligible` together with the induction hypothesis.
-/

@[expose] public section

namespace Eppdc.Leaf

open Eppdc SimpleGraph TwoConn

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W C D : Finset V} {v x : V}

omit [DecidableEq V] in
/-- The components of the graph induced on `S`, as a list. -/
theorem exists_compList (G : SimpleGraph V) (S : Finset V) :
    ∃ L : List (Finset V), L.Nodup ∧ (∀ C, C ∈ L ↔ IsComp G S C) := by
  classical
  refine ⟨(S.powerset.filter fun C => IsComp G S C).toList, Finset.nodup_toList _, fun C => ?_⟩
  rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.sub, h⟩⟩

/-- **Lemma `ind:contacts`.**  If every bridge has a side with exactly one vertex, then `v` has at
least two neighbours in every component of `G - v` that has more than one vertex and is not the whole
graph `G - v`. -/
theorem two_neighbours (hb : ¬ HasBigBridge G W) (hW : Conn G W) (hv : v ∈ W)
    (hC : IsComp G (W.erase v) C) (h2 : 2 ≤ C.card) (ho : ∃ w ∈ W, w ≠ v ∧ w ∉ C) :
    ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  obtain ⟨a, ha, hva⟩ := hC.exists_adj hW hv
  by_contra hcon
  push Not at hcon
  have hCW : C ⊆ W := hC.sub.trans (Finset.erase_subset _ _)
  have hvC : v ∉ C := fun h => Finset.notMem_erase v W (hC.sub h)
  obtain ⟨w, hw, hwv, hwC⟩ := ho
  refine hb ⟨C, a, v, hCW, ha, hv, hvC, hva.symm, h2, ?_, fun c hc b hb' hcb => ?_⟩
  · have : ({v, w} : Finset V) ⊆ W \ C := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp [*]
    have h3 := Finset.card_le_card this
    rwa [Finset.card_pair hwv.symm] at h3
  · obtain ⟨hbW, hbC⟩ := Finset.mem_sdiff.1 hb'
    have hbv : b = v := by
      by_contra hne
      exact hbC (hC.closed c hc b (Finset.mem_erase.2 ⟨hne, hbW⟩) hcb)
    subst hbv
    refine ⟨?_, rfl⟩
    by_contra hne
    exact hcon c hc a ha hne hcb.symm hva

/-- Deleting a component of `G - v` from a connected graph leaves a connected graph. -/
theorem conn_sdiff_comp (hW : Conn G W) (hv : v ∈ W) (hC : IsComp G (W.erase v) C) :
    Conn G (W \ C) := by
  have hvC : v ∉ C := fun h => Finset.notMem_erase v W (hC.sub h)
  refine ⟨⟨v, Finset.mem_sdiff.2 ⟨hv, hvC⟩⟩, ?_⟩
  rintro X ⟨a, ha, hX⟩ hcl t ht
  obtain ⟨haW, haC⟩ := Finset.mem_sdiff.1 ha
  obtain ⟨htW, htC⟩ := Finset.mem_sdiff.1 ht
  have hvm : v ∈ W \ C := Finset.mem_sdiff.2 ⟨hv, hvC⟩
  have hout : ∀ p ∈ C, ∀ q ∈ W, q ∉ C → G.Adj p q → q = v := fun p hp q hq hqC hpq => by
    by_contra hne
    exact hqC (hC.closed p hp q (Finset.mem_erase.2 ⟨hne, hq⟩) hpq)
  have := hW.2 (fun t => (t ∉ C ∧ X t) ∨ (t ∈ C ∧ X v)) ⟨a, haW, Or.inl ⟨haC, hX⟩⟩ (by
    rintro p hp hXp q hq hpq
    by_cases hqC : q ∈ C
    · refine Or.inr ⟨hqC, ?_⟩
      rcases hXp with ⟨h1, h2⟩ | h
      · rwa [← hout q hqC p hp h1 hpq.symm]
      · exact h.2
    · refine Or.inl ⟨hqC, ?_⟩
      rcases hXp with ⟨h1, h2⟩ | h
      · exact hcl p (Finset.mem_sdiff.2 ⟨hp, h1⟩) h2 q (Finset.mem_sdiff.2 ⟨hq, hqC⟩) hpq
      · rw [hout p h.1 q hq hqC hpq]; exact h.2) t htW
  rcases this with h | h
  · exact h.2
  · exact absurd h.1 htC

/-- Lemma `lem:eligible` for a finite vertex set. -/
theorem exists_eligible_on (hC : Conn G C) (hn : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ x, Eligible G C x := by
  obtain ⟨a, ha, b, hb, hab, hnab⟩ := hn
  obtain ⟨n, hc⟩ : ∃ n, C.card = n + 1 :=
    ⟨C.card - 1, by have := Finset.card_pos.2 ⟨a, ha⟩; omega⟩
  obtain ⟨f, hf, -⟩ := Compute.exists_embedding hc ha
  obtain ⟨i, rfl⟩ := Compute.exists_of_map_univ hf ha
  obtain ⟨j, rfl⟩ := Compute.exists_of_map_univ hf hb
  obtain ⟨y, hy⟩ := exists_eligible (G.comap f) ((Compute.connected_comap_iff hf).2 (conn_iff.1 hC))
    ⟨i, j, fun e => hab (congrArg f e), hnab⟩
  exact ⟨f y, (Compute.eligible_comap_iff hf y).1 hy⟩

/-- A connected graph with at least five and fewer than `n` vertices that is not complete has a
flexible order (Lemma `lem:eligible` and `(ind:IH)`). -/
theorem exists_order_of_not_complete {n : ℕ} (ih : RootBelow.{u} n) (hC : Conn G C)
    (h5 : 5 ≤ C.card) (hlt : C.card < n) (hn : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ x, HasFlexibleOrderFrom G C x := by
  obtain ⟨x, hx⟩ := exists_eligible_on hC hn
  exact ⟨x, ih V G C x (conn_iff.1 hC) h5 hlt hx⟩

end Eppdc.Leaf
