module

public import Eppdc.SystemDefs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Lattice

/-!
# Eligible vertices (`lem:eligible`)
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

/-- A connected graph with at least two vertices has, for every vertex `c`, a vertex `x ≠ c`
whose deletion leaves a connected graph (a vertex at the greatest distance from `c`). -/
theorem exists_ne_connected_delete {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (c : V) (hc : ∃ d, d ≠ c) :
    ∃ x, x ≠ c ∧ (G.induce {v | v ≠ x}).Connected := by
  obtain ⟨x, hx⟩ := haveI : Nonempty V := ⟨c⟩; Finite.exists_max fun v => G.dist v c
  have hxc : x ≠ c := by
    rintro rfl
    obtain ⟨d, hd⟩ := hc
    have h1 := hx d
    have h2 := hG.pos_dist_of_ne hd
    simp only [dist_self] at h1
    omega
  refine ⟨x, hxc, ?_⟩
  have key : ∀ (u c' : V) (p : G.Walk u c') (_ : p.length = G.dist u c')
      (_ : ∀ v, G.dist v c' ≤ G.dist x c') (hu : u ≠ x) (hc' : c' ≠ x),
      (G.induce {v | v ≠ x}).Reachable ⟨u, hu⟩ ⟨c', hc'⟩ := by
    intro u c' p
    induction p with
    | nil => intro _ _ _ _; exact .refl _
    | @cons u w c' h q ih =>
      intro hp hm hu hc'
      rw [Walk.length_cons] at hp
      have h1 : G.dist w c' ≤ q.length := dist_le q
      have h2 : G.dist u c' ≤ G.dist w c' + 1 := by
        obtain ⟨q', hq'⟩ := q.reachable.exists_walk_length_eq_dist
        have := dist_le (Walk.cons h q')
        rwa [Walk.length_cons, hq'] at this
      have hw : w ≠ x := by
        rintro rfl
        have := hm u
        omega
      have h3 : (G.induce {v | v ≠ x}).Adj ⟨u, hu⟩ ⟨w, hw⟩ := h
      exact h3.reachable.trans (ih (by omega) hm hw hc')
  have : Nonempty {v | v ≠ x} := ⟨⟨c, hxc.symm⟩⟩
  have hr : ∀ u : {v | v ≠ x}, (G.induce {v | v ≠ x}).Reachable u ⟨c, hxc.symm⟩ := by
    rintro ⟨u, hu⟩
    obtain ⟨p, hp⟩ := (hG u c).exists_walk_length_eq_dist
    exact key u c p hp hx hu hxc.symm
  exact ⟨fun a b => (hr a).trans (hr b).symm⟩

/-- `lem:eligible`. -/
theorem exists_eligible {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected)
    (hnc : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b) : ∃ x, Eligible G Finset.univ x := by
  have hset : ∀ x : V, {v | v ∈ (Finset.univ : Finset V) ∧ v ≠ x} = {v | v ≠ x} := by
    intro x; ext v; simp
  obtain ⟨a, b, hab, hnab⟩ := hnc
  by_cases hcut : ∀ c, (G.induce {v | v ≠ c}).Connected
  · exact ⟨a, Finset.mem_univ _, by rw [hset]; exact hcut a, b, Finset.mem_univ _, hab.symm, hnab⟩
  · push Not at hcut
    obtain ⟨c, hc⟩ := hcut
    obtain ⟨x, hxc, hx⟩ := exists_ne_connected_delete G hG c (by
      by_cases h : a = c
      · exact ⟨b, fun h' => hab (h.trans h'.symm)⟩
      · exact ⟨a, h⟩)
    refine ⟨x, Finset.mem_univ _, by rw [hset]; exact hx, ?_⟩
    by_contra hcon
    push Not at hcon
    apply hc
    have : Nonempty {v | v ≠ c} := ⟨⟨x, hxc⟩⟩
    have hr : ∀ u : {v | v ≠ c}, (G.induce {v | v ≠ c}).Reachable ⟨x, hxc⟩ u := by
      rintro ⟨u, hu⟩
      by_cases hux : u = x
      · subst hux; exact .refl _
      · have h3 : (G.induce {v | v ≠ c}).Adj ⟨x, hxc⟩ ⟨u, hu⟩ := hcon u (Finset.mem_univ _) hux
        exact h3.reachable
    exact ⟨fun a b => (hr a).symm.trans (hr b)⟩

end Eppdc
