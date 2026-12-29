module

public import Eppdc.Main.Cover
public import Eppdc.Main.Eligible
public import Eppdc.Main.Small
public import Eppdc.Main.Complete

/-!
# The main theorem from the Rooted order theorem
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

/-- The statement of the Rooted order theorem `th:root`. -/
def RootStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x : V),
    (G.induce (W : Set V)).Connected → 5 ≤ W.card → Eligible G W x → HasFlexibleOrderFrom G W x

/-- Inducing on all vertices gives the ordered graph on `G` itself. -/
theorem OGraph.induce_univ {V : Type u} [Fintype V] (G : SimpleGraph V) (r : V → ℤ)
    (hr : Set.InjOn r (Finset.univ : Finset V)) (hr' : Function.Injective r) :
    OGraph.induce G Finset.univ r hr = OGraph.ofGraph G r hr' := by
  have : (OGraph.induce G Finset.univ r hr).graph = G := by
    ext a b
    simp [OGraph.induce]
  unfold OGraph.ofGraph
  rw [OGraph.mk.injEq]
  exact ⟨this, rfl, rfl⟩

/-- A graph with a flexible order has an Eulerian perfect path double cover. -/
theorem exists_eulerian_of_hasFlexibleOrder {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) (h : HasFlexibleOrderFrom G Finset.univ x) :
    ∃ P : PathFamily G V, P.IsPPDC ∧ P.IsEulerian := by
  obtain ⟨r, hr, -, hf⟩ := h
  have hr' : Function.Injective r := fun a b hab =>
    hr (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab
  rw [OGraph.induce_univ G r hr hr'] at hf
  obtain ⟨σ, hσ, hc⟩ := hf (OGraph.flipMatching _)
  exact exists_eulerian_of_system G r hr' σ hσ hc

/-- Connected graphs with at most four vertices have Eulerian perfect path double covers. -/
theorem exists_eulerian_of_card_le_four {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) (h : Fintype.card V ≤ 4) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC ∧ P.IsEulerian := by
  by_cases h3 : 3 ≤ Fintype.card V
  · exact (hasCyclicCover_of_card G hG (by omega)).exists_eulerian
  · -- one or two vertices: the graph is complete
    refine exists_eulerian_of_complete G (fun a b hab => ?_) hG.nonempty
    have : Nontrivial V := ⟨a, b, hab⟩
    obtain ⟨c, hc⟩ := hG.preconnected.exists_adj_of_nontrivial a
    by_cases hcb : c = b
    · exact hcb ▸ hc
    · exfalso
      have := Finset.card_le_univ ({a, b, c} : Finset V)
      rw [Finset.card_eq_three.2 ⟨a, b, c, hab, hc.ne, fun h => hcb h.symm, rfl⟩] at this
      omega

/-- The main theorem from the Rooted order theorem. -/
theorem main_of_root (hroot : RootStatement.{u}) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC ∧ P.IsEulerian := by
  by_cases h4 : Fintype.card V ≤ 4
  · exact exists_eulerian_of_card_le_four G hG h4
  by_cases hc : ∀ a b : V, a ≠ b → G.Adj a b
  · exact exists_eulerian_of_complete G hc hG.nonempty
  push Not at hc
  obtain ⟨x, hx⟩ := exists_eligible G hG hc
  have hu : (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
    rw [Finset.coe_univ]
    exact (induceUnivIso G).connected_iff.2 hG
  obtain ⟨P, hP⟩ := exists_eulerian_of_hasFlexibleOrder G x
    (hroot V G Finset.univ x hu (by rw [Finset.card_univ]; omega) hx)
  exact ⟨V, inferInstance, P, hP⟩

end Eppdc
