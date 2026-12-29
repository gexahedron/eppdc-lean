module

public import Eppdc.Assembly
public import Eppdc.Circle
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# The results of the paper

The theorems of "Eulerian perfect path double covers" in the form in which they are stated there.
All definitions that occur in the statements are in `Eppdc/Defs.lean`, `Eppdc/CircleDefs.lean`,
`Eppdc/SystemDefs.lean` and `Eppdc/Main/FromRoot.lean` (`RootStatement`).

* `eulerian_perfect_path_double_cover` : the main theorem (the conjecture of Bondy);
* `rooted_order` : the Rooted order theorem;
* `circle_cover` : covers from a circular order;
* `perfect_path_double_cover` : the theorem of Li;
* `compatible_iff`, `compatible_of_isEdgeConnected_two` : compatible perfect path double covers
  (the problem of Fouquet and Vanherpe).

No theorem of this file has a hypothesis that is not in the paper's statement, and the axioms used
are `propext`, `Classical.choice` and `Quot.sound` (see `Audit/Axioms.lean`).
-/

@[expose] public section

namespace Eppdc.Claims

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Covers from a circular order.**  For every circular order `c` of the vertices of a finite
graph there is a perfect path double cover in which every non-isolated vertex is an end of exactly
two members, whose end edges at the vertex are its first and its last edge in the clockwise order,
and whose transitions at the vertex are the pairs of consecutive edges, each used once. -/
theorem circle_cover (G : SimpleGraph V) {n : ℕ} (c : V ≃ Fin n) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsCircleCover c :=
  exists_circleCover G c

/-- **The theorem of Li.**  Every finite graph has a perfect path double cover. -/
theorem perfect_path_double_cover (G : SimpleGraph V) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC :=
  exists_ppdc G

/-- **Compatible covers.**  A finite graph without isolated vertices has a compatible perfect path
double cover if and only if it has no vertex of degree one. -/
theorem compatible_iff (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, ∃ w, G.Adj v w) :
    (∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC ∧ P.IsCompatible) ↔
      ∀ v, G.degree v ≠ 1 :=
  exists_compatible_iff G hG

/-- **Compatible covers, second assertion.**  A `2`-edge-connected finite graph with at least two
vertices has a compatible perfect path double cover. -/
theorem compatible_of_isEdgeConnected_two [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsEdgeConnected 2) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC ∧ P.IsCompatible := by
  have hd : ∀ v, 2 ≤ G.degree v := fun v => by
    have h := hG.le_degree (u := v)
    exact_mod_cast h
  refine (exists_compatible_iff G fun v => ?_).2 fun v => by have := hd v; omega
  exact (G.degree_pos_iff_exists_adj v).1 (by have := hd v; omega)

/-- **The Rooted order theorem.**  A connected graph with at least five vertices has, for every
eligible vertex `x`, a flexible order whose smallest vertex is `x`. -/
theorem rooted_order : RootStatement.{u} := root

/-- **The main theorem.**  Every connected finite graph has an Eulerian perfect path double
cover. -/
theorem eulerian_perfect_path_double_cover (G : SimpleGraph V) (hG : G.Connected) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC ∧ P.IsEulerian :=
  main_of_root root G hG

end Eppdc.Claims
