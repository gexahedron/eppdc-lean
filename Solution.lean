module

public import Eppdc.Claims

/-!
# Graph Puzzles VIII.1 — Eulerian perfect path double covers

These six declarations instantiate the independent comparison targets using
the results proved in Eppdc.Claims.
-/

@[expose] public section

namespace Eppdc.GP81

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Covers from a circular order.**  For every circular order `c` of the vertices of a finite
graph there is a perfect path double cover in which every non-isolated vertex is an end of exactly
two members, whose end edges at the vertex are its first and its last edge in the clockwise order,
and whose transitions at the vertex are the pairs of consecutive edges, each used once. -/
theorem circle_cover (G : SimpleGraph V) {n : ℕ} (c : V ≃ Fin n) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsCircleCover c :=
  Claims.circle_cover G c

/-- **The theorem of Li.**  Every finite graph has a perfect path double cover. -/
theorem perfect_path_double_cover (G : SimpleGraph V) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC :=
  Claims.perfect_path_double_cover G

/-- **Compatible covers.**  A finite graph without isolated vertices has a compatible perfect path
double cover if and only if it has no vertex of degree one. -/
theorem compatible_iff (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, ∃ w, G.Adj v w) :
    (∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC ∧ P.IsCompatible) ↔
      ∀ v, G.degree v ≠ 1 :=
  Claims.compatible_iff G hG

/-- **Compatible covers, second assertion.**  A `2`-edge-connected finite graph with at least two
vertices has a compatible perfect path double cover. -/
theorem compatible_of_isEdgeConnected_two [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsEdgeConnected 2) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC ∧ P.IsCompatible :=
  Claims.compatible_of_isEdgeConnected_two G hG

/-- **The Rooted order theorem.**  A connected graph with at least five vertices has, for every
eligible vertex `x`, a flexible order whose smallest vertex is `x`. -/
theorem rooted_order : RootStatement.{u} :=
  Claims.rooted_order

/-- **The main theorem.**  Every connected finite graph has an Eulerian perfect path double
cover. -/
theorem eulerian_perfect_path_double_cover (G : SimpleGraph V) (hG : G.Connected) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC ∧ P.IsEulerian :=
  Claims.eulerian_perfect_path_double_cover G hG

end Eppdc.GP81
