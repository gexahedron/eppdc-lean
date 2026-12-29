module

public import Eppdc.Compute.Order5.Part1

/-!
# The Rooted order theorem for five vertices

The list `certs5_1` contains one graph for each of the 38 isomorphism types of connected graphs of
order five with an eligible root.
-/

@[expose] public section

namespace Eppdc.Compute

open SimpleGraph

universe u

/-- The graphs of order five whose natural order is certified. -/
def reps5 : List ℕ := certs5_1.map Prod.fst

theorem reps5_flexible : ∀ c ∈ reps5, IsFlexible (natGraph 5 c) :=
  certsOK_sound (k := 2) (by norm_num) certs5_1_ok

theorem classify5 : classifyB 5 reps5 = true := by decide +kernel

/-- **The Rooted order theorem for `W.card = 5`** (the case `|W| = 5` of `th:root`). -/
theorem root_card_five {V : Type u} [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x : V)
    (hG : (G.induce (W : Set V)).Connected) (hW : W.card = 5) (hx : Eligible G W x) :
    HasFlexibleOrderFrom G W x :=
  hasFlexibleOrderFrom_of_classify reps5 classify5 reps5_flexible G W x hG hW hx

/-- The Rooted order theorem for graphs on `Fin 5`. -/
theorem root_fin_five (G : SimpleGraph (Fin 5)) (x : Fin 5) (hG : G.Connected)
    (hx : Eligible G Finset.univ x) : HasFlexibleOrderFrom G Finset.univ x :=
  root_card_five G Finset.univ x
    (by rw [Finset.coe_univ]; exact (induceUnivIso G).connected_iff.2 hG) rfl hx

end Eppdc.Compute
