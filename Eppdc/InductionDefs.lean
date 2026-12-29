module

public import Eppdc.DenseStatements

/-!
# The induction: trusted definitions and small closed statements

* `RootBelow n`: the induction hypothesis `(ind:IH)` of Section 8, the Rooted order theorem for all
  connected graphs with at least five and fewer than `n` vertices.
* `natOrder G`: a graph on `Fin n` in the natural order `0 < 1 < ⋯`.
* `SevenStatement`: three explicit ordered graphs with five vertices are flexible.  They occur in the
  proof of Lemma `ind:Htwo` for `n = 7`.
* `PawRelaxedStatement`: the last assertion of Lemma `lem:four`, a flexible set of relaxed systems on
  the paw.

The two closed statements are proved by computation in `Eppdc.Compute`.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

/-- The induction hypothesis `(ind:IH)`: every connected graph with at least five and fewer than
`n` vertices has a flexible order whose smallest vertex is any prescribed eligible vertex. -/
def RootBelow (n : ℕ) : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x : V),
    (G.induce (W : Set V)).Connected → 5 ≤ W.card → W.card < n → Eligible G W x →
    HasFlexibleOrderFrom G W x

/-- The graph `G` on `Fin n` in the natural order. -/
def natOrder {n : ℕ} (G : SimpleGraph (Fin n)) : OGraph (Fin n) :=
  OGraph.ofGraph G (fun i => (i.1 : ℤ)) fun _ _ h => Fin.ext (Int.ofNat_inj.1 h)

/-- Case `(2,3,1)` in the proof of `ind:Htwo`: the vertices `x, y, u, u₁, w` are `0, …, 4`. -/
def seven231 : SimpleGraph (Fin 5) :=
  .fromEdgeSet {s(0, 1), s(1, 2), s(1, 3), s(2, 3), s(2, 4), s(3, 4)}

/-- Case `(3,2,1)` in the proof of `ind:Htwo`: the vertices `x, y₁, y, u, w` are `0, …, 4`. -/
def seven321 : SimpleGraph (Fin 5) :=
  .fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3), s(3, 4)}

/-- Case `(2,2,2)` with adjacent `w, w'` in the proof of `ind:Htwo`: the vertices `x, y, u, w', w`
are `0, …, 4`. -/
def seven222 : SimpleGraph (Fin 5) :=
  .fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(2, 4), s(3, 4)}

/-- The three graphs with five vertices in the proof of `ind:Htwo` for `n = 7` are flexible in the
natural order. -/
def SevenStatement : Prop :=
  IsFlexible (natOrder seven231) ∧ IsFlexible (natOrder seven321) ∧ IsFlexible (natOrder seven222)

/-- The paw of `lem:four` with the edges `02`, `12`, `13`, `23`. -/
def pawFour : SimpleGraph (Fin 4) := .fromEdgeSet {s(0, 2), s(1, 2), s(1, 3), s(2, 3)}

/-- The last assertion of `lem:four`: on the paw in the natural order there is a flexible set of
relaxed systems in which the path at `1⁺` is an arbitrary path with first vertex `1`. -/
def PawRelaxedStatement : Prop :=
  ∃ 𝔖 : Set (Start (Fin 4) → List (Fin 4)), RelaxedFlexibleSet (natOrder pawFour) {(1, true)} 𝔖

end Eppdc
