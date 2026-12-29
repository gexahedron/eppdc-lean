module

public import Eppdc.InductionDefs

/-!
# The cases of the induction with a cut vertex: trusted statements

The proof of the Rooted order theorem for a connected graph with `n ≥ 7` vertices and an eligible
vertex `x` distinguishes the cases of Lemma `ind:cases`:

* (a) there is a bridge both of whose sides have at least two vertices (`HasBigBridge`):
  Lemma `ind:bridge`, `BridgeStepStatement`;
* (b) there is no such bridge and `x` has degree one: Proposition `ind:leaf`, `LeafStepStatement`;
* (c) there is no cut vertex: Proposition `ind:twoconn` (`Eppdc.TwoConn.twoConn`);
* (d) there is no such bridge, `x` has degree at least two and there is a cut vertex:
  Proposition `cutsb:summary`, `CutStepStatement`.

The graphs with five and six vertices are treated by computation in `Eppdc.Compute`.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

variable {V : Type u}

/-- The graph induced on `W` has a bridge `uv` both of whose sides have at least two vertices: `A`
is the side of `u`, and `uv` is the only edge between `A` and `W \ A`. -/
def HasBigBridge [DecidableEq V] (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∃ (A : Finset V) (u v : V), A ⊆ W ∧ u ∈ A ∧ v ∈ W ∧ v ∉ A ∧ G.Adj u v ∧
    2 ≤ A.card ∧ 2 ≤ (W \ A).card ∧ ∀ a ∈ A, ∀ b ∈ W \ A, G.Adj a b → a = u ∧ b = v

/-- `v` is a cut vertex of the graph induced on `W`. -/
def IsCutVertexOn (G : SimpleGraph V) (W : Finset V) (v : V) : Prop :=
  v ∈ W ∧ ¬ (G.induce {w | w ∈ W ∧ w ≠ v}).Connected

/-- Lemma `ind:bridge` for `n ≥ 7`. -/
def BridgeStepStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x : V),
    (G.induce (W : Set V)).Connected → 7 ≤ W.card → Eligible G W x → HasBigBridge G W →
    RootBelow.{u} W.card → HasFlexibleOrderFrom G W x

/-- Proposition `ind:leaf` for `n ≥ 7`: every bridge has a side with exactly one vertex, and `x`
has exactly one neighbour. -/
def LeafStepStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x : V),
    (G.induce (W : Set V)).Connected → 7 ≤ W.card → Eligible G W x → ¬ HasBigBridge G W →
    (∃ v ∈ W, G.Adj x v ∧ ∀ w ∈ W, G.Adj x w → w = v) →
    RootBelow.{u} W.card → HasFlexibleOrderFrom G W x

/-- Proposition `cutsb:summary` for `n ≥ 7`: every bridge has a side with exactly one vertex, `x`
has at least two neighbours, and the graph has a cut vertex. -/
def CutStepStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x : V),
    (G.induce (W : Set V)).Connected → 7 ≤ W.card → Eligible G W x → ¬ HasBigBridge G W →
    (∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj x a ∧ G.Adj x b) → (∃ v, IsCutVertexOn G W v) →
    RootBelow.{u} W.card → HasFlexibleOrderFrom G W x

end Eppdc
