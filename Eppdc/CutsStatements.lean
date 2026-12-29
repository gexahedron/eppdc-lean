module

public import Eppdc.StepStatements
public import Eppdc.SmallStatements

/-!
# The cut-vertex sections: trusted interface statements

Sections 10 to 12 of the paper treat a connected graph with a cut vertex.  Three results of
Section 10 are used throughout these sections.  They are stated here, so that the parts of these
sections can be formalised independently of each other.

* `CutSetup G W`: the standing assumptions of Sections 10 to 12.
* `IsComponentAt G W c D`: `D` is a component of the graph obtained by deleting `c`.
* `LeafOrderStatement`: Lemma `cuts:leaf-order`.
* `GlueOrder`, `CutGlueStatement`: Lemma `cuts:glue`.
* `IsFourOrder`, `SweepStatement`: Lemma `cuts:sweep`.
* `BarbellStatement`: the first assertion of Proposition `finite:barbell`, a closed statement.
* `ChainStatement`: Proposition `finite:chain`, a closed statement.
* `ThreeTrianglesStatement`: Lemma `cutsb:three-triangles`, a closed statement.
* `CutDisconnectedStatement`: Proposition `cuts:disconnected`.
* `CutEdgeStatement`: Proposition `cutsb:edge` for `n ≥ 7`.
* `CutAppendStatement`, `CutPrefixStatement`, `CutLongStatement`: Lemmas `cutsb:append-J` and
  `cutsb:prefix` and Proposition `cutsb:long`.

In the last two statements `v` is a cut vertex, `Y` is the vertex set of the component of the
graph without `v` that contains `x`, and the set `J` of the paper is `Y.erase x`.

A double system on the order `v, Q` is encoded as in `Eppdc/DenseStatements.lean`: the order
`v, Q` is *strongly double* if `∃ 𝔖, StrongDouble E v 𝔖` for the ordered graph `E = v, Q`, and the
port `F` is the start `(v, true)`.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

variable {V : Type u} [DecidableEq V]

/-- The standing assumptions of Sections 10 to 12 on the graph induced on `W` (`ind:setup`,
`(ind:IH)` and `cuts:eq-standing`): it is connected, the Rooted order theorem holds for all graphs
with at least five and fewer than `|W|` vertices, and every bridge has a side with exactly one
vertex. -/
structure CutSetup (G : SimpleGraph V) (W : Finset V) : Prop where
  connected : (G.induce (W : Set V)).Connected
  ih : RootBelow.{u} W.card
  bridges : ¬ HasBigBridge G W

/-- `D` is the vertex set of a component of the graph obtained from the graph induced on `W` by
deleting the vertex `c`. -/
def IsComponentAt (G : SimpleGraph V) (W : Finset V) (c : V) (D : Finset V) : Prop :=
  D ⊆ W ∧ c ∉ D ∧ (G.induce (D : Set V)).Connected ∧
    ∀ d ∈ D, ∀ w ∈ W, w ≠ c → G.Adj d w → w ∈ D

/-- Lemma `cuts:leaf-order`, under the induction hypothesis for graphs with fewer than `n`
vertices: `K` is connected with `2 ≤ |K| ≤ n - 2` and is not a triangle, and `w ∉ K` has exactly
one neighbour in `K`.  Then the graph on `K ∪ {w}` has a flexible order with smallest vertex `w`.
The order with greatest vertex `w` is the reverse of such an order. -/
def LeafOrderStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (K : Finset V) (w c : V) (n : ℕ),
    RootBelow.{u} n → (G.induce (K : Set V)).Connected → 2 ≤ K.card → K.card + 2 ≤ n →
    ¬ (K.card = 3 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) →
    w ∉ K → c ∈ K → G.Adj w c → (∀ a ∈ K, G.Adj w a → a = c) →
    HasFlexibleOrderFrom G (insert w K) w

/-- A flexible order of the graph induced on `W` in which the vertices of `D` are greater than all
others and appear in the order given by `g`. -/
def GlueOrder (G : SimpleGraph V) (W D : Finset V) (g : V → ℤ) : Prop :=
  ∃ (r : V → ℤ) (hr : Set.InjOn r W), IsFlexible (OGraph.induce G W r hr) ∧
    (∀ b ∈ W, b ∉ D → ∀ d ∈ D, r b < r d) ∧ ∀ a ∈ D, ∀ b ∈ D, (r a < r b ↔ g a < g b)

/-- Lemma `cuts:glue`: `c` is a cut vertex and `D` is a component of the graph without `c` that has
at least two vertices.  If (i) the given order of `D` is flexible, or (ii) the order `c, D` gives a
fully linked single unit, that is, the systems on `c, D` whose arm at `c⁺` is nontrivial form a
flexible set, or (iii) the order `c, D` is strongly double, then the whole graph has a flexible
order in which the vertices of `D` are greater than all others and appear in the given order. -/
def CutGlueStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (c : V) (D : Finset V),
    CutSetup G W → c ∈ W → IsComponentAt G W c D → (∃ w ∈ W, w ≠ c ∧ w ∉ D) → 2 ≤ D.card →
    (∀ (g : V → ℤ) (hg : Set.InjOn g D), IsFlexible (OGraph.induce G D g hg) → GlueOrder G W D g) ∧
    (∀ (g : V → ℤ) (hg : Set.InjOn g (insert c D : Finset V)), (∀ d ∈ D, g c < g d) →
      FlexibleSet (OGraph.induce G (insert c D) g hg)
        {σ | IsSystem (OGraph.induce G (insert c D) g hg) σ ∧ σ (c, true) ≠ [c]} →
      GlueOrder G W D g) ∧
    (∀ (g : V → ℤ) (hg : Set.InjOn g (insert c D : Finset V)),
      (∃ 𝔖, StrongDouble (OGraph.induce G (insert c D) g hg) c 𝔖) → GlueOrder G W D g)

/-- The vertices of `J`, in the order of `E`, form the square, the paw or the diamond of `lem:four`
in the order given there. -/
def IsFourOrder (E : OGraph V) (J : Finset V) : Prop :=
  ∃ (H : SimpleGraph (Fin 4)) (e : Fin 4 → V),
    (H = squareFour ∨ H = pawFour ∨ H = diamondFour) ∧
    (∀ a b, a < b → E.rank (e a) < E.rank (e b)) ∧ (∀ y, y ∈ J ↔ ∃ a, e a = y) ∧
    ∀ a b, (E.graph.Adj (e a) (e b) ↔ H.Adj a b)

/-- Lemma `cuts:sweep`: `E` is the ordered graph `v, J, x`, where `j` is the greatest vertex of
`J`, the vertices `v` and `x` are adjacent, both are adjacent to `j`, and each has a further
contact in `J`.  If (i) the order of `J` is flexible, or (ii) `J` is a square, a paw or a diamond
ordered as in `lem:four` and `v` and `x` are complete to `J`, then the double systems on `v, J, x`
in which the arm at `F` begins with the edge `vx` form a flexible set.  In particular the order
`v, J, x` is strongly double with one mark. -/
def SweepStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (E : OGraph V) (v x j : V) (J : Finset V) (hJ : J ⊆ E.verts),
    (∀ y, y ∈ E.verts ↔ y = v ∨ y = x ∨ y ∈ J) → v ∉ J → x ∉ J → v ≠ x →
    (∀ y ∈ J, E.rank v < E.rank y ∧ E.rank y < E.rank x) →
    j ∈ J → (∀ y ∈ J, E.rank y ≤ E.rank j) →
    E.graph.Adj v x → E.graph.Adj v j → E.graph.Adj x j →
    (∃ y ∈ J, y ≠ j ∧ E.graph.Adj v y) → (∃ y ∈ J, y ≠ j ∧ E.graph.Adj x y) →
    (IsFlexible (E.sub J hJ) ∨
      (IsFourOrder E J ∧ ∀ y ∈ J, E.graph.Adj v y ∧ E.graph.Adj x y)) →
    ∃ 𝔖, StrongDouble E v 𝔖 ∧ ∀ σ ∈ 𝔖, (σ (v, true)).take 2 = [v, x]

/-- Two triangles `acb` and `edf` joined by the bridge `cd` (Section `s:barbell`), where
`a, c, e, d, b, f` are `0, 1, 2, 3, 4, 5`. -/
def barbellSix : SimpleGraph (Fin 6) :=
  .fromEdgeSet {s(0, 1), s(0, 4), s(1, 4), s(2, 3), s(2, 5), s(3, 5), s(1, 3)}

/-- Proposition `finite:barbell`, first assertion: the order `a < c < e < d < b < f` of two
triangles joined by a bridge is flexible. -/
def BarbellStatement : Prop :=
  IsFlexible (natOrder barbellSix)

/-- The chain of three triangles `avb`, `xvu`, `cud` (Section `s:chain`), where
`x, a, v, c, u, b, d` are `0, 1, 2, 3, 4, 5, 6`. -/
def chainSeven : SimpleGraph (Fin 7) :=
  .fromEdgeSet {s(1, 2), s(1, 5), s(2, 5), s(0, 2), s(0, 4), s(2, 4), s(3, 4), s(3, 6), s(4, 6)}

/-- Proposition `finite:chain`: the order `x < a < v < c < u < b < d` of the chain of three
triangles is flexible. -/
def ChainStatement : Prop :=
  IsFlexible (natOrder chainSeven)

/-- Three triangles `a_i v b_i` with the common vertex `v`, where `a_1, a_2, a_3, v, b_1, b_2, b_3`
are `0, 1, 2, 3, 4, 5, 6`. -/
def threeTrianglesSeven : SimpleGraph (Fin 7) :=
  .fromEdgeSet {s(0, 3), s(0, 4), s(3, 4), s(1, 3), s(1, 5), s(3, 5), s(2, 3), s(2, 6), s(3, 6)}

/-- Lemma `cutsb:three-triangles`: the order `a_1, a_2, a_3, v, b_1, b_2, b_3` is flexible. -/
def ThreeTrianglesStatement : Prop :=
  IsFlexible (natOrder threeTrianglesSeven)

/-- Proposition `cuts:disconnected`: under the standing assumptions, if `n ≥ 7`, the vertex `x` is
eligible and has at least two neighbours, `v` is a cut vertex, `Y` is the component of `x` after
deleting `v`, and `J = Y - x` is disconnected, then there is a flexible order with smallest vertex
`x`. -/
def CutDisconnectedStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x v : V) (Y : Finset V),
    CutSetup G W → 7 ≤ W.card → Eligible G W x →
    (∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj x a ∧ G.Adj x b) →
    IsCutVertexOn G W v → IsComponentAt G W v Y → x ∈ Y →
    ¬ (G.induce ((Y.erase x : Finset V) : Set V)).Connected → HasFlexibleOrderFrom G W x

/-- Proposition `cutsb:edge` for `n ≥ 7`: the same situation with `|Y| = 2`. -/
def CutEdgeStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x v : V) (Y : Finset V),
    CutSetup G W → 7 ≤ W.card → Eligible G W x →
    (∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj x a ∧ G.Adj x b) →
    IsCutVertexOn G W v → IsComponentAt G W v Y → x ∈ Y → Y.card = 2 → HasFlexibleOrderFrom G W x

/-- Lemma `cutsb:append-J`: in the same situation, if `vx` is an edge and the graph on `v + J` has a
flexible order with smallest vertex `v`, then there is a flexible order with smallest vertex `x`. -/
def CutAppendStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x v : V) (Y : Finset V),
    CutSetup G W → Eligible G W x → (∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj x a ∧ G.Adj x b) →
    IsCutVertexOn G W v → IsComponentAt G W v Y → x ∈ Y → G.Adj v x →
    HasFlexibleOrderFrom G (insert v (Y.erase x)) v → HasFlexibleOrderFrom G W x

/-- Lemma `cutsb:prefix`: in the same situation, if `vx` is not an edge and `y ∈ J` is adjacent to
`x` and to `v`, then the graph on `{x, y} ∪ B`, where `B = W \ Y`, has a flexible order whose two
smallest vertices are `x` and `y`, in this order. -/
def CutPrefixStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x v y : V) (Y : Finset V),
    CutSetup G W → Eligible G W x → (∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj x a ∧ G.Adj x b) →
    IsCutVertexOn G W v → IsComponentAt G W v Y → x ∈ Y → ¬ G.Adj v x →
    y ∈ Y → y ≠ x → G.Adj y x → G.Adj y v →
    ∃ (r : V → ℤ) (hr : Set.InjOn r (insert x (insert y (W \ Y)) : Finset V)),
      IsFlexible (OGraph.induce G (insert x (insert y (W \ Y))) r hr) ∧ r x < r y ∧
        ∀ b ∈ W \ Y, r y < r b

/-- Proposition `cutsb:long`: in the same situation, if `J = Y - x` is connected and has at least
four vertices, then there is a flexible order with smallest vertex `x`. -/
def CutLongStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x v : V) (Y : Finset V),
    CutSetup G W → Eligible G W x → (∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj x a ∧ G.Adj x b) →
    IsCutVertexOn G W v → IsComponentAt G W v Y → x ∈ Y →
    (G.induce ((Y.erase x : Finset V) : Set V)).Connected → 4 ≤ (Y.erase x).card →
    HasFlexibleOrderFrom G W x

end Eppdc
