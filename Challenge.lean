module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Logic.Relation

/-!
# Graph Puzzles VIII.1 — Eulerian perfect path double covers

This challenge specifies six results for finite simple graphs. Paths are indexed,
and a trivial path contributes both of its ends to one vertex. An Eulerian cover
lists all its paths in one cyclic ordering with each vertex used once as a join.

The rooted order theorem first selects a vertex order, then answers every
matching of the starts. The remaining results prescribe ends and transitions
for an arbitrary circular order and characterize the existence of compatible
covers. The challenge imports only Mathlib.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

section

variable {V : Type u} {ι : Type*}

/-- An indexed family of paths of `G`. -/
structure PathFamily (G : SimpleGraph V) (ι : Type*) where
  /-- first vertex of the member -/
  fst : ι → V
  /-- last vertex of the member -/
  lst : ι → V
  /-- the member as a walk -/
  walk : ∀ i, G.Walk (fst i) (lst i)
  /-- every member is a path -/
  isPath : ∀ i, (walk i).IsPath

namespace PathFamily

variable {G : SimpleGraph V} (P : PathFamily G ι)

/-- The vertex at an end of a member: `(i, false)` is the first end of member `i`,
`(i, true)` its last end. A trivial member has two ends at its vertex. -/
def endVert (x : ι × Bool) : V := if x.2 then P.lst x.1 else P.fst x.1

/-- The neighbour of an end on its member (the vertex itself for a trivial member). -/
def endNbr (x : ι × Bool) : V :=
  if x.2 then (P.walk x.1).penultimate else (P.walk x.1).snd

/-- A perfect path double cover: every edge of `G` lies on exactly two members, and every
vertex is an end exactly twice. -/
structure IsPPDC [Fintype ι] [DecidableEq V] (P : PathFamily G ι) : Prop where
  edge_twice : ∀ e ∈ G.edgeSet,
    (Finset.univ.filter fun i => e ∈ (P.walk i).edges).card = 2
  end_twice : ∀ v, (Finset.univ.filter fun x : ι × Bool => P.endVert x = v).card = 2

/-- The cover is Eulerian: its members can be listed cyclically and oriented so that the
`k`-th member joins `v k` to `v (k + 1)`, where `v` enumerates all vertices. -/
def IsEulerian (P : PathFamily G ι) : Prop :=
  ∃ (n : ℕ) (σ : Fin n ≃ ι) (v : Fin n ≃ V) (flip : Fin n → Bool),
    ∀ k : Fin n, P.endVert (σ k, flip k) = v k ∧
      P.endVert (σ k, !flip k) = v (finRotate n k)

/-- The two ends at every vertex use different edges (a compatible cover in the sense of
Fouquet and Vanherpe). -/
def IsCompatible (P : PathFamily G ι) : Prop :=
  ∀ x y : ι × Bool, x ≠ y → P.endVert x = P.endVert y → P.endNbr x ≠ P.endNbr y

end PathFamily

/-- A perfect matching of a type of ports, as a fixed-point-free involution. -/
structure PerfMatching (S : Type*) where
  /-- the other port of the pair -/
  mate : S → S
  mate_mate : ∀ x, mate (mate x) = x
  mate_ne : ∀ x, mate x ≠ x

end

section

variable {V : Type u} {ι : Type*} {n : ℕ}

/-- The number of clockwise steps from `v` to `u` on the circle `c`. -/
def cwDist (c : V ≃ Fin n) (v u : V) : ℕ := ((c u : ℕ) + n - (c v : ℕ)) % n

/-- `u` is the first neighbour of `v` in clockwise order. -/
def IsFirstNbr (G : SimpleGraph V) (c : V ≃ Fin n) (v u : V) : Prop :=
  G.Adj v u ∧ ∀ w, G.Adj v w → cwDist c v u ≤ cwDist c v w

/-- `u` is the last neighbour of `v` in clockwise order. -/
def IsLastNbr (G : SimpleGraph V) (c : V ≃ Fin n) (v u : V) : Prop :=
  G.Adj v u ∧ ∀ w, G.Adj v w → cwDist c v w ≤ cwDist c v u

/-- `u'` immediately follows `u` in the clockwise list of the neighbours of `v`. -/
def IsNextNbr (G : SimpleGraph V) (c : V ≃ Fin n) (v u u' : V) : Prop :=
  G.Adj v u ∧ G.Adj v u' ∧ cwDist c v u < cwDist c v u' ∧
    ∀ w, G.Adj v w → cwDist c v w ≤ cwDist c v u ∨ cwDist c v u' ≤ cwDist c v w

namespace PathFamily

variable {G : SimpleGraph V} (P : PathFamily G ι)

/-- Member `i` passes through `v` at position `k + 1`, coming from `a` and going to `b`. -/
def HasTransitionAt (i : ι) (k : ℕ) (a v b : V) : Prop :=
  k + 2 ≤ (P.walk i).length ∧ (P.walk i).getVert k = a ∧
    (P.walk i).getVert (k + 1) = v ∧ (P.walk i).getVert (k + 2) = b

/-- A perfect path double cover with the end edges and transitions prescribed by the
circular order `c`. -/
structure IsCircleCover [Fintype ι] [DecidableEq V] (c : V ≃ Fin n) (P : PathFamily G ι) :
    Prop where
  ppdc : P.IsPPDC
  /-- at a non-isolated vertex the two ends use the edges to the first and last neighbour -/
  ends : ∀ v, (∃ w, G.Adj v w) → ∃ x y : ι × Bool, x ≠ y ∧ P.endVert x = v ∧
    P.endVert y = v ∧ IsFirstNbr G c v (P.endNbr x) ∧ IsLastNbr G c v (P.endNbr y)
  /-- every transition joins two consecutive neighbours -/
  transition_next : ∀ i k a v b, P.HasTransitionAt i k a v b →
    IsNextNbr G c v a b ∨ IsNextNbr G c v b a
  /-- every pair of consecutive neighbours is a transition exactly once -/
  transition_unique : ∀ v u u', IsNextNbr G c v u u' →
    ∃! ik : ι × ℕ, P.HasTransitionAt ik.1 ik.2 u v u' ∨ P.HasTransitionAt ik.1 ik.2 u' v u

end PathFamily

end

section

variable {V : Type u}

/-- An ordered graph inside the ambient vertex type `V`. -/
structure OGraph (V : Type u) where
  /-- the graph; all its edges have both ends in `verts` -/
  graph : SimpleGraph V
  /-- the vertex set -/
  verts : Finset V
  /-- the position of a vertex in the order; only the values on `verts` matter -/
  rank : V → ℤ
  rank_injOn : Set.InjOn rank verts
  adj_mem : ∀ ⦃u v : V⦄, graph.Adj u v → u ∈ verts ∧ v ∈ verts

/-- A start: `(v, true)` is `v⁺` and `(v, false)` is `v⁻`. -/
abbrev Start (V : Type u) : Type u := V × Bool

namespace OGraph

/-- The starts of an ordered graph. -/
def starts (D : OGraph V) : Finset (Start V) := D.verts ×ˢ Finset.univ

/-- The starts of an ordered graph as a type: the ports of its exterior matchings. -/
abbrev Port (D : OGraph V) : Type u := {s : Start V // s.1 ∈ D.verts}

/-- The subgraph of `G` induced on `W`, with the order given by `r`. -/
def induce (G : SimpleGraph V) (W : Finset V) (r : V → ℤ) (hr : Set.InjOn r W) : OGraph V where
  graph := { Adj := fun u v => G.Adj u v ∧ u ∈ W ∧ v ∈ W
             symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
             loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  verts := W
  rank := r
  rank_injOn := hr
  adj_mem := fun _ _ h => h.2

end OGraph

/-- The sign condition: `u` lies on the side of `s.1` prescribed by the start `s`. -/
def SignOK (D : OGraph V) (s : Start V) (u : V) : Prop :=
  if s.2 then D.rank s.1 < D.rank u else D.rank u < D.rank s.1

/-- The word `w` is an arm at the start `s`: a path of `D` that begins at the origin of `s` and
all of whose later vertices satisfy the sign condition. -/
def IsArm (D : OGraph V) (s : Start V) (w : List V) : Prop :=
  w.head? = some s.1 ∧ w.IsChain D.graph.Adj ∧ w.Nodup ∧ ∀ u ∈ w.tail, SignOK D s u

/-- The word `w` uses the edge `uv`. -/
def UsesEdge (w : List V) (u v : V) : Prop :=
  (u, v) ∈ w.zip w.tail ∨ (v, u) ∈ w.zip w.tail

instance [DecidableEq V] (w : List V) (u v : V) : Decidable (UsesEdge w u v) := by
  unfold UsesEdge; infer_instance

section Systems

variable [DecidableEq V]

/-- A system on an ordered graph: an arm at every start, every edge on exactly two arms, every
vertex the terminal vertex of exactly two arms.  The values of `σ` outside `D.starts` are
irrelevant. -/
structure IsSystem (D : OGraph V) (σ : Start V → List V) : Prop where
  arm : ∀ s ∈ D.starts, IsArm D s (σ s)
  edge_twice : ∀ u v : V, D.graph.Adj u v →
    (D.starts.filter fun s => UsesEdge (σ s) u v).card = 2
  term_twice : ∀ v ∈ D.verts, (D.starts.filter fun s => (σ s).getLast? = some v).card = 2

end Systems

/-- The terminal matching of `σ` closes the exterior matching `M`: any two starts are joined by
a chain of steps, each between two starts with the same terminal vertex or between the two
starts of a pair of `M`. -/
def SysCloses (D : OGraph V) (σ : Start V → List V) (M : PerfMatching D.Port) : Prop :=
  ∀ x y : D.Port, Relation.ReflTransGen
    (fun a b : D.Port => (σ a.1).getLast? = (σ b.1).getLast? ∨ b = M.mate a) x y

section Flexible

variable [DecidableEq V]

/-- The order of `D` is flexible: the set of all systems on `D` is flexible. -/
def IsFlexible (D : OGraph V) : Prop :=
  ∀ M : PerfMatching D.Port, ∃ σ, IsSystem D σ ∧ SysCloses D σ M

/-- The subgraph of `G` induced on `W` has a flexible order with smallest vertex `x`. -/
def HasFlexibleOrderFrom (G : SimpleGraph V) (W : Finset V) (x : V) : Prop :=
  ∃ (r : V → ℤ) (hr : Set.InjOn r W), (∀ v ∈ W, r x ≤ r v) ∧ IsFlexible (OGraph.induce G W r hr)

end Flexible

/-- The vertex `x ∈ W` is eligible in the subgraph of `G` induced on `W`: deleting `x` leaves a
connected graph, and some other vertex of `W` is not adjacent to `x`. -/
def Eligible (G : SimpleGraph V) (W : Finset V) (x : V) : Prop :=
  x ∈ W ∧ (G.induce {v | v ∈ W ∧ v ≠ x}).Connected ∧ ∃ y ∈ W, y ≠ x ∧ ¬ G.Adj x y

end

/-- Rooted order theorem, stated on arbitrary finite induced subgraphs. -/
def RootStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x : V),
    (G.induce (W : Set V)).Connected → 5 ≤ W.card → Eligible G W x → HasFlexibleOrderFrom G W x

end Eppdc

namespace Eppdc.GP81

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Covers from a circular order.**  For every circular order `c` of the vertices of a finite
graph there is a perfect path double cover in which every non-isolated vertex is an end of exactly
two members, whose end edges at the vertex are its first and its last edge in the clockwise order,
and whose transitions at the vertex are the pairs of consecutive edges, each used once. -/
theorem circle_cover (G : SimpleGraph V) {n : ℕ} (c : V ≃ Fin n) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsCircleCover c := by sorry

/-- **The theorem of Li.**  Every finite graph has a perfect path double cover. -/
theorem perfect_path_double_cover (G : SimpleGraph V) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC := by sorry

/-- **Compatible covers.**  A finite graph without isolated vertices has a compatible perfect path
double cover if and only if it has no vertex of degree one. -/
theorem compatible_iff (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, ∃ w, G.Adj v w) :
    (∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC ∧ P.IsCompatible) ↔
      ∀ v, G.degree v ≠ 1 := by sorry

/-- **Compatible covers, second assertion.**  A `2`-edge-connected finite graph with at least two
vertices has a compatible perfect path double cover. -/
theorem compatible_of_isEdgeConnected_two [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsEdgeConnected 2) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC ∧ P.IsCompatible := by sorry

/-- **The Rooted order theorem.**  A connected graph with at least five vertices has, for every
eligible vertex `x`, a flexible order whose smallest vertex is `x`. -/
theorem rooted_order : RootStatement.{u} := by sorry

/-- **The main theorem.**  Every connected finite graph has an Eulerian perfect path double
cover. -/
theorem eulerian_perfect_path_double_cover (G : SimpleGraph V) (hG : G.Connected) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC ∧ P.IsEulerian := by sorry

end Eppdc.GP81
