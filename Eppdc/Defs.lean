module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-!
# Perfect path double covers: definitions

Trusted definitions for the formalisation of *Eulerian perfect path double covers*
(Graph Puzzles VIII.1).  Everything here is stated with Mathlib's `SimpleGraph`, `Walk`
and `Walk.IsPath`.

* `PathFamily G ι`: an indexed family of paths of `G`.
* `PathFamily.IsPPDC`: every edge lies on exactly two members and every vertex is an end
  exactly twice (a trivial path counts twice at its vertex).
* `PathFamily.IsEulerian`: the associated graph (one edge per member, joining its ends) is a
  single cycle through all vertices; a loop for one vertex, two parallel edges for two.
* `PathFamily.IsCompatible`: the two ends at every vertex leave it along different edges.
* `PerfMatching`, `PerfMatching.Closes`, `Flexible`: perfect matchings of a set of ports,
  the relation "`Γ(A, M)` is a single cycle", and flexible sets of matchings.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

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

namespace PerfMatching

variable {S : Type*}

/-- `A` closes `M`: the multigraph `Γ(A, M)` on the ports whose edges are the pairs of `A`
and the pairs of `M` is connected, that is, a single alternating cycle. -/
def Closes (A M : PerfMatching S) : Prop :=
  ∀ x y : S, Relation.ReflTransGen (fun a b => b = A.mate a ∨ b = M.mate a) x y

end PerfMatching

/-- A set of perfect matchings is flexible if every perfect matching is closed by a member. -/
def Flexible {S : Type*} (𝒜 : Set (PerfMatching S)) : Prop :=
  ∀ M : PerfMatching S, ∃ A ∈ 𝒜, A.Closes M

end Eppdc
