module

public import Eppdc.Defs
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Order.Basic

/-!
# Ordered graphs, arms and systems: definitions

The framework of Section 3 of the paper (*Arms, systems and flexible orders*).

* `OGraph V`: an ordered graph inside an ambient vertex type `V`: a graph, a finite vertex set
  that contains the ends of all its edges, and an integer rank that is injective on the vertex
  set.  `u` is smaller than `v` when `rank u < rank v`.
* `Start V = V × Bool`: the start `v⁺` is `(v, true)` and `v⁻` is `(v, false)`.
* Paths are written as words, that is, lists of vertices.  `IsArm D s w` says that the word `w`
  is an arm at the start `s`.
* `IsSystem D σ`: every start carries an arm, every edge lies on exactly two arms, every vertex
  is the terminal vertex of exactly two arms.
* `SysCloses D σ M`: the terminal matching of `σ` closes the exterior matching `M`; this is
  stated through the relation "same terminal vertex or paired in `M`", which has the same
  components as `Γ(A(σ), M)`.
* `FlexibleSet`, `IsFlexible`, `HasFlexibleOrderFrom`, `Eligible`.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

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

/-- The whole graph `G` on a finite vertex type, with the order given by `r`. -/
def ofGraph [Fintype V] (G : SimpleGraph V) (r : V → ℤ) (hr : Function.Injective r) : OGraph V where
  graph := G
  verts := Finset.univ
  rank := r
  rank_injOn := hr.injOn
  adj_mem := fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩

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

/-- A path `v₀ v₁ … v_k` is a zigzag if every `v_j` with `j ≥ 2` lies strictly between
`v_{j-2}` and `v_{j-1}`. -/
def IsZigzag (D : OGraph V) : List V → Prop
  | a :: b :: c :: l =>
      ((D.rank a < D.rank c ∧ D.rank c < D.rank b) ∨ (D.rank b < D.rank c ∧ D.rank c < D.rank a)) ∧
        IsZigzag D (b :: c :: l)
  | _ => True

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

/-- A flexible set of systems on `D`. -/
def FlexibleSet (D : OGraph V) (𝔖 : Set (Start V → List V)) : Prop :=
  (∀ σ ∈ 𝔖, IsSystem D σ) ∧ ∀ M : PerfMatching D.Port, ∃ σ ∈ 𝔖, SysCloses D σ M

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

/-- The exterior matching `M₀ = {{v⁻, v⁺}}` used for the passage from systems to covers. -/
def OGraph.flipMatching (D : OGraph V) : PerfMatching D.Port where
  mate := fun s => ⟨(s.1.1, !s.1.2), s.2⟩
  mate_mate := fun s => by cases s with | mk s hs => simp
  mate_ne := fun s h => by
    have := congrArg (fun t : D.Port => t.1.2) h
    simp at this

end Eppdc
