module

public import Eppdc.SystemDefs

/-!
# Ordered subgraphs and relaxed systems (trusted definitions shared by the later sections)

* `OGraph.sub D W hW`: the ordered subgraph of `D` induced on `W ⊆ D.verts`, with the order of `D`.
* `IsPathFrom D v w`: the word `w` is a path of `D` with first vertex `v`.
* `IsRelaxedSystem D free σ`: a system on `D` in which the paths at the starts in `free` need not
  satisfy the sign condition.  With `free = ∅` this is `IsSystem`.
* `RelaxedFlexibleSet D free 𝔖`: a set of relaxed systems whose terminal matchings close every
  perfect matching of the starts.
-/

@[expose] public section

namespace Eppdc

universe u

variable {V : Type u}

/-- The ordered subgraph of `D` induced on `W`, with the order of `D`. -/
def OGraph.sub (D : OGraph V) (W : Finset V) (hW : W ⊆ D.verts) : OGraph V :=
  OGraph.induce D.graph W D.rank (D.rank_injOn.mono (by exact_mod_cast hW))

/-- The word `w` is a path of `D` with first vertex `v`. -/
def IsPathFrom (D : OGraph V) (v : V) (w : List V) : Prop :=
  w.head? = some v ∧ w.IsChain D.graph.Adj ∧ w.Nodup

section Relaxed

variable [DecidableEq V]

/-- A relaxed system: the path at a start in `free` is an arbitrary path of `D` that begins at the
vertex of the start; all other paths are arms.  The conditions on edges and terminal vertices are
those of a system. -/
structure IsRelaxedSystem (D : OGraph V) (free : Set (Start V)) (σ : Start V → List V) : Prop where
  arm : ∀ s ∈ D.starts, s ∉ free → IsArm D s (σ s)
  path : ∀ s ∈ D.starts, s ∈ free → IsPathFrom D s.1 (σ s)
  edge_twice : ∀ u v : V, D.graph.Adj u v →
    (D.starts.filter fun s => UsesEdge (σ s) u v).card = 2
  term_twice : ∀ v ∈ D.verts, (D.starts.filter fun s => (σ s).getLast? = some v).card = 2

/-- A set of relaxed systems that closes every perfect matching of the starts. -/
def RelaxedFlexibleSet (D : OGraph V) (free : Set (Start V)) (𝔖 : Set (Start V → List V)) : Prop :=
  (∀ σ ∈ 𝔖, IsRelaxedSystem D free σ) ∧ ∀ M : PerfMatching D.Port, ∃ σ ∈ 𝔖, SysCloses D σ M

end Relaxed

end Eppdc
