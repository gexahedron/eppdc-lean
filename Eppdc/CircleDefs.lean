module

public import Eppdc.Defs

/-!
# Covers prescribed by a circular order: definitions

A circular order of the vertices is a bijection `c : V ≃ Fin n`.  For a vertex `v` its
neighbours are listed clockwise, starting just after `v`, by increasing `cwDist c v`.
`IsCircleCover G c P` says that `P` is a perfect path double cover whose end edges at `v`
are the edges to the first and to the last neighbour of this list, and whose transitions at
`v` are exactly the pairs of consecutive neighbours, each exactly once.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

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

end Eppdc
