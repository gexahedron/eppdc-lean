module

public import Eppdc.SubDefs

/-!
# Clique constructions: trusted statements

The three parts of Proposition `prop:dense` of the paper (*Clique constructions*), stated for an
arbitrary ambient graph, and the definition of a strong double system (Definition
`branch:strong`).

A two-fold unit system on `v, D` is encoded on the ordered graph `E = v, D`, whose smallest vertex
is `v`.  The two departures `F₁`, `F₂` are named by the two starts `(v, true)`, `(v, false)` of
`v`.  The path at `(v, true)` is an arm at `v⁺`, that is, an arbitrary path that starts at `v`,
because `v` is the smallest vertex; the path at `(v, false)` is an arbitrary path that starts at
`v`.  Both are required to be nontrivial.  The paths at the starts of `D` are arms, every edge lies
on exactly two paths and every vertex, including `v`, is the last vertex of exactly two paths.
This is `IsRelaxedSystem E {(v, false)}` together with the two nontriviality conditions.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

variable {V : Type u}

/-- A strong double system on `v, D` (Definition `branch:strong`): `E` is the ordered graph `v, D`
with smallest vertex `v`, and `𝔖` is a set of two-fold unit systems whose matchings `A(U)`, which
pair two ports whose paths end at the same vertex, close every perfect matching of the ports. -/
def StrongDouble [DecidableEq V] (E : OGraph V) (v : V) (𝔖 : Set (Start V → List V)) : Prop :=
  v ∈ E.verts ∧ (∀ u ∈ E.verts, E.rank v ≤ E.rank u) ∧
    RelaxedFlexibleSet E {(v, false)} 𝔖 ∧
    ∀ σ ∈ 𝔖, 2 ≤ (σ (v, true)).length ∧ 2 ≤ (σ (v, false)).length

/-- `prop:dense` (i): a complete graph on at least five vertices without the edge `xz` has a
flexible order with smallest vertex `x` and greatest vertex `z`. -/
def DenseOneStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x z : V),
    5 ≤ W.card → x ∈ W → z ∈ W → x ≠ z → ¬ G.Adj x z →
    (∀ a ∈ W, ∀ b ∈ W, a ≠ b → ¬ (a = x ∧ b = z) → ¬ (a = z ∧ b = x) → G.Adj a b) →
    ∃ (r : V → ℤ) (hr : Set.InjOn r W), (∀ w ∈ W, r x ≤ r w) ∧ (∀ w ∈ W, r w ≤ r z) ∧
      IsFlexible (OGraph.induce G W r hr)

/-- `prop:dense` (ii), first and third assertion: `K` is a clique with at least four vertices, up
to a set of pairwise disjoint missing edges with all ends in `N(u)`, which is allowed only when
`K` has at least six vertices; the new vertex `u` has a neighbour and a non-neighbour in `K`.
Then the graph on `K ∪ {u}` has a flexible order with smallest vertex `u`. -/
def DenseTwoStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (K : Finset V) (u : V),
    u ∉ K → 4 ≤ K.card →
    (∃ a ∈ K, G.Adj u a) → (∃ b ∈ K, ¬ G.Adj u b) →
    (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ G.Adj a b → 6 ≤ K.card ∧ G.Adj u a ∧ G.Adj u b) →
    (∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a ≠ b → a ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → b = c) →
    HasFlexibleOrderFrom G (insert u K) u

/-- `prop:dense` (ii), second assertion: for a clique `K` with four or five vertices, any
non-neighbour `z` of `u` in `K` can be prescribed as the greatest vertex. -/
def DenseTwoGreatestStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (K : Finset V) (u z : V),
    u ∉ K → (K.card = 4 ∨ K.card = 5) → (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) →
    (∃ a ∈ K, G.Adj u a) → z ∈ K → ¬ G.Adj u z →
    ∃ (r : V → ℤ) (hr : Set.InjOn r (insert u K : Finset V)), (∀ w ∈ insert u K, r u ≤ r w) ∧
      (∀ w ∈ insert u K, r w ≤ r z) ∧ IsFlexible (OGraph.induce G (insert u K) r hr)

/-- `prop:dense` (iii): `K` is a clique with at least three vertices and `v ∉ K` is adjacent to
`r ∈ K` and to at least one further vertex of `K`.  Then, for a suitable order `v, K` with greatest
vertex `r`, there is a strong double system.  If `v` is adjacent to all vertices of `K` or
`|K| = 4`, the path at `F₁` visits `r` in all members; if `|K| = 3` and `v` is adjacent to all
vertices of `K`, the paths at `F₁` and `F₂` begin with the edge `vr` in all members. -/
def DenseThreeStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (K : Finset V) (v r : V),
    v ∉ K → 3 ≤ K.card → (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) →
    r ∈ K → G.Adj v r → (∃ a ∈ K, a ≠ r ∧ G.Adj v a) →
    ∃ (rk : V → ℤ) (hrk : Set.InjOn rk (insert v K : Finset V)) (𝔖 : Set (Start V → List V)),
      (∀ w ∈ K, rk v < rk w) ∧ (∀ w ∈ K, rk w ≤ rk r) ∧
      StrongDouble (OGraph.induce G (insert v K) rk hrk) v 𝔖 ∧
      (((∀ a ∈ K, G.Adj v a) ∨ K.card = 4) → ∀ σ ∈ 𝔖, r ∈ σ (v, true)) ∧
      ((K.card = 3 ∧ ∀ a ∈ K, G.Adj v a) →
        ∀ σ ∈ 𝔖, (σ (v, true)).take 2 = [v, r] ∧ (σ (v, false)).take 2 = [v, r])

end Eppdc
