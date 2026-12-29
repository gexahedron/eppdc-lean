module

public import Eppdc.InductionDefs
public import Eppdc.DenseStatements

/-!
# Small explicit orders: trusted closed statements

* `OrderFlexibleUpTo D p q`: the order of `D` is flexible up to the pair `{p, q}` of starts
  (Definition `branch:upto`).
* `FourStatement`: Lemma `lem:four` for the square, the paw and the diamond.
* `TriangleLeafStatement`: Lemma `branch:triangle-leaf`.
* `DiamondDoubleStatement`: Lemma `ind:diamond`.
* `FourFullStatement`: Lemma `ind:fourfull`.

The statements are about explicit graphs with four or five vertices in the natural order. They are
proved by computation in `Eppdc.Compute`. The relaxed systems on the paw are `PawRelaxedStatement`
in `Eppdc/InductionDefs.lean`.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

variable {V : Type u}

/-- The order of `D` is flexible up to the pair `{p, q}` (Definition `branch:upto`): every perfect
matching of the starts that does not contain this pair is closed by a system. -/
def OrderFlexibleUpTo [DecidableEq V] (D : OGraph V) (p q : D.Port) : Prop :=
  ∀ M : PerfMatching D.Port, M.mate p ≠ q → ∃ σ, IsSystem D σ ∧ SysCloses D σ M

/-- A start of a graph on `Fin n` as a port of its natural order. -/
def natPort {n : ℕ} (G : SimpleGraph (Fin n)) (s : Start (Fin n)) : (natOrder G).Port :=
  ⟨s, Finset.mem_univ _⟩

/-- The square of `lem:four` with the edges `01`, `12`, `23`, `03`. -/
def squareFour : SimpleGraph (Fin 4) := .fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(0, 3)}

/-- The diamond of `lem:four` with the edges `01`, `02`, `12`, `13`, `23`. -/
def diamondFour : SimpleGraph (Fin 4) :=
  .fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3)}

/-- The triangle on `c, a, b` with the leaf `z` at `c` of `branch:triangle-leaf`, where
`z, c, a, b` are `0, 1, 2, 3`. -/
def triangleLeafFour : SimpleGraph (Fin 4) := .fromEdgeSet {s(1, 2), s(1, 3), s(2, 3), s(0, 1)}

/-- Lemma `lem:four`: in the order `0, 1, 2, 3` the square is flexible up to `{0⁻, 1⁻}`, the paw up
to `{0⁻, 3⁻}` and the diamond up to `{1⁻, 2⁻}`. -/
def FourStatement : Prop :=
  OrderFlexibleUpTo (natOrder squareFour) (natPort squareFour (0, false))
      (natPort squareFour (1, false)) ∧
    OrderFlexibleUpTo (natOrder pawFour) (natPort pawFour (0, false)) (natPort pawFour (3, false)) ∧
    OrderFlexibleUpTo (natOrder diamondFour) (natPort diamondFour (1, false))
      (natPort diamondFour (2, false))

/-- Lemma `branch:triangle-leaf`: the order `z < c < a < b` of the triangle `a, b, c` with the leaf
`z` at `c` is flexible up to `{c⁺, z⁺}`. -/
def TriangleLeafStatement : Prop :=
  OrderFlexibleUpTo (natOrder triangleLeafFour) (natPort triangleLeafFour (1, true))
    (natPort triangleLeafFour (0, true))

/-- Lemma `ind:diamond`: on the diamond with the edges `01`, `02`, `12`, `13`, `23`, in the order
`0, 1, 2, 3` with `v = 0`, there is a strong double system on `v, D` in which the arm at `3⁻` is
nontrivial in every member. -/
def DiamondDoubleStatement : Prop :=
  ∃ 𝔖 : Set (Start (Fin 4) → List (Fin 4)),
    StrongDouble (natOrder diamondFour) 0 𝔖 ∧ ∀ σ ∈ 𝔖, 2 ≤ (σ (3, false)).length

/-- The square with the edges `12`, `14`, `23`, `34` and the vertex `0` adjacent to all of it. -/
def squareFull : SimpleGraph (Fin 5) :=
  .fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 4), s(2, 3), s(3, 4)}

/-- The diamond with the edges `12`, `14`, `23`, `24`, `34` and the vertex `0` adjacent to all of
it. -/
def diamondFull : SimpleGraph (Fin 5) :=
  .fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 4), s(2, 3), s(2, 4), s(3, 4)}

/-- The paw with the edges `12`, `23`, `24`, `34` and the vertex `0` adjacent to all of it. -/
def pawFull : SimpleGraph (Fin 5) :=
  .fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(2, 3), s(2, 4), s(3, 4)}

/-- Lemma `ind:fourfull`: if `D` is a square, a diamond or a paw and `v` is adjacent to all
vertices of `D`, then there is a strong double system on `v, D`.  The vertices `v, 2, 3, 4, 5` of
the paper are `0, 1, 2, 3, 4`. -/
def FourFullStatement : Prop :=
  (∃ 𝔖, StrongDouble (natOrder squareFull) 0 𝔖) ∧ (∃ 𝔖, StrongDouble (natOrder diamondFull) 0 𝔖) ∧
    ∃ 𝔖, StrongDouble (natOrder pawFull) 0 𝔖

end Eppdc
