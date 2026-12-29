module

public import Eppdc.Long.Tools

/-!
# The paw in the proof of Lemma `lem:paw`

The vertices `x, s, v, t` of the paper are `0, 1, 2, 3`, and the ports `a, …, h` are
`0⁻, 0⁺, 1⁻, 1⁺, 2⁻, 2⁺, 3⁻, 3⁺`.

* `paw_upTo_df`, `paw_upTo_ag`, `paw_upTo_bc`, `paw_upTo_eh`: every perfect matching other than
  `{ag, bc, df, eh}` is closed by a system on the paw; the rows `certsPawRows` are the three rows of
  the table in the proof.
* `pawRelaxed`: the paths `Λ_a, …, Λ_h` of the first construction, where `f` has the path `231`.
-/

@[expose] public section

namespace Eppdc.Long

open SimpleGraph Joining Compute

/-- The rows 1, 2, 3 of the table in the proof of `lem:paw`. -/
def certsPawRows : List (ℕ × ℕ) := [
  (0x2818380030081020, 0xf3b53c7cbed75d4679),
  (0x1828300038081020, 0xf3b53be5f8d75d4679),
  (0x810180028303820, 0xf3a73be5f7175e2679)]

theorem paw_upTo_df : FlexibleUpTo (natOrder pawFour) (natPort pawFour (1, true))
    (natPort pawFour (2, true)) :=
  checkUpTo_fin (k := 0) (by norm_num) isMask_paw (1, true) (2, true) (L := certsPaw ++ certsPawRows)
    (by decide +kernel)

theorem paw_upTo_ag : FlexibleUpTo (natOrder pawFour) (natPort pawFour (0, false))
    (natPort pawFour (3, false)) :=
  checkUpTo_fin (k := 0) (by norm_num) isMask_paw (0, false) (3, false)
    (L := certsPaw ++ certsPawRows) (by decide +kernel)

theorem paw_upTo_bc : FlexibleUpTo (natOrder pawFour) (natPort pawFour (0, true))
    (natPort pawFour (1, false)) :=
  checkUpTo_fin (k := 0) (by norm_num) isMask_paw (0, true) (1, false)
    (L := certsPaw ++ certsPawRows) (by decide +kernel)

theorem paw_upTo_eh : FlexibleUpTo (natOrder pawFour) (natPort pawFour (2, false))
    (natPort pawFour (3, true)) :=
  checkUpTo_fin (k := 0) (by norm_num) isMask_paw (2, false) (3, true)
    (L := certsPaw ++ certsPawRows) (by decide +kernel)

/-- The paths of the first construction in the proof of `lem:paw`. -/
def pawRelaxed (s : Start (Fin 4)) : List (Fin 4) :=
  if s = (0, true) then [0, 2] else if s = (1, true) then [1, 2, 3] else
  if s = (2, false) then [2, 0] else if s = (2, true) then [2, 3, 1] else
  if s = (3, false) then [3, 1, 2] else [s.1]

theorem pawFour_adj (i j : Fin 4) : pawFour.Adj i j ↔ (i, j) ∈
    [((0 : Fin 4), (2 : Fin 4)), (2, 0), (1, 2), (2, 1), (1, 3), (3, 1), (2, 3), (3, 2)] := by
  unfold pawFour
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert i j
  decide

instance : DecidableRel (natOrder pawFour).graph.Adj := fun i j =>
  decidable_of_iff _ (pawFour_adj i j).symm

theorem pawRelaxed_arm : ∀ s : Start (Fin 4), s ≠ (2, true) →
    IsArm (natOrder pawFour) s (pawRelaxed s) := by decide

theorem pawRelaxed_free : IsPathFrom (natOrder pawFour) 2 (pawRelaxed (2, true)) := by
  refine ⟨rfl, ?_, by decide⟩
  decide

theorem pawRelaxed_edge : ∀ u v : Fin 4, (natOrder pawFour).graph.Adj u v →
    ((natOrder pawFour).starts.filter fun s => UsesEdge (pawRelaxed s) u v).card = 2 := by
  decide

theorem pawRelaxed_term : ∀ v ∈ (natOrder pawFour).verts,
    ((natOrder pawFour).starts.filter fun s => (pawRelaxed s).getLast? = some v).card = 2 := by
  decide

theorem isRelaxedSystem_pawRelaxed :
    IsRelaxedSystem (natOrder pawFour) {(2, true)} pawRelaxed where
  arm s _ hf := pawRelaxed_arm s hf
  path s _ hf := by
    obtain rfl : s = (2, true) := hf
    exact pawRelaxed_free
  edge_twice := pawRelaxed_edge
  term_twice := pawRelaxed_term

end Eppdc.Long
