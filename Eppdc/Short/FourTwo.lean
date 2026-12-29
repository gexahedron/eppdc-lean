module

public import Eppdc.Short.Data
public import Eppdc.Short.Std
public import Eppdc.Short.Halving

/-!
# The case `m = 4`, `d = 2` of `A2:fourfive`
-/

@[expose] public section

namespace Eppdc.Short

/-- The sixteen systems: the eight rows of `A2:tab-42` with `(L₁, L₂) = (10, 21)`, followed by the
same rows with `(1, 210)`. -/
def fourTwo (n : ℕ) : List Entry :=
  (outer.opts.getD (1 - n / 8) [] :: innerFourTwo.opts.getD (n % 8) [] :: []).flatten

/-- The pairs used in the successive halving of the list `fourTwo`. -/
def fourTwoTree : HTree (Start (Fin 5)) :=
  .node (0, false) (1, false) (2, false)
    (.node (2, false) (0, true) (3, false)
      (.node (3, false) (1, true) (4, false)
        (.node (4, true) (3, true) (2, true)
          (.leaf 0)
          (.leaf 1))
        (.node (3, true) (4, true) (2, true)
          (.leaf 2)
          (.leaf 3)))
      (.node (0, true) (1, true) (4, false)
        (.node (4, true) (3, true) (2, true)
          (.leaf 4)
          (.leaf 5))
        (.node (3, true) (4, true) (1, true)
          (.leaf 6)
          (.leaf 7))))
    (.node (1, false) (0, true) (3, false)
      (.node (3, false) (1, true) (4, false)
        (.node (4, true) (3, true) (2, true)
          (.leaf 8)
          (.leaf 9))
        (.node (3, true) (4, true) (2, true)
          (.leaf 10)
          (.leaf 11)))
      (.node (0, true) (1, true) (4, false)
        (.node (4, true) (3, true) (2, true)
          (.leaf 12)
          (.leaf 13))
        (.node (3, true) (4, true) (1, true)
          (.leaf 14)
          (.leaf 15))))

set_option maxRecDepth 100000 in
/-- The graph of the case `m = 4`, `d = 2`, where `N = {1, 3}`. -/
theorem fourTwo_fits : Fits 4 (adjT [0, 1, 3, 2, 4] 2 0) [outer, innerFourTwo] := by decide

theorem fourTwo_mem {n : ℕ} (hn : n < 16) : fourTwo n ∈ product [outer, innerFourTwo] := by
  have h1 : ∀ n < 16, outer.opts.getD (1 - n / 8) [] ∈ outer.opts := by decide
  have h2 : ∀ n < 16, innerFourTwo.opts.getD (n % 8) [] ∈ innerFourTwo.opts := by decide
  exact ⟨_, List.Forall₂.cons (h1 n hn) (List.Forall₂.cons (h2 n hn) List.Forall₂.nil), rfl⟩

set_option maxRecDepth 100000 in
theorem fourTwo_valid : fourTwoTree.Valid (fun n => tlab 4 (fourTwo n)) id := by
  decide

theorem fourTwo_leaves : ∀ n ∈ fourTwoTree.leaves, n < 16 := by decide

/-- `A2:fourfive`, `m = 4`, `d = 2`: `N = {1, 3}`, by successive halving. -/
theorem case_4_2_0 : Good 4 2 0 := by
  refine ⟨[0, 1, 3, 2, 4], by decide, isFlexible_of_exists fun M => ?_⟩
  obtain ⟨n, hn, hc⟩ := halving fourTwo_valid M
  exact ⟨_, fourTwo_fits.isFam (fourTwo_mem (fourTwo_leaves n hn)), hc⟩

end Eppdc.Short
