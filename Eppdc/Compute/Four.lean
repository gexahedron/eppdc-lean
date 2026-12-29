module

public import Eppdc.Compute.Check
public import Mathlib.Data.Fintype.Prod

/-!
# Orders of four vertices with one excluded pair

`lem:four` (square, paw and diamond in the order `0, 1, 2, 3`, and the relaxed systems on the paw)
and `branch:triangle-leaf` (the triangle with a leaf), with the systems of the paper, checked by
the kernel.
-/

@[expose] public section

namespace Eppdc.Compute

open Eppdc SimpleGraph

/-- The square with the edges `01`, `12`, `23`, `03`. -/
def square : SimpleGraph (Fin 4) := .fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(0, 3)}

/-- The paw with the edges `02`, `12`, `13`, `23`. -/
def paw : SimpleGraph (Fin 4) := .fromEdgeSet {s(0, 2), s(1, 2), s(1, 3), s(2, 3)}

/-- The diamond with the edges `01`, `02`, `12`, `13`, `23`. -/
def diamond : SimpleGraph (Fin 4) := .fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3)}

/-- The triangle on `c, a, b` with the leaf `z` at `c`, where `z, c, a, b` are `0, 1, 2, 3`. -/
def triangleLeaf : SimpleGraph (Fin 4) := .fromEdgeSet {s(1, 2), s(1, 3), s(2, 3), s(0, 1)}

theorem isMask_square : IsMask square 0b101101 := by
  unfold IsMask square
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

theorem isMask_paw : IsMask paw 0b110110 := by
  unfold IsMask paw
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

theorem isMask_diamond : IsMask diamond 0b110111 := by
  unfold IsMask diamond
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

theorem isMask_triangleLeaf : IsMask triangleLeaf 0b110101 := by
  unfold IsMask triangleLeaf
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- The rows `S₁, …, S₄` of the table in the proof of `lem:four`. -/
def certsSquare : List (ℕ × ℕ) := [
  (0x2808381820003010, 0xf3a33c7df6b95d3879),
  (0x2820383008001810, 0xf3b4678fbeb95d3879),
  (0x1820083038002810, 0xf3a33be9f8d72bb879),
  (0x1808202838003010, 0xf3a33befc6b95d3879)]

/-- The rows `P₁, …, P₄`. -/
def certsPaw : List (ℕ × ℕ) := [
  (0x2800381008201830, 0xf396a78fa7dc5d7679),
  (0x2800381820081030, 0xf396a78fbed75d4679),
  (0x800181028203830, 0xf396a77d3ee2ebc679),
  (0x1800202838081030, 0xf396a77df8d75d4679)]

/-- The rows `D₁, …, D₆`. -/
def certsDiamond : List (ℕ × ℕ) := [
  (0x2818380030081020, 0x3ceca9e3e53ed75d4679),
  (0x2818380830002010, 0x3ceca9e3e9f6b95d4679),
  (0x1828300038081020, 0x3ceca9df29f8d75d4679),
  (0x1828300838002010, 0x3ceca9df4fc6b95d4679),
  (0x2800381008201830, 0x3ce5a9e3e8bed75dc479),
  (0x1800081038202830, 0x3ce5a9df45f8d75dc479)]

/-- The rows `Q₁, …, Q₄`. -/
def certsRelaxedPaw : List (ℕ × ℕ) := [
  (0x2808381000203018, 0xf3b53c7d3e5c5d7679),
  (0x828301000203818, 0xf3b53be9f2e2ebc679),
  (0x2820383000081018, 0xf3b53c7df2e2eba679),
  (0x810202800303818, 0xf3a73bef97175e2679)]

/-- The six systems of the first case and the two systems of the second case in the proof of
`branch:triangle-leaf`. -/
def certsTriangleLeaf : List (ℕ × ℕ) := [
  (0x820183028003810, 0xf3a73be9f7172bc479),
  (0x1820083038002810, 0xf3a73be9f8b95dc479),
  (0x810180028303820, 0xf3a73be53ee2ebc479),
  (0x1810080038302820, 0xf3a73be53f175dc479),
  (0x800181028203830, 0xf394e77d3ee2ebc479),
  (0x1800081038202830, 0xf394e77d3f175dc479),
  (0x2808381820003010, 0xf3b53c7d3eb95dc479),
  (0x2808380010183020, 0xf3b53c7ca7d75dc479)]

/-- **`lem:four`, square**: the order `0, 1, 2, 3` is flexible up to `{0⁻, 1⁻}`. -/
theorem flexibleUpTo_square :
    FlexibleUpTo (finOGraph square) (finPort square (0, false)) (finPort square (1, false)) :=
  checkUpTo_fin (k := 0) (by norm_num) isMask_square (0, false) (1, false) (L := certsSquare)
    (by decide +kernel)

/-- **`lem:four`, paw**: the order `0, 1, 2, 3` is flexible up to `{0⁻, 3⁻}`. -/
theorem flexibleUpTo_paw :
    FlexibleUpTo (finOGraph paw) (finPort paw (0, false)) (finPort paw (3, false)) :=
  checkUpTo_fin (k := 0) (by norm_num) isMask_paw (0, false) (3, false) (L := certsPaw)
    (by decide +kernel)

/-- **`lem:four`, diamond**: the order `0, 1, 2, 3` is flexible up to `{1⁻, 2⁻}`. -/
theorem flexibleUpTo_diamond :
    FlexibleUpTo (finOGraph diamond) (finPort diamond (1, false)) (finPort diamond (2, false)) :=
  checkUpTo_fin (k := 0) (by norm_num) isMask_diamond (1, false) (2, false) (L := certsDiamond)
    (by decide +kernel)

/-- **`lem:four`, relaxed paw**: if the path at `1⁺` may be any path that starts at `1`, then every
perfect matching of the starts is closed by one of the eight relaxed systems `P₁, …, Q₄`. -/
theorem relaxedFlexibleSet_paw :
    RelaxedFlexibleSet (finOGraph paw) {(1, true)} (finSysSet 4 (certsPaw ++ certsRelaxedPaw)) := by
  have h := checkRelaxed_fin (k := 1) (by norm_num) isMask_paw (free := [3])
    (L := certsPaw ++ certsRelaxedPaw) (by decide +kernel)
  have e : {s : Start (Fin 4) | startNum (s.1.1, s.2) ∈ [3]} = {(1, true)} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    revert s
    decide
  exact e ▸ h

/-- **`branch:triangle-leaf`**: with `z < c < a < b` as `0 < 1 < 2 < 3`, the order of the triangle
with a leaf is flexible up to `{c⁺, z⁺}`. -/
theorem flexibleUpTo_triangleLeaf :
    FlexibleUpTo (finOGraph triangleLeaf) (finPort triangleLeaf (1, true))
      (finPort triangleLeaf (0, true)) :=
  checkUpTo_fin (k := 0) (by norm_num) isMask_triangleLeaf (1, true) (0, true)
    (L := certsTriangleLeaf) (by decide +kernel)

end Eppdc.Compute
