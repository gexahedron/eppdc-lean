module

public import Eppdc.CutsStatements
public import Eppdc.Compute.Check

/-!
# The strong double system in the proof of `cutsb:K3`

The graph on `v, u, b, a, x`, in this order, in the case `U = J \ A = {u}` of Proposition
`cutsb:K3`. The sixteen systems are those of the table of the paper; the kernel checks that they
form a strong double system.
-/

@[expose] public section

namespace Eppdc.SmallCut

open SimpleGraph Eppdc.Compute

/-- The graph on `v, u, b, a, x`, which are `0, 1, 2, 3, 4`, with the edges `01`, `04`, `12`, `13`,
`23`, `24`, `34`. -/
def tableGraph : SimpleGraph (Fin 5) :=
  .fromEdgeSet {s(0, 1), s(0, 4), s(1, 2), s(1, 3), s(2, 3), s(2, 4), s(3, 4)}

theorem isMask_tableGraph : IsMask tableGraph 0x375 := by
  unfold IsMask tableGraph
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- The sixteen systems of the table in the proof of `cutsb:K3`: first the option for `R₂, R₃`,
then the option for `L₁, L₂`, then the option for `F₂, L₃, R₁`. -/
def certTable : List (ℕ × ℕ) := [
  (0x28100020483008401838, 0x3de6f9d4f63e9f6b95dd88f8e9),
  (0x28101820483038400008, 0x3de6f9d39ec7d3f172bbb11ee9),
  (0x28101808480038403020, 0x3de6f9dcf63e9f8b95dd88f4e9),
  (0x28100008481820403038, 0x3de6f9da9ec7d3eb95dd88f8e9),
  (0x28200010484008301838, 0x3de6f9d4f63e53ed75dd88f8e9),
  (0x28201810484038300008, 0x3de6f9d39ec7ca7e2ebbb11ee9),
  (0x28201808484038003010, 0x3de6f9dcf63e53f175dd88f4e9),
  (0x28200008484010183038, 0x3de6f9da9ec7ca7d75dd88f8e9),
  (0x38104820003008401828, 0x3de6fb3a9e3e9f6b95dd88f8e9),
  (0x38104820183028400008, 0x3de6fb3a73c7d3f172bbb11ee9),
  (0x38104808180028403020, 0x3de6fb3b9e3e9f8b95dd88f4e9),
  (0x38104808001820403028, 0x3de6fb3b53c7d3eb95dd88f8e9),
  (0x38204810004008301828, 0x3de6fb3a9e3e53ed75dd88f8e9),
  (0x38204810184028300008, 0x3de6fb3a73c7ca7e2ebbb11ee9),
  (0x38204808184028003010, 0x3de6fb3b9e3e53f175dd88f4e9),
  (0x38204808004010183028, 0x3de6fb3b53c7ca7d75dd88f8e9)]

/-- **`cutsb:K3`, the table**: the order `v, u, b, a, x` is strongly double. -/
theorem strongDouble_table : ∃ 𝔖, StrongDouble (natOrder tableGraph) 0 𝔖 := by
  have h := checkRelaxed_fin (k := 2) (by norm_num) isMask_tableGraph (free := [0])
    (L := certTable) (by decide +kernel)
  have e : {s : Start (Fin 5) | startNum (s.1.1, s.2) ∈ [0]} = {(0, false)} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    revert s
    decide
  have h' : RelaxedFlexibleSet (natOrder tableGraph) {(0, false)} (finSysSet 5 certTable) := e ▸ h
  refine ⟨_, Finset.mem_univ _, fun u _ => Int.ofNat_le.2 (Nat.zero_le _), h', ?_⟩
  have key : ∀ y ∈ certTable, 2 ≤ (finSys 5 y.2 (0, true)).length ∧
      2 ≤ (finSys 5 y.2 (0, false)).length := by decide +kernel
  rintro σ ⟨y, hy, rfl⟩
  exact key y hy

end Eppdc.SmallCut
