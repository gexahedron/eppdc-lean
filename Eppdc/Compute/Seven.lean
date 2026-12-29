module

public import Eppdc.Compute.Classify

/-!
# Three flexible orders of five vertices

The graphs `G₅` in the proof of `ind:Htwo` for `n = 7`, in the order `0, 1, 2, 3, 4`, with systems
found by `gen/certs.cpp` and checked by the kernel.
-/

@[expose] public section

namespace Eppdc.Compute

open Eppdc SimpleGraph

/-- The graph on `Fin 5` with the edges `01`, `12`, `13`, `23`, `24`, `34`. -/
def seven231 : SimpleGraph (Fin 5) := .fromEdgeSet {s(0, 1), s(1, 2), s(1, 3), s(2, 3), s(2, 4), s(3, 4)}

theorem isMask_seven231 : IsMask seven231 0x335 := by
  unfold IsMask seven231
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- Systems on `seven231`. -/
def certSeven231 : List (ℕ × ℕ) := [
  (0x08203038184028004810, 0xf7a8ef9e77d3eec5caf63479),
  (0x18102808380048403020, 0xf7a77cee78f94fd8baeec479),
  (0x28384000480810182030, 0xf7c4ef9ca73d8fbebaeec479),
  (0x38004818081030202840, 0xf794efb3b9e3e9f762ebc479),
  (0x38004810202808301840, 0xf7951df674e77df95aebc479),
  (0x18280820403048003810, 0xf7b97cea77d3f5c5caf2b479),
  (0x28180810480040303820, 0xf7b97ce9cf5f29f762ebc479),
  (0x38104800180828402030, 0xf7a77d9ca9e3efc6baeec479),
  (0x18002820383048081040, 0xf794e5f3b53cafbf5c5d7479),
  (0x08302840381820004810, 0xf7b97ced4f2be9f5caf5c479)]

/-- The natural order of `seven231` is flexible. -/
theorem isFlexible_seven231 : IsFlexible (finOGraph seven231) :=
  (checkFlexible_fin (k := 2) (by norm_num) isMask_seven231 (L := certSeven231)
    (by decide +kernel)).isFlexible

/-- The graph on `Fin 5` with the edges `01`, `02`, `12`, `13`, `23`, `34`. -/
def seven321 : SimpleGraph (Fin 5) := .fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3), s(3, 4)}

theorem isMask_seven321 : IsMask seven321 0x237 := by
  unfold IsMask seven321
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- Systems on `seven321`. -/
def certSeven321 : List (ℕ × ℕ) := [
  (0x38184820083040002810, 0xf7b52fb3a9e3e8bed72bc679),
  (0x08002810381820304840, 0xf7952f9d173c7df6baf62679),
  (0x28200800484010183830, 0xf7b2a5f396a7b1f7d75e3479),
  (0x18283038400848002010, 0xf7b52f9e77d17ec6b95d4679),
  (0x28384018480030081020, 0xf7cbe7654f63e53ee2eba679),
  (0x38104800202808401830, 0xf7a2e5f672d4efbf175e3479),
  (0x18384028300048081020, 0xf7cbe7654ef94fd8d75d4679),
  (0x38004820083010182840, 0xf794e5f67654f1f7d75e2679),
  (0x08301840202838004810, 0xf7a2e5f3a9df7e35caf62679)]

/-- The natural order of `seven321` is flexible. -/
theorem isFlexible_seven321 : IsFlexible (finOGraph seven321) :=
  (checkFlexible_fin (k := 2) (by norm_num) isMask_seven321 (L := certSeven321)
    (by decide +kernel)).isFlexible

/-- The graph on `Fin 5` with the edges `01`, `12`, `23`, `24`, `34`. -/
def seven222 : SimpleGraph (Fin 5) := .fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(2, 4), s(3, 4)}

theorem isMask_seven222 : IsMask seven222 0x325 := by
  unfold IsMask seven222
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- Systems on `seven222`. -/
def certSeven222 : List (ℕ × ℕ) := [
  (0x38084820183028004010, 0x3de9df6773c7df95ae57479),
  (0x28201800484038081030, 0x3dee5f394e7afbf2b5d7479),
  (0x08302840380010184820, 0x3dee5f3b9e57ca7d75eb479),
  (0x38284800400810182030, 0x3df1df6729cf2befaebb479),
  (0x28201808484038003010, 0x3dee5f3a73d7df95ae57479),
  (0x38084818202830004010, 0x3df1df674e77df5caf2b479),
  (0x18302840380048081020, 0x3dee5f3b9e57ca7eb5d7479),
  (0x28000820483010183840, 0x3de5397cee7afbebaf2b479),
  (0x08182820383040004810, 0x3de9cbe773cafbeb95eb479),
  (0x38284800401820081030, 0x3df1df6729cf2befb5d7479),
  (0x28301840480838002010, 0x3dee5f3b9ebe9f95ae57479),
  (0x08302840381820004810, 0x3deef9dcf2be9f5caf63479)]

/-- The natural order of `seven222` is flexible. -/
theorem isFlexible_seven222 : IsFlexible (finOGraph seven222) :=
  (checkFlexible_fin (k := 2) (by norm_num) isMask_seven222 (L := certSeven222)
    (by decide +kernel)).isFlexible

end Eppdc.Compute
