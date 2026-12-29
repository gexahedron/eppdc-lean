module

public import Eppdc.Small.Wrap

/-!
# Two small strong double systems

Lemmas `ind:diamond` and `ind:fourfull` with the families of the paper: eight on the diamond and
sixteen on each of the three graphs with five vertices.  The kernel checks that every family is a
two-fold unit system and that every perfect matching of the starts is closed by one of them.
-/

@[expose] public section

namespace Eppdc.Small

open Eppdc SimpleGraph Compute

/-- A list of certificates that passes the check for relaxed systems with the free start `0⁻` and
whose words at `0⁻` and `0⁺` are nontrivial gives a strong double system. -/
theorem strongDouble_of_check {k c : ℕ} (hk : k ≤ 13) {G : SimpleGraph (Fin (k + 3))}
    (hG : IsMask G c) {L : List (ℕ × ℕ)} (h : checkRelaxed k c [0] L = true)
    (h1 : ∀ x ∈ L, 2 ≤ (sysOf (k + 3) x.2 (0, true)).length)
    (h2 : ∀ x ∈ L, 2 ≤ (sysOf (k + 3) x.2 (0, false)).length) :
    StrongDouble (natOrder G) 0 (finSysSet (k + 3) L) := by
  have e : {s : Start (Fin (k + 3)) | startNum (s.1.1, s.2) ∈ [0]} = {(0, false)} := by
    ext ⟨v, b⟩
    simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Prod.mk.injEq,
      startNum, Fin.ext_iff, Fin.val_zero]
    cases b <;> simp
  refine ⟨Finset.mem_univ _, fun u _ => ?_, e ▸ checkRelaxed_fin hk hG h, ?_⟩
  · change ((0 : Fin (k + 3)).1 : ℤ) ≤ (u.1 : ℤ)
    simp
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [finSys, List.length_map]; exact h1 x hx
    · rw [finSys, List.length_map]; exact h2 x hx

theorem isMask_diamondFour : IsMask diamondFour 0x37 := by
  unfold IsMask diamondFour
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- The eight families in the proof of `ind:diamond`. -/
def diamondFourCerts : List (ℕ × ℕ) := [
  (0x1800081038202830, 0x3cea77cbf1ae57711e99),
  (0x2800381008201830, 0x3cea78f97dae57711e99),
  (0x1820083038002810, 0x3ce54ef97e35d7711e99),
  (0x2820383008001810, 0x3ce54f1f2fb5d7711e99),
  (0x1808001038203028, 0x3cea77cbf1ae574cf711),
  (0x2808381000203018, 0x3cea78f97dae574cf711),
  (0x1820003038081028, 0x3ce54ef97e35d74cf711),
  (0x2820383000081018, 0x3ce54f1f2fb5d74cf711)]

theorem strongDouble_diamondFour : StrongDouble (natOrder diamondFour) 0 (finSysSet 4 diamondFourCerts) :=
  strongDouble_of_check (k := 1) (by norm_num) isMask_diamondFour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem isMask_squareFull : IsMask squareFull 0x2ef := by
  unfold IsMask squareFull
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- The sixteen families in the proof of `ind:fourfull` for the square. -/
def squareFullCerts : List (ℕ × ℕ) := [
  (0x28384008481000203018, 0xf7c2d5f3a33d8f97dae5754f729),
  (0x28384000481008201830, 0xf7c2d5f3a33d8f97dae57729ea9),
  (0x28180008481040203038, 0xf7b32f9d19ec7cbed72baa7c6a9),
  (0x28180800481040203830, 0xf7b32f9d19ec7cbed72bc6a9ea9),
  (0x38284808401000203018, 0xf7c2d5f674678f97dae5754f729),
  (0x38284800401008201830, 0xf7c2d5f674678f97dae57729ea9),
  (0x38184808001040203028, 0xf7b32fb3a33c7cbed72baa7c6a9),
  (0x38184800081040202830, 0xf7b32fb3a33c7cbed72bc6a9ea9),
  (0x28384010480800302018, 0xf7c2d5f399ec7d17dae5754f729),
  (0x28384010480008301820, 0xf7c2d5f399ec7d17dae57729ea9),
  (0x28180010480840302038, 0xf7b32f9ccf63e8bed72baa7c6a9),
  (0x28180810480040303820, 0xf7b32f9ccf63e8bed72bc6a9ea9),
  (0x38284810400800302018, 0xf7c2d5f6733c7d17dae5754f729),
  (0x38284810400008301820, 0xf7c2d5f6733c7d17dae57729ea9),
  (0x38184810000840302028, 0xf7b32fb399e3e8bed72baa7c6a9),
  (0x38184810080040302820, 0xf7b32fb399e3e8bed72bc6a9ea9)]

theorem strongDouble_squareFull : StrongDouble (natOrder squareFull) 0 (finSysSet 5 squareFullCerts) :=
  strongDouble_of_check (k := 2) (by norm_num) isMask_squareFull (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem isMask_diamondFull : IsMask diamondFull 0x3ef := by
  unfold IsMask diamondFull
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- The sixteen families in the proof of `ind:fourfull` for the diamond. -/
def diamondFullCerts : List (ℕ × ℕ) := [
  (0x28384008481000203018, 0x3df0b57ce8cf63e5f7572ba74f729),
  (0x28384000481008201830, 0x3df0b57ce8cf63e5f7572bb94f4e9),
  (0x28180008481040203038, 0x3deccbe7467b1f2fbab95d3a7c6a9),
  (0x28180800481040203830, 0x3deccbe7467b1f2fbab95e354f4e9),
  (0x38284808401000203018, 0x3df0b57d9d19e3e5f7572ba74f729),
  (0x38284800401008201830, 0x3df0b57d9d19e3e5f7572bb94f4e9),
  (0x38184808001040203028, 0x3deccbece8cf1f2fbab95d3a7c6a9),
  (0x38184800081040202830, 0x3deccbece8cf1f2fbab95e354f4e9),
  (0x28384010480800302018, 0x3df0b57ce67b1f45f7572ba74f729),
  (0x28384010480008301820, 0x3df0b57ce67b1f45f7572bb94f4e9),
  (0x28180010480840302038, 0x3deccbe733d8fa2fbab95d3a7c6a9),
  (0x28180810480040303820, 0x3deccbe733d8fa2fbab95e354f4e9),
  (0x38284810400800302018, 0x3df0b57d9ccf1f45f7572ba74f729),
  (0x38284810400008301820, 0x3df0b57d9ccf1f45f7572bb94f4e9),
  (0x38184810000840302028, 0x3deccbece678fa2fbab95d3a7c6a9),
  (0x38184810080040302820, 0x3deccbece678fa2fbab95e354f4e9)]

theorem strongDouble_diamondFull : StrongDouble (natOrder diamondFull) 0 (finSysSet 5 diamondFullCerts) :=
  strongDouble_of_check (k := 2) (by norm_num) isMask_diamondFull (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem isMask_pawFull : IsMask pawFull 0x36f := by
  unfold IsMask pawFull
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- The sixteen families in the proof of `ind:fourfull` for the paw. -/
def pawFullCerts : List (ℕ × ℕ) := [
  (0x28384008481000203018, 0xf7c2ef9d19ec7cbed72ba74f729),
  (0x28384000481008201830, 0xf7c2ef9d19ec7cbed72bb94f4e9),
  (0x28180008481040203038, 0xf7b32f9d19ec7cbed72ba74f8e9),
  (0x28180800481040203830, 0xf7b32f9d19ec7cbed72bc74f4e9),
  (0x38284808401000203018, 0xf7c2efb3a33c7cbed72ba74f729),
  (0x38284800401008201830, 0xf7c2efb3a33c7cbed72bb94f4e9),
  (0x38184808001040203028, 0xf7b32fb3a33c7cbed72ba74f8e9),
  (0x38184800081040202830, 0xf7b32fb3a33c7cbed72bc74f4e9),
  (0x28384010480800302018, 0xf7c2ef9ccf63e8bed72ba74f729),
  (0x28384010480008301820, 0xf7c2ef9ccf63e8bed72bb94f4e9),
  (0x28180010480840302038, 0xf7b32f9ccf63e8bed72ba74f8e9),
  (0x28180810480040303820, 0xf7b32f9ccf63e8bed72bc74f4e9),
  (0x38284810400800302018, 0xf7c2efb399e3e8bed72ba74f729),
  (0x38284810400008301820, 0xf7c2efb399e3e8bed72bb94f4e9),
  (0x38184810000840302028, 0xf7b32fb399e3e8bed72ba74f8e9),
  (0x38184810080040302820, 0xf7b32fb399e3e8bed72bc74f4e9)]

theorem strongDouble_pawFull : StrongDouble (natOrder pawFull) 0 (finSysSet 5 pawFullCerts) :=
  strongDouble_of_check (k := 2) (by norm_num) isMask_pawFull (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Lemma `ind:diamond`**: the diamond has a strong double system at `0` in which the arm at `3⁻`
is nontrivial in every member. -/
theorem diamondDouble : DiamondDoubleStatement := by
  refine ⟨_, strongDouble_diamondFour, ?_⟩
  have h : ∀ x ∈ diamondFourCerts, 2 ≤ (sysOf 4 x.2 (3, false)).length := by decide +kernel
  rintro _ ⟨x, hx, rfl⟩
  rw [finSys, List.length_map]
  exact h x hx

/-- **Lemma `ind:fourfull`**: a square, a diamond or a paw together with a vertex adjacent to all of
it has a strong double system at this vertex. -/
theorem fourFull : FourFullStatement :=
  ⟨⟨_, strongDouble_squareFull⟩, ⟨_, strongDouble_diamondFull⟩, ⟨_, strongDouble_pawFull⟩⟩

end Eppdc.Small
