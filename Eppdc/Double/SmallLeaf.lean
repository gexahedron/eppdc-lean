module

public import Eppdc.Double.Tables
public import Eppdc.Double.Transport
public import Eppdc.Double.Leaf

/-!
# Small cliques: removal of a temporary leaf

* `lamGraph m Y`: the graph `Λ_m` without the edges `1y`, `y ∈ Y`.
* `doubleCase_of_leaf`: Lemma `double:leaf` applied with `l = 0` and `v = 1`.
* Lemmas `double:full`, `double:shorthigh` and `double:special`.
-/

@[expose] public section

namespace Eppdc.Double

open Eppdc.Joining

/-- The adjacency of `Λ_m` without the edges `1y`, `y ∈ Y`. -/
def lam (Y : List ℕ) (u w : ℕ) : Bool := bif u == 0 then w == 1 else !(u == 1 && Y.contains w)

/-- The graph `Λ_m` without the edges `1y`, `y ∈ Y`: the vertices `1, …, m` form a complete graph up
to these edges, and `0` is a leaf at `1`. -/
def lamGraph (m : ℕ) (Y : List ℕ) : OGraph ℕ := mkGraph 0 (m + 1) (lam Y)

theorem mem_lamGraph {m : ℕ} {Y : List ℕ} {u : ℕ} : u ∈ (lamGraph m Y).verts ↔ u ≤ m := by
  rw [lamGraph, mem_mkGraph]; omega

/-- **Removal of the leaf** (Lemma `double:leaf` with `l = 0` and `v = 1`): a flexible set of systems
on `Λ_m - {1y : y ∈ Y}` in which `R₁` is nontrivial and `R₀` has at least three vertices and
contains `m` settles the pair `(m, m - 1 - |Y|)`. -/
theorem doubleCase_of_leaf {m d : ℕ} (Y : List ℕ) {𝔖 : Set (Start ℕ → List ℕ)} (hm : 4 ≤ m)
    (hS : FlexibleSet (lamGraph m Y) 𝔖) (h1 : ∀ σ ∈ 𝔖, 2 ≤ (σ (1, true)).length)
    (h0 : ∀ σ ∈ 𝔖, 3 ≤ (σ (0, true)).length ∧ m ∈ σ (0, true))
    (hY : ∀ y ∈ Y, 2 ≤ y ∧ y < m) (hYn : Y.Nodup) (hd : d + Y.length + 1 = m)
    (h4 : m = 4 → d = 3 → ∀ σ ∈ 𝔖, (σ (0, true)).take 3 = [0, 1, 4] ∧
      (σ (1, true)).take 2 = [1, 4]) : DoubleCase m d := by
  classical
  have hadj : ∀ u w, (lamGraph m Y).graph.Adj u w ↔
      u ≠ w ∧ (0 ≤ u ∧ u < 0 + (m + 1)) ∧ (0 ≤ w ∧ w < 0 + (m + 1)) ∧
        lam Y (min u w) (max u w) = true := fun _ _ => Iff.rfl
  have H : IsTempLeaf (lamGraph m Y) 0 1 := by
    refine ⟨fun w => ?_, ?_, fun u _ h h' => ?_⟩
    · rw [hadj]
      simp only [lam, Nat.zero_min, beq_self_eq_true, Bool.cond_true, Nat.zero_max, beq_iff_eq]
      omega
    · change ((0 : ℕ) : ℤ) < ((1 : ℕ) : ℤ); decide
    · change ((1 : ℕ) : ℤ) < (u : ℤ)
      omega
  have hcard : 3 ≤ (lamGraph m Y).verts.card := by
    change 3 ≤ (List.range' 0 (m + 1)).toFinset.card
    rw [List.toFinset_card_of_nodup List.nodup_range', List.length_range']
    omega
  have hD := strongDouble_leaf H hcard hS h1 fun σ hσ => (h0 σ hσ).1
  let C : Finset ℕ := Finset.Icc 2 m \ Y.toFinset
  have hverts : ∀ u, u ∈ (delVert (lamGraph m Y) 0).verts ↔ 1 ≤ u ∧ u ≤ m := by
    intro u
    change u ∈ (lamGraph m Y).verts.erase 0 ↔ _
    rw [Finset.mem_erase, mem_lamGraph]
    omega
  obtain ⟨𝔖', h𝔖', hren⟩ := strongDouble_transport (φ := id) (D := delVert (lamGraph m Y) 0)
    (D' := dGraph m C)
    (Function.injective_id.injOn) (by
      ext u; rw [Finset.image_id, hverts, mem_dGraph])
    (by
      intro u hu w hw
      rw [hverts] at hu hw
      change (u ≠ w ∧ (1 ≤ u ∧ u < 1 + m) ∧ (1 ≤ w ∧ w < 1 + m) ∧
        decide (min u w ≠ 1 ∨ max u w ∈ C) = true) ↔
        (lamGraph m Y).graph.Adj u w ∧ u ∈ (lamGraph m Y).verts.erase 0 ∧
          w ∈ (lamGraph m Y).verts.erase 0
      rw [hadj, Finset.mem_erase, Finset.mem_erase, mem_lamGraph, mem_lamGraph, decide_eq_true_eq]
      have h5 : (min u w == 0) = false := beq_false_of_ne (by omega)
      simp only [lam, h5, Bool.cond_false, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne, C, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_Icc,
        List.contains_eq_mem, decide_eq_false_iff_not]
      constructor
      · rintro ⟨a1, a2, a3, a4⟩
        exact ⟨⟨a1, by omega, by omega, a4.imp_right fun h => h.2⟩, by omega, by omega⟩
      · rintro ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩
        exact ⟨a1, by omega, by omega, a4.imp_right fun h => ⟨by omega, h⟩⟩)
    (fun u _ w _ => Iff.rfl) hD
  refine ⟨C, Finset.sdiff_subset, ?_, ?_, 𝔖', h𝔖', fun τ hτ => ?_⟩
  · refine Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, fun h => ?_⟩
    exact absurd (hY m (List.mem_toFinset.1 h)).2 (lt_irrefl _)
  · rw [Finset.card_sdiff_of_subset, Nat.card_Icc, List.toFinset_card_of_nodup hYn]
    · omega
    · intro y hy
      have := hY y (List.mem_toFinset.1 hy)
      exact Finset.mem_Icc.2 ⟨this.1, this.2.le⟩
  · obtain ⟨_, ⟨σ, ⟨hσ, -⟩, rfl⟩, h⟩ := hren τ hτ
    have hm1 : 1 ∈ (delVert (lamGraph m Y) 0).verts := (hverts 1).2 ⟨le_rfl, by omega⟩
    have e1 : τ (1, true) = (σ (0, true)).tail := by
      have := h (1, true) hm1
      rwa [leafDrop_one, List.map_id] at this
    have e2 : τ (1, false) = σ (1, true) := by
      have := h (1, false) hm1
      rwa [leafDrop_two, List.map_id] at this
    rw [e1, e2]
    refine ⟨fun _ => ?_, fun ⟨h5, h6⟩ => ?_⟩
    · have harm := (hS.1 σ hσ).arm (0, true) (OGraph.mem_starts.2 (mem_lamGraph.2 (Nat.zero_le _)))
      have h7 := (h0 σ hσ).2
      rw [harm.eq_cons] at h7
      rcases List.mem_cons.1 h7 with h8 | h8
      · change m = 0 at h8
        omega
      · exact h8
    · obtain ⟨h7, h8⟩ := h4 h5 h6 σ hσ
      refine ⟨?_, h8⟩
      rw [← List.drop_one, List.take_drop, h7]
      rfl

/-- The finite verifications for a pair that is settled by the removal of a leaf. -/
def leafCheck (m d : ℕ) (Y : List ℕ) (bs : List Blk) : Bool :=
  Nat.ble 4 m && check 0 (m + 1) (lam Y) bs &&
    holdsAt bs (1, true) (fun w => Nat.ble 2 w.length) &&
    holdsAt bs (0, true) (fun w => Nat.ble 3 w.length && w.contains m) &&
    (Y.all fun y => Nat.ble 2 y && Nat.blt y m) && decide Y.Nodup && (d + Y.length + 1 == m) &&
    (bif m == 4 then holdsAt bs (0, true) (fun w => w.take 3 == [0, 1, 4]) &&
      holdsAt bs (1, true) (fun w => w.take 2 == [1, 4]) else true)

theorem doubleCase_of_leafCheck {m d : ℕ} (Y : List ℕ) (bs : List Blk)
    (h : leafCheck m d Y bs = true) : DoubleCase m d := by
  simp only [leafCheck, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, beq_iff_eq,
    List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine doubleCase_of_leaf Y h1 (flexibleSet_of_check h2) (fun σ hσ => ?_) (fun σ hσ => ?_) h5 h6 h7
    fun hm _ σ hσ => ?_
  · have := holdsAt_spec h3 hσ
    simpa using this
  · have := holdsAt_spec h4 hσ
    simpa using this
  · rw [hm] at h8
    simp only [beq_self_eq_true, Bool.cond_true, Bool.and_eq_true] at h8
    exact ⟨beq_iff_eq.1 (holdsAt_spec h8.1 hσ), beq_iff_eq.1 (holdsAt_spec h8.2 hσ)⟩

/-! ### Lemma `double:full` -/

/-- The pair `(4, 3)`: Lemma `double:full`. -/
theorem case_4_3 : DoubleCase 4 3 :=
  doubleCase_of_leafCheck []
    [outer, t41, Blk.refl 4 outer]
    (by decide +kernel)

/-- The pair `(5, 4)`: Lemma `double:full`. -/
theorem case_5_4 : DoubleCase 5 4 :=
  doubleCase_of_leafCheck []
    [outer, t51two, t51l, t51, Blk.refl 5 outer]
    (by decide +kernel)

/-- The pair `(6, 5)`: Lemma `double:full`. -/
theorem case_6_5 : DoubleCase 6 5 :=
  doubleCase_of_leafCheck []
    [outer, grp3, grp13, r6, Blk.refl 6 b10a, Blk.refl 6 outer]
    (by decide +kernel)

/-- The pair `(7, 6)`: Lemma `double:full`. -/
theorem case_7_6 : DoubleCase 7 6 :=
  doubleCase_of_leafCheck []
    [outer, grp1, grp35, r7two, r7, Blk.refl 7 b10a, Blk.refl 7 outer]
    (by decide +kernel)

/-- The pair `(8, 7)`: Lemma `double:full`. -/
theorem case_8_7 : DoubleCase 8 7 :=
  doubleCase_of_leafCheck []
    [outer, grp1, grp14, grp48, r8, Blk.refl 8 b10b, Blk.refl 8 b10a, Blk.refl 8 outer]
    (by decide +kernel)

/-- The pair `(9, 8)`: Lemma `double:full`. -/
theorem case_9_8 : DoubleCase 9 8 :=
  doubleCase_of_leafCheck []
    [outer, grp1, grp14, grp62, r9two, r9, Blk.refl 9 b10b, Blk.refl 9 b10a, Blk.refl 9
      outer]
    (by decide +kernel)

/-- The pair `(10, 9)`: Lemma `double:full`. -/
theorem case_10_9 : DoubleCase 10 9 :=
  doubleCase_of_leafCheck []
    [outer, grp1, grp14, grp77, r10, Blk.refl 10 b10c, Blk.refl 10 b10b, Blk.refl 10 b10a,
      Blk.refl 10 outer]
    (by decide +kernel)

/-- The pair `(11, 10)`: Lemma `double:full`. -/
theorem case_11_10 : DoubleCase 11 10 :=
  doubleCase_of_leafCheck []
    [outer, b12a, b12b, b12c, b12d, r11, Blk.refl 11 b10c, Blk.refl 11 b10b, Blk.refl 11
      b10a, Blk.refl 11 outer]
    (by decide +kernel)

/-! ### Lemma `double:shorthigh` -/

/-- The pair `(7, 5)`: Lemma `double:shorthigh`, with `𝓠_7(3)`. -/
theorem case_7_5 : DoubleCase 7 5 :=
  doubleCase_of_leafCheck [3]
    [outer, grp2, grp34, r7two, r7, Blk.refl 7 b10a, Blk.refl 7 outer]
    (by decide +kernel)

/-- The pair `(7, 4)`: Lemma `double:shorthigh`, with `𝓠_7(45)`. -/
theorem case_7_4 : DoubleCase 7 4 :=
  doubleCase_of_leafCheck [4,5]
    [outer, grp2, grp33, r7two, r7, Blk.refl 7 b10a, Blk.refl 7 outer]
    (by decide +kernel)

/-- The pair `(8, 6)`: Lemma `double:shorthigh`, with `𝓠_8(3)`. -/
theorem case_8_6 : DoubleCase 8 6 :=
  doubleCase_of_leafCheck [3]
    [outer, grp2, grp19, grp43, r8, Blk.refl 8 b10b, Blk.refl 8 b10a, Blk.refl 8 outer]
    (by decide +kernel)

/-- The pair `(8, 5)`: Lemma `double:shorthigh`, with `𝓠_8(34)`. -/
theorem case_8_5 : DoubleCase 8 5 :=
  doubleCase_of_leafCheck [3,4]
    [outer, grp2, grp12, grp43, r8, Blk.refl 8 b10b, Blk.refl 8 b10a, Blk.refl 8 outer]
    (by decide +kernel)

/-- The pair `(8, 4)`: Lemma `double:shorthigh`, with `𝓠_8(345)`. -/
theorem case_8_4 : DoubleCase 8 4 :=
  doubleCase_of_leafCheck [3,4,5]
    [outer, grp2, grp10, grp44, r8, Blk.refl 8 b10b, Blk.refl 8 b10a, Blk.refl 8 outer]
    (by decide +kernel)

/-- The pair `(9, 7)`: Lemma `double:shorthigh`, with `𝓠_9(3)`. -/
theorem case_9_7 : DoubleCase 9 7 :=
  doubleCase_of_leafCheck [3]
    [outer, grp2, grp22, grp58, r9two, r9, Blk.refl 9 b10b, Blk.refl 9 b10a, Blk.refl 9
      outer]
    (by decide +kernel)

/-- The pair `(9, 6)`: Lemma `double:shorthigh`, with `𝓠_9(34)`. -/
theorem case_9_6 : DoubleCase 9 6 :=
  doubleCase_of_leafCheck [3,4]
    [outer, grp2, grp15, grp58, r9two, r9, Blk.refl 9 b10b, Blk.refl 9 b10a, Blk.refl 9
      outer]
    (by decide +kernel)

/-- The pair `(9, 5)`: Lemma `double:shorthigh`, with `𝓠_9(345)`. -/
theorem case_9_5 : DoubleCase 9 5 :=
  doubleCase_of_leafCheck [3,4,5]
    [outer, grp2, grp10, grp60, r9two, r9, Blk.refl 9 b10b, Blk.refl 9 b10a, Blk.refl 9
      outer]
    (by decide +kernel)

/-- The pair `(9, 4)`: Lemma `double:shorthigh`, with `𝓠_9(3456)`. -/
theorem case_9_4 : DoubleCase 9 4 :=
  doubleCase_of_leafCheck [3,4,5,6]
    [outer, grp2, grp9, grp59, r9two, r9, Blk.refl 9 b10b, Blk.refl 9 b10a, Blk.refl 9
      outer]
    (by decide +kernel)

/-- The pair `(10, 8)`: Lemma `double:shorthigh`, with `𝓠_10(3)`. -/
theorem case_10_8 : DoubleCase 10 8 :=
  doubleCase_of_leafCheck [3]
    [outer, grp2, grp22, grp73, r10, Blk.refl 10 b10c, Blk.refl 10 b10b, Blk.refl 10 b10a,
      Blk.refl 10 outer]
    (by decide +kernel)

/-- The pair `(10, 7)`: Lemma `double:shorthigh`, with `𝓠_10(34)`. -/
theorem case_10_7 : DoubleCase 10 7 :=
  doubleCase_of_leafCheck [3,4]
    [outer, grp2, grp11, grp75, r10, Blk.refl 10 b10c, Blk.refl 10 b10b, Blk.refl 10 b10a,
      Blk.refl 10 outer]
    (by decide +kernel)

/-- The pair `(10, 6)`: Lemma `double:shorthigh`, with `𝓠_10(345)`. -/
theorem case_10_6 : DoubleCase 10 6 :=
  doubleCase_of_leafCheck [3,4,5]
    [outer, grp2, grp9, grp76, r10, Blk.refl 10 b10c, Blk.refl 10 b10b, Blk.refl 10 b10a,
      Blk.refl 10 outer]
    (by decide +kernel)

/-- The pair `(10, 5)`: Lemma `double:shorthigh`, with `𝓠_10(3456)`. -/
theorem case_10_5 : DoubleCase 10 5 :=
  doubleCase_of_leafCheck [3,4,5,6]
    [outer, grp2, grp9, grp74, r10, Blk.refl 10 b10c, Blk.refl 10 b10b, Blk.refl 10 b10a,
      Blk.refl 10 outer]
    (by decide +kernel)

/-- The pair `(10, 4)`: Lemma `double:shorthigh`, with `𝓠_10(34568)`. -/
theorem case_10_4 : DoubleCase 10 4 :=
  doubleCase_of_leafCheck [3,4,5,6,8]
    [outer, grp2, grp9, grp72, r10, Blk.refl 10 b10c, Blk.refl 10 b10b, Blk.refl 10 b10a,
      Blk.refl 10 outer]
    (by decide +kernel)

/-- The pair `(11, 9)`: Lemma `double:shorthigh`, with `𝓠_11(3)`. -/
theorem case_11_9 : DoubleCase 11 9 :=
  doubleCase_of_leafCheck [3]
    [outer, grp2, grp22, grp47, grp80, r11, Blk.refl 11 b10c, Blk.refl 11 b10b, Blk.refl
      11 b10a, Blk.refl 11 outer]
    (by decide +kernel)

/-- The pair `(11, 8)`: Lemma `double:shorthigh`, with `𝓠_11(34)`. -/
theorem case_11_8 : DoubleCase 11 8 :=
  doubleCase_of_leafCheck [3,4]
    [outer, grp2, grp11, grp45, grp85, r11, Blk.refl 11 b10c, Blk.refl 11 b10b, Blk.refl
      11 b10a, Blk.refl 11 outer]
    (by decide +kernel)

/-- The pair `(11, 7)`: Lemma `double:shorthigh`, with `𝓠_11(345)`. -/
theorem case_11_7 : DoubleCase 11 7 :=
  doubleCase_of_leafCheck [3,4,5]
    [outer, grp2, grp9, grp50, grp82, r11, Blk.refl 11 b10c, Blk.refl 11 b10b, Blk.refl 11
      b10a, Blk.refl 11 outer]
    (by decide +kernel)

/-- The pair `(11, 6)`: Lemma `double:shorthigh`, with `𝓠_11(3456)`. -/
theorem case_11_6 : DoubleCase 11 6 :=
  doubleCase_of_leafCheck [3,4,5,6]
    [outer, grp2, grp9, grp46, grp83, r11, Blk.refl 11 b10c, Blk.refl 11 b10b, Blk.refl 11
      b10a, Blk.refl 11 outer]
    (by decide +kernel)

/-- The pair `(11, 5)`: Lemma `double:shorthigh`, with `𝓠_11(34567)`. -/
theorem case_11_5 : DoubleCase 11 5 :=
  doubleCase_of_leafCheck [3,4,5,6,7]
    [outer, grp2, grp9, grp42, grp84, r11, Blk.refl 11 b10c, Blk.refl 11 b10b, Blk.refl 11
      b10a, Blk.refl 11 outer]
    (by decide +kernel)

/-- The pair `(11, 4)`: Lemma `double:shorthigh`, with `𝓠_11(345678)`. -/
theorem case_11_4 : DoubleCase 11 4 :=
  doubleCase_of_leafCheck [3,4,5,6,7,8]
    [outer, grp2, grp9, grp42, grp81, r11, Blk.refl 11 b10c, Blk.refl 11 b10b, Blk.refl 11
      b10a, Blk.refl 11 outer]
    (by decide +kernel)

/-! ### Lemma `double:special` -/

/-- The pair `(6, 4)`: Lemma `double:special`. -/
theorem case_6_4 : DoubleCase 6 4 :=
  doubleCase_of_leafCheck [5]
    [outer, s65, r6, Blk.refl 6 b10a, Blk.refl 6 outer]
    (by decide +kernel)

/-- The pair `(6, 3)`: Lemma `double:special`. -/
theorem case_6_3 : DoubleCase 6 3 :=
  doubleCase_of_leafCheck [3,5]
    [outer, s635, r6, Blk.refl 6 b10a, Blk.refl 6 outer]
    (by decide +kernel)

/-- The pair `(7, 3)`: Lemma `double:special`. -/
theorem case_7_3 : DoubleCase 7 3 :=
  doubleCase_of_leafCheck [3,5,6]
    [outer, s7a, s7b, r7two, r7s, Blk.refl 7 b10a, Blk.refl 7 outer]
    (by decide +kernel)

end Eppdc.Double
