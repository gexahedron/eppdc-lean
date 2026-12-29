module

public import Eppdc.DenseGlue.LeftInv

/-!
# The parts of the systems `𝔑_n`

* `asmInv_near`: the inventory of the systems `𝔑_m`.
* `nearParts`: the hypothesis `NearParts` of Lemma `double:restrict` holds for all `n ≥ 10`.
-/

@[expose] public section

namespace Eppdc.DenseGlue

open Finset

/-- The heads of `𝔑_m` on `ℤ`. -/
def nearHead (m : ℤ) : ℤ → List ℤ := Large.headN m fun _ => 0

theorem isHead_near {m i : ℤ} (hi : 10 ≤ i) : Large.IsHead i (i / 2) (nearHead m i) :=
  (Large.isHead_headN (fun _ => by norm_num) hi).1

/-- The inventory of the systems `𝔑_m` (equation `lcl:central`): twice all edges except `0m`. -/
theorem asmInv_near {m x y : ℤ} (hm : 10 ≤ m) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ m) :
    Large.asmInv m 5 (Large.eval 0 Large.inv10) (Large.eval 0 Large.inv10) (nearHead m) (nearHead m)
      Large.noQ x y = 2 - 2 * Large.pr 0 m x y := by
  have h1 := Large.left_N (c := fun _ => 0) (fun _ => by norm_num) hm hx hxy
  have h2 := Large.left_N (c := fun _ => 0) (fun _ => by norm_num) hm (by omega : 0 ≤ m - y)
    (by omega : m - y < m - x)
  have h3 := Large.GamN_central hm hx hxy hy
  rw [Large.omSum_zero] at h1 h2
  have key := Large.asmInv_eq (m := m) (ℓ := 5) (I := Large.eval 0 Large.inv10)
    (I' := Large.eval 0 Large.inv10) (hL := nearHead m) (hR := nearHead m) (Q := Large.noQ)
    (A := Large.GamN m x y - 2 * 0) (B := Large.GamN m (m - y) (m - x) - 2 * 0) hx hxy hy
    (by norm_num) (by omega) (by rw [show (2 : ℤ) * 5 = 10 by norm_num]; exact h1) h2
  rw [Large.shortPr_noQ] at key
  rw [key]
  linarith

/-- The prefixes in the first row of Table `A1:Ngroup` are not changed in `𝔑_m`. -/
theorem nearHead_eq_lam {m i : ℤ} (him : i < m) : nearHead m i = Large.lam i := by
  by_cases h : 12 ≤ i ∧ 4 * ((i - 12) / 4) + 15 ≤ m
  · obtain ⟨e1, e2, e3⟩ := Large.index_eq h.1
    have hp := Large.prefix_group ((i - 12) / 4).toNat _ e3 0
    rw [← e1, ← e2] at hp
    obtain ⟨q, h1, h2⟩ := Large.repl_split hp
    rw [nearHead, Large.headN, ite_eq_left h, h1]
    exact h2
  · exact Large.headN_lam h (by omega)

/-- **The hypothesis on the systems `𝔑_n`** in Lemma `double:restrict` (from Lemma `A1:Nsystems`). -/
theorem nearParts : ∀ n, 10 ≤ n → ∃ head centre 𝔅R IR, Double.NearParts n head centre 𝔅R IR := by
  intro n hn
  have hHL : ∀ i : ℤ, 2 * ((5 : ℕ) : ℤ) ≤ i → i ≤ n → Large.IsHead i (i / 2) (nearHead n i) :=
    fun i hi _ => isHead_near (by omega)
  have hHR : ∀ i : ℤ, 10 ≤ i → i ≤ n → Large.IsHead i (i / 2) (nearHead n i) :=
    fun i hi _ => isHead_near hi
  have hinv := inv_of_asmInv (a := fun u w => !(u == 0 && w == n)) (bs := Double.leftTen)
    (I := Large.eval 0 Large.inv10) hHL hHR le_rfl (by omega) boundary_ten.toIsWeakBoundary
    (fun p hp => ⟨(leftTen_lt p hp).1, (leftTen_lt p hp).2.trans hn⟩)
    (fun u v huv => blocksInv_leftTen huv) (fun u v huv hv => by
      rw [show ((5 : ℕ) : ℤ) = 5 by rfl, asmInv_near (by omega) (by omega) (by omega) (by omega),
        Large.pr]
      by_cases h : u = 0 ∧ v = n
      · rw [ite_eq_left (by omega), ite_eq_right (by simp [h.1, h.2])]; norm_num
      · rw [ite_eq_right (by omega), ite_eq_left (by simp; omega)]; norm_num)
  refine ⟨headF n (nearHead n) (nearHead n), centreF n, rightF n (Large.bset Large.table10_0.2.2),
    invF n (Large.eval 0 Large.inv10), middlePart le_rfl (by omega) hHL hHR boundary_ten,
    fun u v => (hinv u v).1, fun u v => (hinv u v).2, ?_, ?_, ?_, ?_, ?_⟩
  · have h := isHead_near (m := n) (i := n) (by omega)
    rw [headF_true, Nat.cast_zero, sub_zero,
      mem_refN fun a ha => (letters_of_head (by omega) h.head h.tail_lt a ha).2, sub_self]
    exact Large.mem_headN_zero (by omega) ((Large.mem_lam (by omega) 0).2 ⟨by omega, by omega, by omega⟩)
  · intro j hj hjn hj4
    rw [headF_false, nearHead_eq_lam (by omega)]
    refine prefix_toN ?_
    obtain ⟨g, hg⟩ : ∃ g : ℕ, j = 4 * g + 12 ∨ j = 4 * g + 13 := ⟨(j - 12) / 4, by omega⟩
    rcases hg with rfl | rfl
    · rw [show ((4 * g + 12 : ℕ) : ℤ) = 4 * g + 12 by push_cast; rfl, Large.lam_T, Large.lamT]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, Large.val_hi,
        Large.val_zero, List.cons_prefix_cons, List.nil_prefix, and_true]
      omega
    · rw [show ((4 * g + 13 : ℕ) : ℤ) = 4 * g + 13 by push_cast; rfl, Large.lam_U, Large.lamU]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, Large.val_hi,
        Large.val_zero, List.cons_prefix_cons, List.nil_prefix, and_true]
      omega
  · intro h
    rw [headF_false, nearHead_eq_lam (by omega)]
    exact ⟨[2, 7, 3, 8, 5], rfl⟩
  · intro h
    rw [headF_false, nearHead_eq_lam (by omega)]
    rfl
  · intro _; rfl

end Eppdc.DenseGlue
