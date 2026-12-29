module

public import Eppdc.DenseGlue.LeftInv

/-!
# The parts of the systems `𝔏_m`

* `asmInv_leaf`: the inventory of the systems `𝔏_m`.
* `leafFamily`: the hypothesis `LeafFamily` of Proposition `double:high` holds for all `m ≥ 12`.
-/

@[expose] public section

namespace Eppdc.DenseGlue

open Finset

/-- The heads `μ_i` of `𝔏_m` on `ℤ`. -/
def leafHead (m : ℤ) : ℤ → List ℤ := Large.headL m fun _ => 0

theorem leafHead_eq (m i : ℤ) : leafHead m i = Large.repl i (Large.gr i)
    (Large.muTab (decide (Large.gr i = 0)) 0 (i % 4).toNat) := by
  rw [leafHead, Large.headL]; congr 2; split_ifs <;> rfl

theorem isHead_leaf {m i : ℤ} (hi : 12 ≤ i) : Large.IsHead i (i / 2) (leafHead m i) :=
  (Large.isHead_headL (fun _ => by norm_num) hi).1

/-- The inventory of the systems `𝔏_m`: twice all edges of `Λ_m`. -/
theorem asmInv_leaf {m x y : ℤ} (hm : 12 ≤ m) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ m) :
    Large.asmInv m 6 (Large.eval 0 Large.inv12) (Large.eval 0 Large.inv10) (leafHead m)
      (Large.headP m false) Large.noQ x y = 2 * if x = 0 then Large.pr 0 1 x y else 1 := by
  have h1 := Large.left_L (c := fun _ => 0) (fun _ => by norm_num) hm hx hxy
  have h2 := Large.right_P false hm (by omega : 0 ≤ m - y) (by omega : m - y < m - x)
  have h3 := Large.central_L false hm hx hxy hy
  rw [Large.adSum_zero] at h1
  have key := Large.asmInv_eq (m := m) (ℓ := 6) (I := Large.eval 0 Large.inv12)
    (I' := Large.eval 0 Large.inv10) (hL := leafHead m) (hR := Large.headP m false) (Q := Large.noQ)
    (A := Large.GamL m x y + 2 * 0)
    (B := Large.eval (Large.grp m) (Large.baseF (Large.res m)) (m - y) (m - x) +
      Large.chP m false (m - y) (m - x)) hx hxy hy (by norm_num) (by omega)
    (by
      rw [show (2 : ℤ) * 6 = 12 by norm_num, show (6 : ℤ) - 1 = 5 by norm_num]
      exact h1) h2
  rw [Large.shortPr_noQ] at key
  rw [key, ← Large.zsum_eq hx hxy hy]
  simp only [Bool.false_eq_true, ite_false] at h3
  linarith

/-- The prefixes of the third appendix for `H = 12` are those of Table `lcl:leaf`. -/
theorem oldTwelve_eq : ∀ t < 4, (Double.oldTwelve t).map (fun k : ℕ => (k : ℤ)) =
    (Large.muTab true 0 t).2.map (Large.Let.val 0) := by decide

/-- The prefixes of the third appendix for `H = 4g + 12 ≥ 16` are those of Table `lcl:leaf`. -/
theorem oldSixteen_eq (g : ℕ) (hg : 1 ≤ g) : ∀ t < 4,
    ((Double.oldSixteen t).map (Double.shiftLetter (4 * g + 12 - 16))).map (fun k : ℕ => (k : ℤ)) =
      (Large.muTab false 0 t).2.map (Large.Let.val g) := by
  intro t ht
  interval_cases t <;>
    simp [Double.oldSixteen, Double.shiftLetter, Large.muTab] <;> omega

theorem oldPre_prefix {m : ℤ} {j : ℕ} (hj : 12 ≤ j) :
    (Double.oldPre j).map (fun k : ℕ => (k : ℤ)) <+: leafHead m j := by
  have hr : ((j : ℤ) % 4).toNat = j % 4 := by omega
  have hr4 : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [leafHead_eq, hr]
  suffices h : (Double.oldPre j).map (fun k : ℕ => (k : ℤ)) =
      (Large.muTab (decide (Large.gr j = 0)) 0 (j % 4)).2.map (Large.Let.val (Large.gr j)) by
    rw [h, Large.repl]; exact List.prefix_append _ _
  by_cases h : j < 16
  · have hg : Large.gr j = 0 := by unfold Large.gr; omega
    rw [Double.oldPre, ite_eq_left h, hg, oldTwelve_eq _ hr4]
    rfl
  · have hg : Large.gr j = ((j - 12) / 4 : ℕ) := by unfold Large.gr; omega
    rw [Double.oldPre, ite_eq_right h, hg,
      show decide ((((j - 12) / 4 : ℕ) : ℤ) = 0) = false from decide_eq_false (by omega),
      ← oldSixteen_eq _ (by omega) _ hr4]
    congr 3
    omega

theorem free_leaf {m : ℤ} {W : ℕ} (hW : 15 ≤ W) (hW4 : W % 4 = 3) : (W : ℤ) - 2 ∉ leafHead m W := by
  obtain ⟨e1, e2, e3⟩ := Large.index_gr (i := W) (by omega)
  have hp := Large.prefix_mu (Large.gr W).toNat _ 0 e3 (by norm_num)
  rw [← e1, ← e2, show ((W : ℤ) % 4).toNat = 3 by omega] at hp
  rw [leafHead_eq, show ((W : ℤ) % 4).toNat = 3 by omega]
  have h6 : ∀ z : Bool, Large.Sy.U ∈ (Large.muTab z 0 3).1 ∧ Large.Sy.U ∉ (Large.muTab z 0 3).2 := by
    decide
  have h := Large.not_mem_repl (by omega) hp (Large.muTab_ok _ 0 (by norm_num) 3 (by norm_num))
    (h6 _).1 (h6 _).2
  rwa [Large.val_hi, show 4 * Large.gr W + 13 = (W : ℤ) - 2 by unfold Large.gr; omega] at h

/-- **The hypothesis on the systems `𝔏_m`** in Proposition `double:high` (from Lemma
`A1:Lsystems`). -/
theorem leafFamily : ∀ m, 12 ≤ m → ∃ head centre 𝔅R IR, Double.LeafFamily m head centre 𝔅R IR := by
  intro m hm
  have hHL : ∀ i : ℤ, 2 * ((6 : ℕ) : ℤ) ≤ i → i ≤ m → Large.IsHead i (i / 2) (leafHead m i) :=
    fun i hi _ => isHead_leaf (by omega)
  have hHR : ∀ i : ℤ, 10 ≤ i → i ≤ m → Large.IsHead i (i / 2) (Large.headP m false i) :=
    fun i hi hi' => (Large.isHead_headP false (by omega) hi hi').1
  have hinv := inv_of_asmInv (a := Double.lam []) (bs := Double.leftBoundary 0)
    (I := Large.eval 0 Large.inv12) hHL hHR (by norm_num) (by omega) boundary_ten.toIsWeakBoundary
    (fun p hp => ⟨(leftTwelve_lt p hp).1, (leftTwelve_lt p hp).2.trans hm⟩)
    (fun u v huv => blocksInv_leftTwelve huv) (fun u v huv hv => by
      rw [show ((6 : ℕ) : ℤ) = 6 by rfl, asmInv_leaf (by omega) (by omega) (by omega) (by omega),
        Large.pr]
      by_cases h : u = 0
      · subst h
        by_cases h1 : v = 1
        · subst h1; simp [Double.lam]
        · rw [ite_eq_left (by norm_num), ite_eq_right (by omega), ite_eq_right (by simp [Double.lam, h1])]
          norm_num
      · rw [ite_eq_right (by omega), ite_eq_left (by simp [Double.lam, h])]; norm_num)
  refine ⟨headF m (leafHead m) (Large.headP m false), centreF m,
    rightF m (Large.bset Large.table10_0.2.2), invF m (Large.eval 0 Large.inv10),
    middlePart (by norm_num) (by omega) hHL hHR boundary_ten,
    fun u v => (hinv u v).1, fun u v => (hinv u v).2, ?_, ?_, ?_⟩
  · have hm' : (12 : ℤ) ≤ m := by omega
    have h := hHR m (by omega) le_rfl
    rw [headF_true, Nat.cast_zero, sub_zero,
      mem_refN fun a ha => (letters_of_head (by omega) h.head h.tail_lt a ha).2, sub_self,
      Large.headP, ite_eq_left (by omega), sub_self, Int.toNat_zero, Large.repl]
    refine List.mem_append_left _ ?_
    rcases Large.rho_start _ (Large.cls_lt hm') with h | h
    · exact List.mem_map.2 ⟨0, h.2, rfl⟩
    · exact List.mem_map.2 ⟨Large.co 0, h.2, rfl⟩
  · intro j hj _
    exact prefix_toN (oldPre_prefix hj)
  · intro W hW hWm hW4
    have hn : ∀ a ∈ leafHead m W, 0 ≤ a := by
      have h := isHead_leaf (m := m) (i := W) (by omega)
      exact fun a ha => (letters_of_head (by omega) h.head h.tail_lt a ha).1
    refine ⟨?_, ?_, ?_⟩
    · rw [headF_false, mem_toN hn, show ((W - 2 : ℕ) : ℤ) = W - 2 by omega]
      exact free_leaf hW hW4
    · rw [centreF_false]; omega
    · rw [centreF_false]; omega

end Eppdc.DenseGlue
