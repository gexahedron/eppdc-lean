module

public import Eppdc.Large.Sums

/-!
# The complete graph without one edge (Proposition `A1:near`)

* `headN m c`: the heads `λ_i` with the replacement of Table `A1:phi` at `i = m` and with the prefixes of
  the row `c n` of Table `A1:Ngroup` in the complete group with the number `n` (that is, `H = 4n + 12`).
* `flexibleSet_N`: Lemma `A1:available` (i).
* `Nset m`: the set `𝔑_m`; `Nset_flexible`, `Nset_R0_contains`, `Nset_terminal`: Lemma `A1:Nsystems`.
-/

@[expose] public section

namespace Eppdc.Large

open Finset Sy

/-- Table `A1:Ngroup`: the prefixes at `T⁻, U⁻, V⁻, W⁻` in a complete group. -/
def nRows : List (List (List Let)) :=
  [[[T, 0, S, 1, Q, 2, R], [U, 0, T, 1, R, 3, S, 2], [V, 1, T, 2, U, 3, R, 0, S], [W, 1, U, 0, V, 2, S]],
   [[T, 1, Q, 2, R], [U, 3, R, 0, T, 1, S, 2], [V, 2, T, 0, U, 1, R, 3, S], [W, 1, V, 0, U, 2, S]],
   [[T, 1, Q, 2, R], [U, 1, T, 0, R, 3, S, 2], [V, 0, T, 2, U, 3, R, 1, S], [W, 1, V, 2, S]],
   [[T, 1, Q, 2, R], [U, 1, R, 3, S, 2], [V, 0, R, 3, U, 2, T, 1, S], [W, 1, V, 2, S]]]

/-- The replacement at the start with the residue `t` in the row `c` of Table `A1:Ngroup`. -/
def nTab (c t : ℕ) : List Let × List Let :=
  (((nRows[0]?).getD [])[t]?.getD [], ((nRows[c]?).getD [])[t]?.getD [])

/-- The vertices `x` for which `0x` is omitted in the row `c` of Table `A1:Ngroup`. -/
def omN (c : ℕ) : FS := (([[], [S], [S, U], [S, T, U]] : List (List Let))[c]?.getD []).map
  fun a => (1, 0, a)

/-- Table `A1:phi`: the replacement at `m⁻`. -/
def starTab (i : ℤ) : List Let × List Let :=
  if i = 10 then ([co 10, 1, 8, 2, 9, 3], [co 10, 1, 9, 2, 8, 3])
  else if i % 4 = 0 then ([T, 0, S, 1, Q, 2, R], [T, 1, Q, 2, S, 0, R])
  else if i % 4 = 1 then ([U, 0, T, 1, R, 3, S], [U, 3, R, 1, T, 0, S])
  else if i % 4 = 2 then ([V, 1, T, 2, U, 3], [V, 1, U, 2, T, 3])
  else ([W], [W])

/-- The heads of the systems for the complete graph without the edge `0m`.  In the complete group with the
number `n` the row `c n` of Table `A1:Ngroup` is used. -/
def headN (m : ℤ) (c : ℕ → ℕ) (i : ℤ) : List ℤ :=
  if 12 ≤ i ∧ 4 * ((i - 12) / 4) + 15 ≤ m then
    repl i ((i - 12) / 4) (nTab (c ((i - 12) / 4).toNat) (i % 4).toNat)
  else if i = m then repl i ((i - 12) / 4) (starTab i) else lam i

variable {m x y : ℤ} {c : ℕ → ℕ}

theorem headN_group (n : ℕ) (t : ℕ) (ht : t < 4) (h : 4 * (n : ℤ) + 15 ≤ m) :
    headN m c (4 * n + 12 + t) = repl (4 * n + 12 + t) n (nTab (c n) t) := by
  rw [headN, ite_eq_left (by omega), show (4 * (n : ℤ) + 12 + t - 12) / 4 = n by omega,
    show ((4 * (n : ℤ) + 12 + t) % 4).toNat = t by omega, Int.toNat_natCast]

theorem headN_star (h : ¬ (12 ≤ m ∧ 4 * ((m - 12) / 4) + 15 ≤ m)) :
    headN m c m = repl m ((m - 12) / 4) (starTab m) := by
  rw [headN, ite_eq_right h, ite_eq_left rfl]

theorem headN_lam {i : ℤ} (h : ¬ (12 ≤ i ∧ 4 * ((i - 12) / 4) + 15 ≤ m)) (hi : i ≠ m) :
    headN m c i = lam i := by
  rw [headN, ite_eq_right h, ite_eq_right hi]

/-- The prefixes in the first row of Table `A1:Ngroup` are prefixes of `λ_T, …, λ_W`. -/
theorem prefix_group (n : ℕ) (t : ℕ) (ht : t < 4) (c : ℕ) :
    (nTab c t).1.map (Let.val n) <+: lam (4 * n + 12 + t) := by
  interval_cases t
  · rw [show 4 * (n : ℤ) + 12 + ((0 : ℕ) : ℤ) = 4 * n + 12 by simp, lam_T]; exact ⟨_, rfl⟩
  · rw [show 4 * (n : ℤ) + 12 + ((1 : ℕ) : ℤ) = 4 * n + 13 by push_cast; ring, lam_U]; exact ⟨_, rfl⟩
  · rw [show 4 * (n : ℤ) + 12 + ((2 : ℕ) : ℤ) = 4 * n + 14 by push_cast; ring, lam_V]; exact ⟨_, rfl⟩
  · rw [show 4 * (n : ℤ) + 12 + ((3 : ℕ) : ℤ) = 4 * n + 15 by push_cast; ring, lam_W]
    obtain ⟨q, hq⟩ := rb_eq (2 * n + 7) (n + 1)
    refine ⟨q, ?_⟩
    rw [lamW, hq, show 2 * (n : ℤ) + 7 + 2 * (((n + 1 : ℕ) : ℤ) + 1) = S.val n by simp; ring]
    rfl

theorem nTab_ok : ∀ c < 4, ∀ t < 4, replOk (nTab c t) = true := by decide

theorem prefix_star {i : ℤ} (hi : 10 ≤ i) :
    (starTab i).1.map (Let.val ((i - 12) / 4)) <+: lam i := by
  refine lam_cases (p := fun i => (starTab i).1.map (Let.val ((i - 12) / 4)) <+: lam i)
    ?_ ?_ (fun n => ?_) (fun n => ?_) (fun n => ?_) (fun n => ?_) i hi
  · exact ⟨[7, 0, 5], rfl⟩
  · exact ⟨[1, 9, 0, 10, 2, 7, 3, 8, 5], rfl⟩
  · have h := prefix_group n 0 (by norm_num) 0
    rw [starTab, ite_eq_right (by omega), ite_eq_left (by omega),
      show (4 * (n : ℤ) + 12 - 12) / 4 = n by omega]
    rwa [show 4 * (n : ℤ) + 12 + ((0 : ℕ) : ℤ) = 4 * n + 12 by simp] at h
  · have h := prefix_trans (old := [U, 0, T, 1, R, 3, S]) ⟨[2], rfl⟩ (prefix_group n 1 (by norm_num) 0)
    rw [starTab, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show (4 * (n : ℤ) + 13 - 12) / 4 = n by omega]
    rwa [show 4 * (n : ℤ) + 12 + ((1 : ℕ) : ℤ) = 4 * n + 13 by push_cast; ring] at h
  · have h := prefix_trans (old := [V, 1, T, 2, U, 3]) ⟨[R, 0, S], rfl⟩
      (prefix_group n 2 (by norm_num) 0)
    rw [starTab, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show (4 * (n : ℤ) + 14 - 12) / 4 = n by omega]
    rwa [show 4 * (n : ℤ) + 12 + ((2 : ℕ) : ℤ) = 4 * n + 14 by push_cast; ring] at h
  · have h := prefix_trans (old := [W]) ⟨[1, U, 0, V, 2, S], rfl⟩ (prefix_group n 3 (by norm_num) 0)
    rw [starTab, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), show (4 * (n : ℤ) + 15 - 12) / 4 = n by omega]
    rwa [show 4 * (n : ℤ) + 12 + ((3 : ℕ) : ℤ) = 4 * n + 15 by push_cast; ring] at h

theorem starTab_ok (i : ℤ) : replOk (starTab i) = true ∧ ∀ a ∈ (starTab i).1, a ∈ (starTab i).2 := by
  unfold starTab; split_ifs <;> decide

theorem index_eq {i : ℤ} (h : 12 ≤ i) : i = 4 * (((i - 12) / 4).toNat : ℤ) + 12 + ((i % 4).toNat : ℕ) ∧
    (i - 12) / 4 = (((i - 12) / 4).toNat : ℤ) ∧ (i % 4).toNat < 4 := by omega

/-- The words `headN m c i` are heads with the centres `⌊i/2⌋`, and their letters are letters of `λ_i`. -/
theorem isHead_headN (hc : ∀ n, c n < 4) {i : ℤ} (hi : 10 ≤ i) :
    IsHead i (i / 2) (headN m c i) ∧ ∀ u ∈ headN m c i, u ∈ lam i := by
  unfold headN
  split_ifs with h1 h2
  · obtain ⟨e1, e2, e3⟩ := index_eq h1.1
    refine isHead_repl hi ?_ (nTab_ok _ (hc _) _ e3)
    have := prefix_group ((i - 12) / 4).toNat _ e3 (c ((i - 12) / 4).toNat)
    rw [← e1, ← e2] at this
    exact this
  · exact isHead_repl hi (prefix_star hi) (starTab_ok i).1
  · exact ⟨isHead_lam hi, fun _ h => h⟩

/-- **Lemma `A1:groups` (i)** (inventories): the prefixes of the row `c n` decrease the inventory of a
complete group by `2 ∑ ⟨0, x⟩` for the omitted `x`. -/
theorem sum_group_N (hc : ∀ n, c n < 4) (hx : 0 ≤ x) (hxy : x < y) (n : ℕ)
    (h : 4 * (n : ℤ) + 15 ≤ m) :
    pc (headN m c (4 * n + 12)) x y + pc (headN m c (4 * n + 13)) x y +
      pc (headN m c (4 * n + 14)) x y + pc (headN m c (4 * n + 15)) x y =
    pc (lam (4 * n + 12)) x y + pc (lam (4 * n + 13)) x y + pc (lam (4 * n + 14)) x y +
      pc (lam (4 * n + 15)) x y - 2 * eval n (omN (c n)) x y := by
  have e : ∀ t < 4, pc (headN m c (4 * n + 12 + (t : ℕ))) x y = pc (lam (4 * n + 12 + (t : ℕ))) x y +
      eval n (chg (nTab (c n) t)) x y := fun t ht => by
    rw [headN_group n t ht h, pc_repl (prefix_group n t ht _) (nTab_ok _ (hc n) t ht)]
  have e0 := e 0 (by norm_num); have e1 := e 1 (by norm_num)
  have e2 := e 2 (by norm_num); have e3 := e 3 (by norm_num)
  rw [show 4 * (n : ℤ) + 12 + ((0 : ℕ) : ℤ) = 4 * n + 12 by simp] at e0
  rw [show 4 * (n : ℤ) + 12 + ((1 : ℕ) : ℤ) = 4 * n + 13 by push_cast; ring] at e1
  rw [show 4 * (n : ℤ) + 12 + ((2 : ℕ) : ℤ) = 4 * n + 14 by push_cast; ring] at e2
  rw [show 4 * (n : ℤ) + 12 + ((3 : ℕ) : ℤ) = 4 * n + 15 by push_cast; ring] at e3
  have tab : ∀ c < 4, vanish none (chg (nTab c 0) ++ chg (nTab c 1) ++ chg (nTab c 2) ++
      chg (nTab c 3) ++ smul 2 (omN c)) = true := by decide
  have := eval_eq_zero (n := n) (tab (c n) (hc n)) hx (by omega : 0 ≤ y)
  simp only [eval_append, eval_smul] at this
  linarith

theorem sum_headN_groups (hc : ∀ n, c n < 4) (hx : 0 ≤ x) (hxy : x < y) (g : ℕ)
    (h : 4 * (g : ℤ) + 11 ≤ m) (h11 : 11 < m ∨ 1 ≤ g) :
    ∑ i ∈ Icc 10 (4 * (g : ℤ) + 11), pc (headN m c i) x y =
      ∑ i ∈ Icc 10 (4 * (g : ℤ) + 11), pc (lam i) x y - 2 * ∑ n ∈ range g, eval n (omN (c n)) x y := by
  have h12 : 11 < m := by omega
  clear h11
  induction g with
  | zero =>
    rw [range_zero, sum_empty, mul_zero, sub_zero]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_Icc.1 hi
    rw [headN_lam (by omega) (by omega)]
  | succ g ih =>
    push_cast at h
    rw [sum_group 10 g (by omega), sum_group 10 g (by omega), ih (by omega), sum_range_succ,
      sum_group_N hc hx hxy g (by omega)]
    ring

/-- The number of complete groups. -/
def grp (m : ℤ) : ℕ := ((m - 11) / 4).toNat

/-- The sum `Γ + Φ` of Lemmas `A1:gamma` and `A1:Nsystems` as a formal sum.  Here `m = 4g + 11 + r`. -/
def gamN : ℕ → FS
  | 0 => [(-1, 0, S), (-1, 0, T)]
  | 1 => [(-1, 0, S), (-1, 0, T)] ++ dT ++ chg (starTab 12)
  | 2 => [(-1, 0, S), (-1, 0, T)] ++ dT ++ dU ++ chg (starTab 13)
  | _ => [(-1, 0, S), (-1, 0, T)] ++ dT ++ dU ++ dV ++ chg (starTab 14)

/-- The left part of Lemma `A1:gamma` with the replacement at `m⁻`, for `m = 4g + 11 + r ≥ 11`. -/
theorem sum_headN (hc : ∀ n, c n < 4) (hx : 0 ≤ x) (hxy : x < y) (g r : ℕ) (hr : r < 4)
    (hm : m = 4 * (g : ℤ) + 11 + r) :
    eval 0 inv10 x y + ∑ i ∈ Icc 10 m, pc (headN m c i) x y =
      ∑ k ∈ Icc 0 (5 - 1), tlInv noQ k x y + ∑ i ∈ Icc 0 m, rayI i x y +
        (eval g (gamN r) x y - 2 * ∑ n ∈ range g, eval n (omN (c n)) x y) := by
  have hbase := sum_lam hx hxy g
  have hstar : ∀ n : ℕ, ∀ j : ℤ, (j = 12 ∨ j = 13 ∨ j = 14) → m = 4 * n + j →
      pc (headN m c (4 * n + j)) x y = pc (lam (4 * n + j)) x y + eval n (chg (starTab j)) x y := by
    intro n j hj hmj
    rw [← hmj, headN_star (by omega), pc_repl (prefix_star (by omega)) (starTab_ok m).1]
    have h1 : (m - 12) / 4 = n := by omega
    have h2 : starTab m = starTab j := by
      unfold starTab
      rcases hj with rfl | rfl | rfl
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]; rfl
    rw [h1, h2]
  have hlam : ∀ n : ℕ, ∀ j : ℤ, 12 ≤ j → 4 * n + j < m → m < 4 * n + 15 →
      headN m c (4 * n + j) = lam (4 * n + j) := by
    intro n j h1 h2 h3
    exact headN_lam (by omega) (by omega)
  interval_cases r
  · -- all groups are complete
    rw [show 4 * (g : ℤ) + 11 + ((0 : ℕ) : ℤ) = 4 * g + 11 by simp] at hm
    by_cases h11 : 1 ≤ g
    · have := sum_headN_groups (m := m) hc hx hxy g (by omega) (Or.inr h11)
      rw [← hm] at this hbase
      rw [this]
      simp only [gamN]
      change _ = ∑ k ∈ Icc 0 4, _ + _ + _
      linarith
    · obtain rfl : g = 0 := by omega
      have h2 : m = 11 := by simpa using hm
      rw [range_zero, sum_empty, mul_zero, sub_zero]
      have : ∑ i ∈ Icc 10 m, pc (headN m c i) x y = ∑ i ∈ Icc 10 m, pc (lam i) x y := by
        refine sum_congr rfl fun i hi => ?_
        have hi := mem_Icc.1 hi
        by_cases h3 : i = m
        · rw [h3, headN_star (by omega), pc_repl (prefix_star (by omega)) (starTab_ok m).1, h2]
          have h4 : eval ((11 - 12) / 4) (chg (starTab 11)) x y = 0 := rfl
          rw [h4, add_zero]
        · rw [headN_lam (by omega) h3]
      rw [← hm] at hbase
      rw [this]
      exact hbase
  · have hg := sum_headN_groups (m := m) hc hx hxy g (by push_cast at hm; omega)
      (Or.inl (by push_cast at hm; omega))
    have hm' : m = 4 * (g : ℤ) + 12 := by rw [hm]; push_cast; ring
    have e1 : ∀ (a : ℤ) (f : ℤ → ℤ), a ≤ 10 → ∑ i ∈ Icc a m, f i = ∑ i ∈ Icc a (4 * (g : ℤ) + 11), f i +
        f (4 * g + 12) := by
      intro a f ha
      rw [show m = 4 * (g : ℤ) + 11 + 1 by omega, Icc_eq_snoc _ _ (by omega)]
      ring_nf
    rw [e1 10 _ le_rfl, e1 0 _ (by norm_num), hg, hstar g 12 (by norm_num) hm', lam_T,
      pc_lamT g hx hxy, rayI_T]
    simp only [gamN, eval_append]
    change _ = ∑ k ∈ Icc 0 4, _ + _ + _
    linarith
  · have hg := sum_headN_groups (m := m) hc hx hxy g (by push_cast at hm; omega)
      (Or.inl (by push_cast at hm; omega))
    have hm' : m = 4 * (g : ℤ) + 13 := by rw [hm]; push_cast; ring
    have e1 : ∀ (a : ℤ) (f : ℤ → ℤ), a ≤ 10 → ∑ i ∈ Icc a m, f i = ∑ i ∈ Icc a (4 * (g : ℤ) + 11), f i +
        f (4 * g + 12) + f (4 * g + 13) := by
      intro a f ha
      rw [show m = 4 * (g : ℤ) + 11 + 1 + 1 by omega, Icc_eq_snoc _ _ (by omega),
        Icc_eq_snoc _ _ (by omega)]
      ring_nf
    rw [e1 10 _ le_rfl, e1 0 _ (by norm_num), hg, hstar g 13 (by norm_num) hm',
      hlam g 12 le_rfl (by omega) (by omega), lam_T, lam_U, pc_lamT g hx hxy, pc_lamU g hx hxy,
      rayI_T, rayI_U]
    simp only [gamN, eval_append]
    change _ = ∑ k ∈ Icc 0 4, _ + _ + _
    linarith
  · have hg := sum_headN_groups (m := m) hc hx hxy g (by push_cast at hm; omega)
      (Or.inl (by push_cast at hm; omega))
    have hm' : m = 4 * (g : ℤ) + 14 := by rw [hm]; push_cast; ring
    have e1 : ∀ (a : ℤ) (f : ℤ → ℤ), a ≤ 10 → ∑ i ∈ Icc a m, f i = ∑ i ∈ Icc a (4 * (g : ℤ) + 11), f i +
        f (4 * g + 12) + f (4 * g + 13) + f (4 * g + 14) := by
      intro a f ha
      rw [show m = 4 * (g : ℤ) + 11 + 1 + 1 + 1 by omega, Icc_eq_snoc _ _ (by omega),
        Icc_eq_snoc _ _ (by omega), Icc_eq_snoc _ _ (by omega)]
      ring_nf
    rw [e1 10 _ le_rfl, e1 0 _ (by norm_num), hg, hstar g 14 (by norm_num) hm',
      hlam g 12 le_rfl (by omega) (by omega), hlam g 13 (by norm_num) (by omega) (by omega), lam_T,
      lam_U, lam_V, pc_lamT g hx hxy, pc_lamU g hx hxy, pc_lamV g hx hxy, rayI_T, rayI_U, rayI_V]
    simp only [gamN, eval_append]
    change _ = ∑ k ∈ Icc 0 4, _ + _ + _
    linarith

/-- The sum `Γ + Φ` for `m = 10`. -/
def gamTen : FS := smul (-1) deltaFS ++ d10 ++ chg (starTab 10)

theorem sum_headN_ten (hx : 0 ≤ x) (hxy : x < y) :
    eval 0 inv10 x y + ∑ i ∈ Icc 10 10, pc (headN 10 c i) x y =
      ∑ k ∈ Icc 0 (5 - 1), tlInv noQ k x y + ∑ i ∈ Icc 0 10, rayI i x y + eval 0 gamTen x y := by
  rw [low_centres hx hxy 0, Icc_self, sum_singleton, headN_star (by norm_num),
    pc_repl (prefix_star le_rfl) (starTab_ok 10).1, pc_lam10 hx hxy 0,
    show (10 : ℤ) = 9 + 1 by norm_num, Icc_eq_snoc 0 9 (by norm_num)]
  have : eval ((9 + 1 - 12) / 4) (chg (starTab (9 + 1))) x y = eval 0 (chg (starTab (9 + 1))) x y :=
    eval_of_allCo (by decide) _ _
  rw [this]
  simp only [gamTen, eval_append, eval_smul]
  norm_num only
  change _ = ∑ k ∈ Icc 0 4, _ + _ + _
  linarith

end Eppdc.Large
