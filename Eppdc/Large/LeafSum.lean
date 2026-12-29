module

public import Eppdc.Large.Leaf

/-!
# The complete graph with a leaf: inventories

`left_L`, `left_E`: the left part; `right_P`: the right part; `central_L`: equations `A1:Ksum`
and `lcl:central` together.  All sums are compared with the rays `𝗋₀, …, 𝗋_m` and the tails with the centres
`0, …, 5` on the left and `0, …, 4` on the right.
-/

@[expose] public section

namespace Eppdc.Large

open Finset Sy

variable {m x y : ℤ} {c : ℕ → ℕ}

/-- `∑ ⟨0, j⟩` over `2 ≤ j ≤ b`. -/
def zsum (b x y : ℤ) : ℤ := ∑ j ∈ Icc 2 b, pr 0 j x y

theorem zsum_succ (b : ℤ) (hb : 1 ≤ b) : zsum (b + 1) x y = zsum b x y + pr 0 (b + 1) x y :=
  Icc_eq_snoc _ _ (by omega) _

/-- The terms `[λ_i] - [𝗋_i]` for the start with residue `t`. -/
def dTab : ℕ → FS
  | 0 => dT
  | 1 => dU
  | 2 => dV
  | _ => dW

theorem pc_lam_ray (g t : ℕ) (ht : t < 4) (hx : 0 ≤ x) (h : x < y) :
    pc (lam (4 * g + 12 + t)) x y = rayI (4 * g + 12 + t) x y + eval g (dTab t) x y := by
  interval_cases t
  · rw [show 4 * (g : ℤ) + 12 + ((0 : ℕ) : ℤ) = 4 * g + 12 by simp, lam_T, rayI_T]
    exact pc_lamT g hx h
  · rw [show 4 * (g : ℤ) + 12 + ((1 : ℕ) : ℤ) = 4 * g + 13 by push_cast; ring, lam_U, rayI_U]
    exact pc_lamU g hx h
  · rw [show 4 * (g : ℤ) + 12 + ((2 : ℕ) : ℤ) = 4 * g + 14 by push_cast; ring, lam_V, rayI_V]
    exact pc_lamV g hx h
  · rw [show 4 * (g : ℤ) + 12 + ((3 : ℕ) : ℤ) = 4 * g + 15 by push_cast; ring, lam_W, rayI_W]
    exact pc_lamW g hx h

/-- A sum over the first `r` starts of a group. -/
theorem sum_part (a : ℤ) (g r : ℕ) (ha : a ≤ 4 * g + 12) (f : ℤ → ℤ) :
    ∑ i ∈ Icc a (4 * (g : ℤ) + 11 + r), f i = ∑ i ∈ Icc a (4 * (g : ℤ) + 11), f i +
      ∑ t ∈ range r, f (4 * g + 12 + t) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 4 * (g : ℤ) + 11 + ((r + 1 : ℕ) : ℤ) = 4 * g + 11 + r + 1 by push_cast; ring,
      Icc_eq_snoc _ _ (by omega), ih, sum_range_succ,
      show 4 * (g : ℤ) + 11 + r + 1 = 4 * g + 12 + r by ring]
    ring

/-- The concatenation of the formal sums `f 0, …, f (r - 1)`. -/
def cat (f : ℕ → FS) : ℕ → FS
  | 0 => []
  | r + 1 => cat f r ++ f r

theorem eval_cat (f : ℕ → FS) (r : ℕ) (n : ℤ) :
    eval n (cat f r) x y = ∑ t ∈ range r, eval n (f t) x y := by
  induction r with
  | zero => rfl
  | succ r ih => rw [cat, eval_append, ih, sum_range_succ]

/-- The difference between the sum of the unchanged heads and the rays, for `m = 4g + 11 + r`. -/
def baseF (r : ℕ) : FS := [(-1, 0, S), (-1, 0, T)] ++ cat dTab r

theorem sum_lam_part (hx : 0 ≤ x) (h : x < y) (g r : ℕ) (hr : r < 4) :
    eval 0 inv10 x y + ∑ i ∈ Icc 10 (4 * (g : ℤ) + 11 + r), pc (lam i) x y =
      ∑ k ∈ Icc 0 4, tlInv noQ k x y + ∑ i ∈ Icc 0 (4 * (g : ℤ) + 11 + r), rayI i x y +
        eval g (baseF r) x y := by
  have h1 := sum_lam hx h g
  rw [sum_part 10 g r (by omega), sum_part 0 g r (by omega), baseF, eval_append, eval_cat]
  have h2 : ∑ t ∈ range r, pc (lam (4 * g + 12 + t)) x y =
      ∑ t ∈ range r, rayI (4 * g + 12 + t) x y + ∑ t ∈ range r, eval g (dTab t) x y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun t ht => pc_lam_ray g t (by have := mem_range.1 ht; omega) hx h
  rw [h2]; linarith

/-! ### The right part -/

/-- The change of the inventory at the first three positive starts. -/
def chP (m : ℤ) (e : Bool) (x y : ℤ) : ℤ :=
  eval (gr m) (chg (rhoTab e (cls m) 0)) x y + eval (gr (m - 1)) (chg (rhoTab e (cls m) 1)) x y +
    eval (gr (m - 2)) (chg (rhoTab e (cls m) 2)) x y

/-- The right part of the families for the complete graph with a leaf. -/
theorem right_P (e : Bool) (hm : 12 ≤ m) (hx : 0 ≤ x) (h : x < y) :
    eval 0 inv10 x y + ∑ i ∈ Icc 10 m, pc (headP m e i) x y =
      ∑ k ∈ Icc 0 4, tlInv noQ k x y + ∑ i ∈ Icc 0 m, rayI i x y +
        (eval (grp m) (baseF (res m)) x y + chP m e x y) := by
  have h1 := sum_lam_part hx h (grp m) (res m) (by unfold res; omega)
  rw [show 4 * (grp m : ℤ) + 11 + res m = m by unfold res grp; omega] at h1
  have key : ∑ i ∈ Icc 10 m, pc (headP m e i) x y = ∑ i ∈ Icc 10 m, pc (lam i) x y + chP m e x y := by
    have split : ∀ f : ℤ → ℤ, ∑ i ∈ Icc 10 m, f i = ∑ i ∈ Icc 10 (m - 3), f i + f (m - 2) + f (m - 1) +
        f m := fun f => by
      have h0 : m = m - 3 + 1 + 1 + 1 := by ring
      conv_lhs => rw [h0, Icc_eq_snoc _ _ (by omega), Icc_eq_snoc _ _ (by omega),
        Icc_eq_snoc _ _ (by omega)]
      rw [show m - 3 + 1 = m - 2 by ring, show m - 2 + 1 = m - 1 by ring, show m - 1 + 1 = m by ring]
    rw [split, split]
    have h2 : ∑ i ∈ Icc 10 (m - 3), pc (headP m e i) x y = ∑ i ∈ Icc 10 (m - 3), pc (lam i) x y :=
      sum_congr rfl fun i hi => by
        rw [headP, ite_eq_right (by have := mem_Icc.1 hi; omega)]
    have h3 : ∀ j : ℕ, j < 3 → pc (headP m e (m - j)) x y = pc (lam (m - j)) x y +
        eval (gr (m - j)) (chg (rhoTab e (cls m) j)) x y := fun j hj => by
      rw [headP, ite_eq_left (by omega), show (m - (m - (j : ℤ))).toNat = j by omega,
        pc_repl (prefix_rho e hm j hj) (rhoTab_ok _ _ (cls_lt hm) _ hj)]
    have e0 := h3 0 (by norm_num); have e1 := h3 1 (by norm_num); have e2 := h3 2 (by norm_num)
    rw [Nat.cast_zero, sub_zero] at e0
    rw [Nat.cast_one] at e1
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl] at e2
    rw [h2, e0, e1, e2, chP]; ring
  rw [key]; linarith

/-! ### The left part -/

/-- The edges at `0` that are added in a selected group. -/
def adL (c : ℕ) : FS := if c = 1 then [(1, 0, S), (1, 0, U)] else []

/-- The sum of the edges at `0` that are added in the selected complete groups. -/
def adSum (m : ℤ) (c : ℕ → ℕ) (x y : ℤ) : ℤ := ∑ n ∈ range (grp m), eval n (adL (c n)) x y

/-- The last terms of equation `A1:leftchange` and of `sum_lam`, together with `-01`. -/
def endL : FS := [(-1, 0, S), (-1, 0, T), (-1, 0, 1), (-1, 0, R), (1, 1, R)]

theorem eval_zero_none {F : FS} (hF : vanish none (fixed F) = true) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    eval 0 F x y = 0 := by
  rw [← eval_fixed]; exact eval_eq_zero hF hx hy

theorem zsum_nine : zsum 9 x y = eval 0 (zeroFS [2, 3, 4, 5, 6, 7, 8, 9]) x y := by
  have hI : Icc (2 : ℤ) 9 = {2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [zsum, hI, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton]
  simp [zeroFS]

set_option maxRecDepth 100000 in
/-- Equation `A1:changetwelve`. -/
theorem left_base (hx : 0 ≤ x) (h : x < y) : eval 0 inv12 x y =
    ∑ k ∈ Icc 0 5, tlInv noQ k x y + ∑ i ∈ Icc 0 11, rayI i x y + eval 0 endL x y - 2 * zsum 9 x y := by
  have h1 := sum_lam hx h 0
  rw [show 4 * ((0 : ℕ) : ℤ) + 11 = 9 + 1 + 1 by norm_num, Icc_eq_snoc 10 _ (by norm_num),
    Icc_eq_snoc 10 _ (by norm_num), Icc_eq_zero 10 9 (by norm_num)] at h1
  rw [show (5 : ℤ) = 4 + 1 by norm_num, Icc_eq_snoc 0 4 (by norm_num), zsum_nine]
  norm_num only at h1 ⊢
  rw [← eval_tlFS 0 5]
  have e10 : pc (lam 10) x y = eval 0 (inv (coW (lam 10))) x y := (eval_coW _ _).symm
  have e11 : pc (lam 11) x y = eval 0 (inv (coW (lam 11))) x y := (eval_coW _ _).symm
  rw [e10, e11] at h1
  have := eval_zero_none (F := inv10 ++ inv (coW (lam 10)) ++ inv (coW (lam 11)) ++ smul (-1) inv12 ++
    tlFS 5 ++ endL ++ [(1, 0, S), (1, 0, T)] ++ smul (-2) (zeroFS [2, 3, 4, 5, 6, 7, 8, 9]))
    (by decide) hx (by omega : 0 ≤ y)
  simp only [eval_append, eval_smul, eval_cons, eval_nil] at this h1 ⊢
  linarith

theorem zsum_group (g : ℕ) : zsum (4 * ((g + 1 : ℕ) : ℤ) + 9) x y =
    zsum (4 * (g : ℤ) + 9) x y + eval g [(1, 0, R), (1, 0, S), (1, 0, T), (1, 0, U)] x y := by
  rw [show 4 * ((g + 1 : ℕ) : ℤ) + 9 = 4 * g + 9 + 1 + 1 + 1 + 1 by push_cast; ring,
    zsum_succ _ (by omega), zsum_succ _ (by omega), zsum_succ _ (by omega), zsum_succ _ (by omega)]
  simp only [eval_cons, eval_nil, val_zero, val_hi]
  rw [show 4 * (g : ℤ) + 9 + 1 = 4 * g + 10 by ring, show 4 * (g : ℤ) + 10 + 1 = 4 * g + 11 by ring,
    show 4 * (g : ℤ) + 11 + 1 = 4 * g + 12 by ring, show 4 * (g : ℤ) + 12 + 1 = 4 * g + 13 by ring]
  ring

theorem pc_headL (hc : ∀ n, c n < 2) (n t : ℕ) (ht : t < 4) :
    pc (headL m c (4 * n + 12 + t)) x y = pc (lam (4 * n + 12 + t)) x y +
      eval n (chg (muTab (decide ((n : ℤ) = 0)) (if 4 * (n : ℤ) + 15 ≤ m then c n else 0) t)) x y := by
  have hc' : (if 4 * (n : ℤ) + 15 ≤ m then c n else 0) < 2 := by
    split_ifs <;> [exact hc _; norm_num]
  rw [headL, (gr_eq n t ht).1, (gr_eq n t ht).2, Int.toNat_natCast,
    pc_repl (prefix_mu n t _ ht hc') (muTab_ok _ _ hc' _ ht)]

/-- The formal sum for the step from one complete group to the next. -/
def stepF (z : Bool) (c : ℕ) : FS :=
  cat (fun t => dTab t ++ chg (muTab z c t)) 4 ++ endL ++ smul (-1) (shift endL) ++
    [(2, 0, R), (2, 0, S), (2, 0, T), (2, 0, U)] ++ smul (-2) (adL c)

set_option maxRecDepth 100000 in
theorem stepF_true : ∀ c < 2, vanish none (fixed (stepF true c)) = true := by decide
set_option maxRecDepth 100000 in
theorem stepF_false : ∀ c < 2, vanish none (stepF false c) = true := by decide

/-- Equation `A1:leftchange`, with the changes of Lemma `A1:groups` (ii). -/
theorem left_groups (hc : ∀ n, c n < 2) (hx : 0 ≤ x) (h : x < y) (g : ℕ) (hg : 4 * (g : ℤ) + 11 ≤ m) :
    eval 0 inv12 x y + ∑ i ∈ Icc 12 (4 * (g : ℤ) + 11), pc (headL m c i) x y =
      ∑ k ∈ Icc 0 5, tlInv noQ k x y + ∑ i ∈ Icc 0 (4 * (g : ℤ) + 11), rayI i x y + eval g endL x y -
        2 * zsum (4 * g + 9) x y + 2 * ∑ n ∈ range g, eval n (adL (c n)) x y := by
  induction g with
  | zero =>
    have := left_base hx h
    rw [show 4 * ((0 : ℕ) : ℤ) + 11 = 11 by norm_num, Icc_eq_zero 12 11 (by norm_num), range_zero,
      sum_empty, show 4 * ((0 : ℕ) : ℤ) + 9 = 9 by norm_num, Nat.cast_zero]
    linarith
  | succ g ih =>
    have hg' : 4 * (g : ℤ) + 15 ≤ m := by push_cast at hg; omega
    have h1 : ∀ (a : ℤ) (f : ℤ → ℤ), a ≤ 4 * g + 12 → ∑ i ∈ Icc a (4 * ((g + 1 : ℕ) : ℤ) + 11), f i =
        ∑ i ∈ Icc a (4 * (g : ℤ) + 11), f i + ∑ t ∈ range 4, f (4 * g + 12 + t) := fun a f ha => by
      rw [← sum_part a g 4 ha]; congr 2
    have h2 : ∑ t ∈ range 4, pc (headL m c (4 * g + 12 + t)) x y =
        ∑ t ∈ range 4, rayI (4 * g + 12 + t) x y +
          eval g (cat (fun t => dTab t ++ chg (muTab (decide ((g : ℤ) = 0)) (c g) t)) 4) x y := by
      rw [eval_cat, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      have ht := mem_range.1 ht
      rw [pc_headL hc g t ht, pc_lam_ray g t ht hx h, ite_eq_left hg', eval_append]; ring
    have h3 : eval g (stepF (decide ((g : ℤ) = 0)) (c g)) x y = 0 := by
      cases g with
      | zero => exact eval_zero_none (stepF_true _ (hc _)) hx (by omega)
      | succ g =>
        rw [show decide (((g + 1 : ℕ) : ℤ) = 0) = false from decide_eq_false (by omega)]
        exact eval_eq_zero (stepF_false _ (hc _)) hx (by omega)
    have h4 : eval g (shift endL) x y = eval ((g + 1 : ℕ) : ℤ) endL x y := by
      rw [eval_shift]; push_cast; rfl
    rw [h1 12 _ (by omega), h1 0 _ (by omega), h2, zsum_group, sum_range_succ (fun n : ℕ => eval n (adL (c n)) x y) g, ← h4]
    have ih := ih (by omega)
    rw [stepF] at h3
    simp only [eval_append, eval_smul, eval_cons, eval_nil] at h3 ⊢
    linarith

/-- The sum of the changes at the starts of the last, incomplete group. -/
def lastL (z : Bool) (r : ℕ) : FS := endL ++ cat (fun t => dTab t ++ chg (muTab z 0 t)) r

/-- The part of the inventory at the left that does not depend on the selected groups. -/
def GamL (m x y : ℤ) : ℤ :=
  eval (grp m) (lastL (decide ((grp m : ℤ) = 0)) (res m)) x y - 2 * zsum (4 * grp m + 9) x y

theorem grp_res (hm : 11 ≤ m) : 4 * (grp m : ℤ) + 11 + res m = m ∧ res m < 4 := by
  unfold res grp; omega

/-- The left part of the families for the complete graph with a leaf. -/
theorem left_L (hc : ∀ n, c n < 2) (hm : 12 ≤ m) (hx : 0 ≤ x) (h : x < y) :
    eval 0 inv12 x y + ∑ i ∈ Icc 12 m, pc (headL m c i) x y =
      ∑ k ∈ Icc 0 5, tlInv noQ k x y + ∑ i ∈ Icc 0 m, rayI i x y +
        (GamL m x y + 2 * adSum m c x y) := by
  obtain ⟨h1, h2⟩ := grp_res (by omega : 11 ≤ m)
  have h3 := left_groups (m := m) hc hx h (grp m) (by omega)
  have h4 : ∑ t ∈ range (res m), pc (headL m c (4 * grp m + 12 + t)) x y =
      ∑ t ∈ range (res m), rayI (4 * grp m + 12 + t) x y +
        eval (grp m) (cat (fun t => dTab t ++ chg (muTab (decide ((grp m : ℤ) = 0)) 0 t)) (res m)) x y := by
    rw [eval_cat, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    rw [pc_headL hc _ t (by omega), pc_lam_ray _ t (by omega) hx h, ite_eq_right (by omega), eval_append]
    ring
  have h5 := sum_part 12 (grp m) (res m) (by omega) fun i => pc (headL m c i) x y
  have h6 := sum_part 0 (grp m) (res m) (by omega) fun i => rayI i x y
  rw [h1] at h5 h6
  rw [h5, h6, h4, GamL, lastL, eval_append, adSum]
  linarith

/-- The change of the inventory at `L_m` by the replacement of Table `A1:one`, for even `m ≥ 16`, and by the
insertion of `0` between `1` and `m - 1`. -/
def exI (m x y : ℤ) : ℤ :=
  pr 0 1 x y + pr 0 (m - 1) x y - pr 1 (m - 1) x y +
    if 16 ≤ m ∧ m % 2 = 0 then pr 1 (m - 1) x y + pr 2 m x y - pr 1 m x y - pr 2 (m - 1) x y else 0

/-- The sum `exI` as a formal sum, where `h` is the letter `m`. -/
def insF (b : Bool) (h : ℤ) : FS :=
  [(1, 0, 1), (1, 0, hi (h - 1)), (-1, 1, hi (h - 1))] ++
    if b then [(1, 1, hi (h - 1)), (1, 2, hi h), (-1, 1, hi h), (-1, 2, hi (h - 1))] else []

theorem eval_insF {n h : ℤ} {b : Bool} (hm : 4 * n + h = m) (hb : b = true ↔ 16 ≤ m ∧ m % 2 = 0) :
    eval n (insF b h) x y = exI m x y := by
  have h1 : 4 * n + (h - 1) = m - 1 := by omega
  unfold insF exI
  cases b
  · rw [ite_eq_right (by simp), ite_eq_right (fun h => by simpa using hb.2 h)]
    simp only [eval_append, eval_cons, eval_nil, val_zero, val_one, val_hi, h1]; ring
  · rw [ite_eq_left (hb.1 rfl), ite_eq_left rfl]
    simp only [eval_append, eval_cons, eval_nil, val_zero, val_one, val_two, val_hi, h1, hm]; ring

set_option maxRecDepth 100000 in
theorem insF_ok : ∀ z : Bool, ∀ t < 4,
    vanish none (chg (exTab z t) ++ smul (-1) (chg (muTab z 0 t)) ++ smul (-1) (insF (!z && t % 2 == 0) (12 + t))) = true := by
  decide

/-- The left part of the families of Lemma `A1:extra`. -/
theorem left_E (hm : 12 ≤ m) (hx : 0 ≤ x) (h : x < y) :
    eval 0 inv12 x y + ∑ i ∈ Icc 12 m, pc (headE m i) x y =
      ∑ k ∈ Icc 0 5, tlInv noQ k x y + ∑ i ∈ Icc 0 m, rayI i x y +
        (GamL m x y + exI m x y) := by
  have h1 := left_L (c := fun _ => 0) (fun _ => by norm_num) hm hx h
  have h2 : adSum m (fun _ => 0) x y = 0 := sum_eq_zero fun _ _ => rfl
  obtain ⟨e1, e2, e3⟩ := index_gr hm
  have h3 : pc (headE m m) x y = pc (headL m (fun _ => 0) m) x y +
      exI m x y := by
    have h4 : headL m (fun _ => 0) m = repl m (gr m) (muTab (decide (gr m = 0)) 0 (m % 4).toNat) := by
      rw [headL]; congr 2; split_ifs <;> rfl
    have h5 := prefix_mu (gr m).toNat _ 0 e3 (by norm_num)
    rw [← e1, ← e2] at h5
    rw [headE, ite_eq_left rfl, h4, pc_repl (prefix_ex hm) (exTab_ok _ _ e3),
      pc_repl h5 (muTab_ok _ _ (by norm_num) _ e3)]
    have h6 := eval_eq_zero (n := gr m) (insF_ok (decide (gr m = 0)) _ e3) hx (by omega : 0 ≤ y)
    rw [eval_append, eval_append, eval_smul, eval_smul, eval_insF (m := m) (by omega) (by
      rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
      unfold gr; omega)] at h6
    linarith
  have h8 : ∀ f : ℤ → ℤ, ∑ i ∈ Icc 12 m, f i = ∑ i ∈ Icc 12 (m - 1), f i + f m := fun f => by
    have := Icc_eq_snoc 12 (m - 1) (by omega) f
    rwa [show m - 1 + 1 = m by ring] at this
  have h9 : ∑ i ∈ Icc 12 (m - 1), pc (headE m i) x y =
      ∑ i ∈ Icc 12 (m - 1), pc (headL m (fun _ => 0) i) x y := sum_congr rfl fun i hi => by
    rw [headE, ite_eq_right (by have := mem_Icc.1 hi; omega)]
  rw [h8, h9, h3]
  rw [h8, h2] at h1
  linarith

/-! ### The central pairs -/

/-- The terms that remain for `e = true`. -/
def remF (b : Bool) (h : ℤ) (e : Bool) : FS :=
  if e then insF b h ++ [(-2, 0, hi (h - 1))] else []

/-- The formal sum for `m = 12, 13, 14`. -/
def smallF (e : Bool) (r : ℕ) : FS :=
  lastL true r ++ cat (fun t => [(2, 0, hi (10 + t))]) (r + 2) ++
    refl (11 + r) (baseF r ++ cat (fun j => chg (rhoTab e (r - 1) j)) 3) ++ remF false (11 + r) e

/-- The formal sum for `m = 4n + 15 + q`. -/
def largeF (e : Bool) (q : ℕ) : FS :=
  shift (lastL false q ++ cat (fun t => [(2, 0, hi (10 + t))]) (q + 2)) ++
    refl (15 + q) (shift (baseF q) ++
      cat (fun j => if j < q then shift (chg (rhoTab e (3 + q) j)) else chg (rhoTab e (3 + q) j)) 3) ++
    remF (q % 2 == 1) (15 + q) e

set_option maxRecDepth 100000 in
theorem smallF_ok : ∀ e : Bool, ∀ r < 3, vanish (some (11 + (r + 1 : ℕ))) (fixed (smallF e (r + 1))) = true := by
  decide

set_option maxRecDepth 100000 in
theorem largeF_ok : ∀ e : Bool, ∀ q : ℕ, q < 4 → vanish (some (15 + q)) (largeF e q) = true := by
  decide

theorem zsum_part (b : ℤ) (hb : 1 ≤ b) (r : ℕ) :
    zsum (b + r) x y = zsum b x y + ∑ t ∈ range r, pr 0 (b + 1 + t) x y := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show b + ((r + 1 : ℕ) : ℤ) = b + r + 1 by push_cast; ring, zsum_succ _ (by omega), ih,
      sum_range_succ, show b + r + 1 = b + 1 + r by ring]
    ring

theorem eval_remF {n h : ℤ} {b : Bool} (e : Bool) (hm : 4 * n + h = m)
    (hb : b = true ↔ 16 ≤ m ∧ m % 2 = 0) :
    eval n (remF b h e) x y = if e then exI m x y - 2 * pr 0 (m - 1) x y else 0 := by
  cases e
  · rfl
  · simp only [remF, ite_true, eval_append, eval_insF hm hb, eval_cons, eval_nil, val_zero, val_hi]
    rw [show 4 * n + (h - 1) = m - 1 by omega]; ring

/-- Equations `A1:Ksum` and `lcl:central`: the two parts of the inventory and all edges `⟨0, j⟩` with
`2 ≤ j ≤ m` cancel; for `e = true` the edge `⟨0, m - 1⟩` remains, after the insertion on `L_m`. -/
theorem central_L (e : Bool) (hm : 12 ≤ m) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ m) :
    GamL m x y + (eval (grp m) (baseF (res m)) (m - y) (m - x) + chP m e (m - y) (m - x)) =
      -2 * zsum m x y - (if e then exI m x y - 2 * pr 0 (m - 1) x y else 0) := by
  obtain ⟨h1, h2⟩ := grp_res (by omega : 11 ≤ m)
  have hz : zsum m x y = zsum (4 * grp m + 9) x y +
      eval (grp m) (cat (fun t => [(1, 0, hi (10 + t))]) (res m + 2)) x y := by
    have := zsum_part (x := x) (y := y) (4 * grp m + 9) (by omega) (res m + 2)
    rw [show 4 * (grp m : ℤ) + 9 + ((res m + 2 : ℕ) : ℤ) = m by push_cast; omega] at this
    rw [this, eval_cat]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    simp only [eval_cons, eval_nil, val_zero, val_hi]
    rw [show 4 * (grp m : ℤ) + 9 + 1 + t = 4 * grp m + (10 + t) by ring]; ring
  have hz2 : ∀ (n : ℤ) (r : ℕ), eval n (cat (fun t => [(2, 0, hi (10 + t))]) r) x y =
      2 * eval n (cat (fun t => [(1, 0, hi (10 + t))]) r) x y := fun n r => by
    rw [eval_cat, eval_cat, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [eval_cons, eval_nil]; ring
  by_cases h : m < 15
  · have hg : grp m = 0 := by unfold grp; omega
    obtain ⟨r, hr, hr3⟩ : ∃ r, res m = r + 1 ∧ r < 3 := ⟨res m - 1, by omega, by omega⟩
    have hcls : cls m = r := by unfold cls; rw [ite_eq_left h]; omega
    have h3 := eval_zero_eq_zero (smallF_ok e r hr3) hx (by omega : 0 ≤ y) (by omega) (by omega)
    rw [hg, hr] at hz h1
    rw [GamL, chP, hg, hr, hcls]
    have hm' : 4 * (0 : ℤ) + (11 + ((r + 1 : ℕ) : ℤ)) = m := by push_cast at h1 ⊢; omega
    have hco : ∀ (n : ℤ) (j : ℕ), j < 3 → eval n (chg (rhoTab e r j)) (m - y) (m - x) =
        eval 0 (chg (rhoTab e r j)) (m - y) (m - x) := fun n j hj =>
      eval_of_allCo ((by decide : ∀ e : Bool, ∀ r < 3, ∀ j < 3, allCo (chg (rhoTab e r j)) = true)
        e r hr3 j hj) _ _
    rw [hco _ 0 (by norm_num), hco _ 1 (by norm_num), hco _ 2 (by norm_num), hz]
    rw [smallF, eval_append, eval_append, eval_append, eval_refl, hz2,
      eval_remF (m := m) e (by omega) (by simp; omega), hm', eval_append] at h3
    simp only [cat, List.nil_append, eval_append, Nat.add_sub_cancel] at h3 ⊢
    norm_num at h3 ⊢
    linarith
  · obtain ⟨n, hn⟩ : ∃ n, grp m = n + 1 := ⟨grp m - 1, by unfold grp; omega⟩
    obtain ⟨q, hq⟩ : ∃ q, res m = q := ⟨_, rfl⟩
    rw [hq] at h2 h1 hz
    rw [hn] at h1 hz
    have hcls : cls m = 3 + q := by unfold cls; rw [ite_eq_right h]; push_cast at h1; omega
    have h3 := eval_eq_zero_of_le (n := n) (largeF_ok e q h2) hx (by omega : 0 ≤ y)
      (by push_cast at h1; omega) (by push_cast at h1; omega)
    have hm' : 4 * (n : ℤ) + (15 + (q : ℤ)) = m := by push_cast at h1 ⊢; omega
    have hgr : ∀ j : ℕ, j < 3 → eval (gr (m - j)) (chg (rhoTab e (3 + q) j)) (m - y) (m - x) =
        eval n (if j < q then shift (chg (rhoTab e (3 + q) j)) else chg (rhoTab e (3 + q) j))
          (m - y) (m - x) := fun j hj => by
      split_ifs with h4
      · rw [eval_shift]; congr 1; unfold gr; omega
      · congr 1; unfold gr; omega
    have g0 := hgr 0 (by norm_num); have g1 := hgr 1 (by norm_num); have g2 := hgr 2 (by norm_num)
    rw [Nat.cast_zero, sub_zero] at g0
    rw [Nat.cast_one] at g1
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl] at g2
    rw [GamL, chP, hq, hcls, hn, g0, g1, g2, hz,
      show decide (((n + 1 : ℕ) : ℤ) = 0) = false from decide_eq_false (by omega)]
    rw [largeF, eval_append, eval_append, eval_refl,
      eval_remF (m := m) e (by omega) (by rw [beq_iff_eq]; omega), hm', eval_append, eval_shift, eval_shift,
      eval_append, hz2] at h3
    rw [Nat.cast_add, Nat.cast_one]
    simp only [cat, List.nil_append, eval_append] at h3 ⊢
    linarith

end Eppdc.Large
