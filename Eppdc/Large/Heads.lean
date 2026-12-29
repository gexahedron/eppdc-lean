module

public import Eppdc.Large.Rays

/-!
# The heads `λ_i`

* `lam i`: the word `λ_i` of the paper, for `i ≥ 10`.
* `mem_lam`, `isHead_lam`: Lemma `A1:headlemma`.
* `pc_lamT`, `pc_lamU`, `pc_lamV`, `pc_lamW`: Lemma `A1:delta`.
-/

@[expose] public section

namespace Eppdc.Large

set_option linter.unusedSimpArgs false

open Finset

/-- The letters `X, P, …, W` of the group of `H = 4n + 12`, and small numbers as fixed letters. -/
abbrev Sy.X : Let := hi 7
@[inherit_doc Sy.X] abbrev Sy.P : Let := hi 8
@[inherit_doc Sy.X] abbrev Sy.Q : Let := hi 9
@[inherit_doc Sy.X] abbrev Sy.R : Let := hi 10
@[inherit_doc Sy.X] abbrev Sy.S : Let := hi 11
@[inherit_doc Sy.X] abbrev Sy.T : Let := hi 12
@[inherit_doc Sy.X] abbrev Sy.U : Let := hi 13
@[inherit_doc Sy.X] abbrev Sy.V : Let := hi 14
@[inherit_doc Sy.X] abbrev Sy.W : Let := hi 15

instance (k : ℕ) : OfNat Let k := ⟨⟨false, Int.ofNat k⟩⟩

@[simp] theorem val_two (n : ℤ) : (2 : Let).val n = 2 := rfl
@[simp] theorem val_three (n : ℤ) : (3 : Let).val n = 3 := rfl
@[simp] theorem val_four (n : ℤ) : (4 : Let).val n = 4 := rfl
@[simp] theorem val_five (n : ℤ) : (5 : Let).val n = 5 := rfl
@[simp] theorem val_six (n : ℤ) : (6 : Let).val n = 6 := rfl
@[simp] theorem val_seven (n : ℤ) : (7 : Let).val n = 7 := rfl
@[simp] theorem val_eight (n : ℤ) : (8 : Let).val n = 8 := rfl
@[simp] theorem val_nine (n : ℤ) : (9 : Let).val n = 9 := rfl
@[simp] theorem val_zero (n : ℤ) : (0 : Let).val n = 0 := rfl
@[simp] theorem val_one (n : ℤ) : (1 : Let).val n = 1 := rfl

open Sy

/-- The head `λ_T` of the group of `H = 4n + 12`. -/
def lamT (n : ℕ) : List ℤ := [T, 0, S, 1, Q, 2, R].map (Let.val n) ++ ra (2 * n + 6) n
/-- The head `λ_U` of the group of `H = 4n + 12`. -/
def lamU (n : ℕ) : List ℤ := [U, 0, T, 1, R, 3, S, 2].map (Let.val n) ++ rb (2 * n + 6) n
/-- The head `λ_V` of the group of `H = 4n + 12`. -/
def lamV (n : ℕ) : List ℤ := [V, 1, T, 2, U, 3, R, 0, S].map (Let.val n) ++ ra (2 * n + 7) n
/-- The head `λ_W` of the group of `H = 4n + 12`. -/
def lamW (n : ℕ) : List ℤ := [W, 1, U, 0, V, 2].map (Let.val n) ++ rb (2 * n + 7) (n + 1)

/-- The word `λ_i` (equations `A1:tenlast` and `A1:heads`). -/
def lam (i : ℤ) : List ℤ :=
  if i = 10 then [10, 1, 8, 2, 9, 3, 7, 0, 5]
  else if i = 11 then [11, 1, 9, 0, 10, 2, 7, 3, 8, 5]
  else if i % 4 = 0 then lamT ((i - 12) / 4).toNat
  else if i % 4 = 1 then lamU ((i - 12) / 4).toNat
  else if i % 4 = 2 then lamV ((i - 12) / 4).toNat
  else lamW ((i - 12) / 4).toNat

theorem lam_T (n : ℕ) : lam (4 * n + 12) = lamT n := by
  rw [lam, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1; omega
theorem lam_U (n : ℕ) : lam (4 * n + 13) = lamU n := by
  rw [lam, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  congr 1; omega
theorem lam_V (n : ℕ) : lam (4 * n + 14) = lamV n := by
  rw [lam, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1; omega
theorem lam_W (n : ℕ) : lam (4 * n + 15) = lamW n := by
  rw [lam, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1; omega

/-- Every index `i ≥ 10` is `10`, `11` or the start of a letter `T, U, V, W` of a group. -/
theorem lam_cases {p : ℤ → Prop} (h10 : p 10) (h11 : p 11) (hT : ∀ n : ℕ, p (4 * n + 12))
    (hU : ∀ n : ℕ, p (4 * n + 13)) (hV : ∀ n : ℕ, p (4 * n + 14)) (hW : ∀ n : ℕ, p (4 * n + 15))
    (i : ℤ) (hi : 10 ≤ i) : p i := by
  by_cases h1 : i = 10
  · rwa [h1]
  by_cases h2 : i = 11
  · rwa [h2]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = (i - 12) / 4 := ⟨((i - 12) / 4).toNat, by omega⟩
  rcases (by omega : i = 4 * n + 12 ∨ i = 4 * n + 13 ∨ i = 4 * n + 14 ∨ i = 4 * n + 15) with
    h | h | h | h <;> rw [h]
  exacts [hT n, hU n, hV n, hW n]

theorem isHead_of {i k : ℤ} {w : List ℤ} (h1 : w.head? = some i) (h2 : w.getLast? = some k)
    (h3 : w.Nodup) (h4 : ∀ u, u ∈ w ↔ (0 ≤ u ∧ u ≤ i) ∧ u ≠ k - 1 ∧ u ≠ k + 1) (h5 : 1 ≤ k)
    (h6 : k + 1 < i) : IsHead i k w := by
  refine ⟨h1, h2, h3, fun u hu => ?_, fun h => ((h4 _).1 h).2.1 rfl, fun h => ((h4 _).1 h).2.2 rfl,
    by omega, h6⟩
  cases w with
  | nil => simp at hu
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have h7 := (h4 u).1 (List.mem_cons_of_mem _ hu)
    have h8 : u ≠ a := by rintro rfl; exact (List.nodup_cons.1 h3).1 hu
    omega

theorem mem_lamT (n : ℕ) (u : ℤ) : u ∈ lamT n ↔
    (0 ≤ u ∧ u ≤ 4 * n + 12) ∧ u ≠ 2 * n + 6 - 1 ∧ u ≠ 2 * n + 6 + 1 := by
  unfold lamT
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, mem_ra,
    val_hi, val_zero, val_one, val_two, val_three]
  omega

theorem mem_lamU (n : ℕ) (u : ℤ) : u ∈ lamU n ↔
    (0 ≤ u ∧ u ≤ 4 * n + 13) ∧ u ≠ 2 * n + 6 - 1 ∧ u ≠ 2 * n + 6 + 1 := by
  unfold lamU
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, mem_rb,
    val_hi, val_zero, val_one, val_two, val_three]
  omega

theorem mem_lamV (n : ℕ) (u : ℤ) : u ∈ lamV n ↔
    (0 ≤ u ∧ u ≤ 4 * n + 14) ∧ u ≠ 2 * n + 7 - 1 ∧ u ≠ 2 * n + 7 + 1 := by
  unfold lamV
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, mem_ra,
    val_hi, val_zero, val_one, val_two, val_three]
  omega

theorem mem_lamW (n : ℕ) (u : ℤ) : u ∈ lamW n ↔
    (0 ≤ u ∧ u ≤ 4 * n + 15) ∧ u ≠ 2 * n + 7 - 1 ∧ u ≠ 2 * n + 7 + 1 := by
  unfold lamW
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, mem_rb,
    val_hi, val_zero, val_one, val_two, val_three]
  push_cast
  omega

theorem isHead_lamT (n : ℕ) : IsHead (4 * n + 12) (2 * n + 6) (lamT n) := by
  refine isHead_of rfl ?_ ?_ (mem_lamT n) (by omega) (by omega)
  · unfold lamT
    rw [List.getLast?_append_of_ne_nil _ (by obtain ⟨q, h⟩ := ra_eq (2 * n + 6) n; simp [h]),
      getLast?_ra]
  · unfold lamT
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, mem_ra, val_hi, val_zero, val_one, val_two, val_three, nodup_ra, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem isHead_lamU (n : ℕ) : IsHead (4 * n + 13) (2 * n + 6) (lamU n) := by
  refine isHead_of rfl ?_ ?_ (mem_lamU n) (by omega) (by omega)
  · unfold lamU
    rw [List.getLast?_append_of_ne_nil _ (by obtain ⟨q, h⟩ := rb_eq (2 * n + 6) n; simp [h]),
      getLast?_rb]
  · unfold lamU
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, mem_rb, val_hi, val_zero, val_one, val_two, val_three, nodup_rb, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem isHead_lamV (n : ℕ) : IsHead (4 * n + 14) (2 * n + 7) (lamV n) := by
  refine isHead_of rfl ?_ ?_ (mem_lamV n) (by omega) (by omega)
  · unfold lamV
    rw [List.getLast?_append_of_ne_nil _ (by obtain ⟨q, h⟩ := ra_eq (2 * n + 7) n; simp [h]),
      getLast?_ra]
  · unfold lamV
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, mem_ra, val_hi, val_zero, val_one, val_two, val_three, nodup_ra, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem isHead_lamW (n : ℕ) : IsHead (4 * n + 15) (2 * n + 7) (lamW n) := by
  refine isHead_of rfl ?_ ?_ (mem_lamW n) (by omega) (by omega)
  · unfold lamW
    rw [List.getLast?_append_of_ne_nil _
      (by obtain ⟨q, h⟩ := rb_eq (2 * n + 7) (n + 1); simp [h]), getLast?_rb]
  · unfold lamW
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, mem_rb, val_hi, val_zero, val_one, val_two, val_three, nodup_rb, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Lemma `A1:headlemma`:** the letters of `λ_i` are the elements of `{0, …, i}` other than the two
neighbours of the centre `k = ⌊i/2⌋`. -/
theorem mem_lam {i : ℤ} (hi : 10 ≤ i) (u : ℤ) :
    u ∈ lam i ↔ (0 ≤ u ∧ u ≤ i) ∧ u ≠ i / 2 - 1 ∧ u ≠ i / 2 + 1 := by
  revert u
  refine lam_cases (p := fun i => ∀ u, u ∈ lam i ↔ (0 ≤ u ∧ u ≤ i) ∧ u ≠ i / 2 - 1 ∧ u ≠ i / 2 + 1)
    ?_ ?_ (fun n => ?_) (fun n => ?_) (fun n => ?_) (fun n => ?_) i hi <;> intro u
  · have : lam 10 = [10, 1, 8, 2, 9, 3, 7, 0, 5] := rfl
    rw [this]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · have : lam 11 = [11, 1, 9, 0, 10, 2, 7, 3, 8, 5] := rfl
    rw [this]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · rw [lam_T, mem_lamT]; omega
  · rw [lam_U, mem_lamU]; omega
  · rw [lam_V, mem_lamV]; omega
  · rw [lam_W, mem_lamW]; omega

/-- **Lemma `A1:headlemma`:** `λ_i` is a head at `i⁻` with the centre `⌊i/2⌋`. -/
theorem isHead_lam {i : ℤ} (hi : 10 ≤ i) : IsHead i (i / 2) (lam i) := by
  refine lam_cases (p := fun i => IsHead i (i / 2) (lam i)) ?_ ?_ (fun n => ?_) (fun n => ?_)
    (fun n => ?_) (fun n => ?_) i hi
  · exact isHead_of rfl rfl (by decide) (mem_lam le_rfl) (by norm_num) (by norm_num)
  · exact isHead_of rfl rfl (by decide) (mem_lam (by norm_num)) (by norm_num) (by norm_num)
  · rw [lam_T, show (4 * (n : ℤ) + 12) / 2 = 2 * n + 6 by omega]; exact isHead_lamT n
  · rw [lam_U, show (4 * (n : ℤ) + 13) / 2 = 2 * n + 6 by omega]; exact isHead_lamU n
  · rw [lam_V, show (4 * (n : ℤ) + 14) / 2 = 2 * n + 7 by omega]; exact isHead_lamV n
  · rw [lam_W, show (4 * (n : ℤ) + 15) / 2 = 2 * n + 7 by omega]; exact isHead_lamW n

/-! ### The differences `Δ_i` -/

/-- The block of `(𝖺_k^h)⁻¹` with the displacements `±2j, …`, for `k = 2n + κ` and `j = n + d`. -/
def stepA (κ d : ℤ) : List Let :=
  [co (κ - 2 * d), hi (κ + 2 * d - 1), co (κ - 2 * d - 1), hi (κ + 2 * d)]
/-- The block of `(𝖻_k^h)⁻¹` with the displacements `±2j, …`, for `k = 2n + κ` and `j = n + d`. -/
def stepB (κ d : ℤ) : List Let :=
  [hi (κ + 2 * d), co (κ - 2 * d + 1), hi (κ + 2 * d + 1), co (κ - 2 * d)]

theorem ra_step (κ : ℤ) (n c : ℕ) : ra (2 * n + κ) (n + c + 1) =
    (stepA κ (c + 2)).map (Let.val n) ++ ra (2 * n + κ) (n + c) := by
  rw [ra, stepA]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, val_co, val_hi,
    List.cons.injEq, and_true]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem rb_step (κ : ℤ) (n c : ℕ) : rb (2 * n + κ) (n + c + 1) =
    (stepB κ (c + 2)).map (Let.val n) ++ rb (2 * n + κ) (n + c) := by
  rw [rb, stepB]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, val_co, val_hi,
    List.cons.injEq, and_true]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem pc_join {l q r : List ℤ} {c : ℤ} (h : r = c :: q) (x y : ℤ) :
    pc (l ++ r) x y = pc (l ++ [c]) x y + pc r x y := by rw [h, pc_append_cons]

/-- `Δ_T` as a formal sum: the pairs of `λ_T` before its ray part minus the pairs of the ray after
the part that belongs to `λ_T`. -/
def dT : FS := inv [T, 0, S, 1, Q, 2, R, 4] ++
  smul (-1) (inv (stepA 6 4 ++ stepA 6 3 ++ stepA 6 2 ++ [4]))
/-- `Δ_U` as a formal sum. -/
def dU : FS := inv [U, 0, T, 1, R, 3, S, 2, P] ++
  smul (-1) (inv (stepB 6 4 ++ stepB 6 3 ++ stepB 6 2 ++ [P]))
/-- `Δ_V` as a formal sum. -/
def dV : FS := inv [V, 1, T, 2, U, 3, R, 0, S, 5] ++
  smul (-1) (inv (stepA 7 4 ++ stepA 7 3 ++ stepA 7 2 ++ [5]))
/-- `Δ_W` as a formal sum. -/
def dW : FS := inv [W, 1, U, 0, V, 2, S] ++ smul (-1) (inv (stepB 7 4 ++ stepB 7 3 ++ [S]))

variable {x y : ℤ}

/-- **Lemma `A1:delta`** for `T`. -/
theorem pc_lamT (n : ℕ) (hx : 0 ≤ x) (h : x < y) :
    pc (lamT n) x y = RA (2 * n + 6) x y + eval n dT x y := by
  obtain ⟨q, hq⟩ := ra_eq (2 * n + 6) n
  rw [show 2 * (n : ℤ) + 6 - 2 * (n + 1) = (4 : Let).val n by simp; ring] at hq
  rw [RA_eq hx h (n := n + 3) (by push_cast; omega), ra_step 6 n 2, ra_step 6 n 1, ra_step 6 n 0,
    ← List.append_assoc, ← List.append_assoc, ← List.map_append, ← List.map_append]
  rw [add_zero, lamT, pc_join hq, pc_join hq]
  unfold dT
  rw [eval_append, eval_smul, eval_inv, eval_inv]
  simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  norm_num
  ring

/-- **Lemma `A1:delta`** for `U`. -/
theorem pc_lamU (n : ℕ) (hx : 0 ≤ x) (h : x < y) :
    pc (lamU n) x y = RB (2 * n + 6) x y + eval n dU x y := by
  obtain ⟨q, hq⟩ := rb_eq (2 * n + 6) n
  rw [show 2 * (n : ℤ) + 6 + 2 * (n + 1) = P.val n by simp; ring] at hq
  rw [RB_eq hx h (n := n + 3) (by push_cast; omega), rb_step 6 n 2, rb_step 6 n 1, rb_step 6 n 0,
    ← List.append_assoc, ← List.append_assoc, ← List.map_append, ← List.map_append]
  rw [add_zero, lamU, pc_join hq, pc_join hq]
  unfold dU
  rw [eval_append, eval_smul, eval_inv, eval_inv]
  simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  norm_num
  ring

/-- **Lemma `A1:delta`** for `V`. -/
theorem pc_lamV (n : ℕ) (hx : 0 ≤ x) (h : x < y) :
    pc (lamV n) x y = RA (2 * n + 7) x y + eval n dV x y := by
  obtain ⟨q, hq⟩ := ra_eq (2 * n + 7) n
  rw [show 2 * (n : ℤ) + 7 - 2 * (n + 1) = (5 : Let).val n by simp; ring] at hq
  rw [RA_eq hx h (n := n + 3) (by push_cast; omega), ra_step 7 n 2, ra_step 7 n 1, ra_step 7 n 0,
    ← List.append_assoc, ← List.append_assoc, ← List.map_append, ← List.map_append]
  rw [add_zero, lamV, pc_join hq, pc_join hq]
  unfold dV
  rw [eval_append, eval_smul, eval_inv, eval_inv]
  simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  norm_num
  ring

/-- **Lemma `A1:delta`** for `W`. -/
theorem pc_lamW (n : ℕ) (hx : 0 ≤ x) (h : x < y) :
    pc (lamW n) x y = RB (2 * n + 7) x y + eval n dW x y := by
  obtain ⟨q, hq⟩ := rb_eq (2 * n + 7) (n + 1)
  rw [show 2 * (n : ℤ) + 7 + 2 * (((n + 1 : ℕ) : ℤ) + 1) = S.val n by simp; ring] at hq
  rw [RB_eq hx h (n := n + 3) (by push_cast; omega), rb_step 7 n 2, rb_step 7 n 1,
    ← List.append_assoc, ← List.map_append]
  rw [lamW, pc_join hq, pc_join hq]
  unfold dW
  rw [eval_append, eval_smul, eval_inv, eval_inv]
  simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  norm_num
  ring

end Eppdc.Large
