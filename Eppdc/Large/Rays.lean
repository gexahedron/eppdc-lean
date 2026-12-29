module

public import Eppdc.Large.Sym
public import Eppdc.Large.Assemble

/-!
# Rays on the integers and the heads `λ_i`

* `ra k n`, `rb k n`: the reversed finite rays `(𝖺_k^h)⁻¹`, `(𝖻_k^h)⁻¹` with `h = n + 1`.
* `RA k`, `RB k`: the inventories of the infinite rays `𝖺_k`, `𝖻_k`, as indicator functions.
* `ray_reference`: Lemma `A1:reference` for the parts with length at least three.
* `lam i`: the heads `λ_i`; `isHead_lam`, `mem_lam`: Lemma `A1:headlemma`.
* `pc_lamT`, …, `pc_lamW`: Lemma `A1:delta`.
-/

@[expose] public section

namespace Eppdc.Large

open Finset

/-- The reversed finite ray `(𝖺_k^h)⁻¹` with `h = n + 1`. -/
def ra (k : ℤ) : ℕ → List ℤ
  | 0 => [k - 2, k + 2, k - 3, k]
  | n + 1 => (k - 2 * ((n : ℤ) + 2)) :: (k + 2 * ((n : ℤ) + 2) - 1) ::
      (k - 2 * ((n : ℤ) + 2) - 1) :: (k + 2 * ((n : ℤ) + 2)) :: ra k n

/-- The reversed finite ray `(𝖻_k^h)⁻¹` with `h = n + 1`. -/
def rb (k : ℤ) : ℕ → List ℤ
  | 0 => [k + 2, k - 2, k + 3, k]
  | n + 1 => (k + 2 * ((n : ℤ) + 2)) :: (k - 2 * ((n : ℤ) + 2) + 1) ::
      (k + 2 * ((n : ℤ) + 2) + 1) :: (k - 2 * ((n : ℤ) + 2)) :: rb k n

/-- The distance between the centre of a ray `𝖺_k` and the smaller letter of its pair of length `L`. -/
def ca (L : ℤ) : ℤ :=
  if L = 3 then 3 else if L = 4 then 2 else if L % 4 = 2 then (L - 2) / 2
    else if L % 4 = 0 then (L + 2) / 2 else (L + 1) / 2

/-- The inventory of the infinite ray `𝖺_k` at a pair `x < y`. -/
def RA (k x y : ℤ) : ℤ := if 3 ≤ y - x ∧ k = x + ca (y - x) then 1 else 0

/-- The inventory of the infinite ray `𝖻_k` at a pair `x < y`. -/
def RB (k x y : ℤ) : ℤ := if 3 ≤ y - x ∧ k = y - ca (y - x) then 1 else 0

variable {k x y u : ℤ} {n : ℕ}

theorem ra_eq (k : ℤ) (n : ℕ) : ∃ q, ra k n = (k - 2 * ((n : ℤ) + 1)) :: q := by
  cases n with
  | zero => exact ⟨_, rfl⟩
  | succ n => refine ⟨_, by rw [ra]; congr 1⟩

theorem rb_eq (k : ℤ) (n : ℕ) : ∃ q, rb k n = (k + 2 * ((n : ℤ) + 1)) :: q := by
  cases n with
  | zero => exact ⟨_, rfl⟩
  | succ n => refine ⟨_, by rw [rb]; congr 1⟩

theorem pr_len {a b c L : ℤ} (h : x < y) (ha : a = k - c) (hb : b = a + L) (hc : ca L = c)
    (hL : 0 < L) : pr a b x y = if y - x = L ∧ k = x + ca (y - x) then 1 else 0 := by
  unfold pr; congr 1; apply propext
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have : y - x = L := by omega
      rw [this, hc]; omega
    · omega
  · rintro ⟨h1, h2⟩
    rw [h1, hc] at h2
    left; omega

theorem pc_ra (h : x < y) (n : ℕ) : pc (ra k n) x y =
    if 3 ≤ y - x ∧ y - x ≤ 4 * n + 5 ∧ k = x + ca (y - x) then 1 else 0 := by
  induction n with
  | zero =>
    rw [ra, pc_cons_cons, pc_cons_cons, pc_cons_cons, pc_singleton,
      pr_len (k := k) (c := 2) (L := 4) h (by ring) (by ring) rfl (by norm_num),
      pr_symm, pr_len (k := k) (c := 3) (L := 5) h (by ring) (by ring) rfl (by norm_num),
      pr_len (k := k) (c := 3) (L := 3) h (by ring) (by ring) rfl (by norm_num)]
    by_cases hP : k = x + ca (y - x)
    · simp only [← hP, and_true]; push_cast; split_ifs <;> omega
    · simp only [hP, and_false, ite_false, add_zero]
  | succ n ih =>
    obtain ⟨q, hq⟩ := ra_eq k n
    have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    rw [ra, hq, pc_cons_cons, pc_cons_cons, pc_cons_cons, pc_cons_cons, ← hq, ih,
      pr_len (k := k) (c := 2 * ((n : ℤ) + 2)) (L := 4 * n + 7) h (by ring) (by ring)
        (by unfold ca; split_ifs <;> omega) (by omega),
      pr_symm, pr_len (k := k) (c := 2 * ((n : ℤ) + 2) + 1) (L := 4 * n + 8) h (by ring) (by ring)
        (by unfold ca; split_ifs <;> omega) (by omega),
      pr_len (k := k) (c := 2 * ((n : ℤ) + 2) + 1) (L := 4 * n + 9) h (by ring) (by ring)
        (by unfold ca; split_ifs <;> omega) (by omega),
      pr_symm, pr_len (k := k) (c := 2 * ((n : ℤ) + 1)) (L := 4 * n + 6) h (by ring) (by ring)
        (by unfold ca; split_ifs <;> omega) (by omega)]
    by_cases hP : k = x + ca (y - x)
    · simp only [← hP, and_true]; push_cast; split_ifs <;> omega
    · simp only [hP, and_false, ite_false, add_zero]

theorem pc_rb (h : x < y) (n : ℕ) : pc (rb k n) x y =
    if 3 ≤ y - x ∧ y - x ≤ 4 * n + 5 ∧ k = y - ca (y - x) then 1 else 0 := by
  have h1 : ∀ n, rb k n = (ra (0 - k) n).map (0 - ·) := by
    intro n
    induction n with
    | zero => simp [ra, rb]; refine ⟨?_, ?_, ?_⟩ <;> ring
    | succ n ih =>
      simp only [ra, rb, List.map_cons, ih, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  rw [h1, pc_reflect, pc_swap, pc_ra (by omega)]
  congr 1; apply propext
  rw [show 0 - x - (0 - y) = y - x by ring]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩

theorem ca_bounds {L : ℤ} (_ : 3 ≤ L) : L - 2 ≤ 2 * ca L ∧ 2 * ca L ≤ L + 3 := by
  unfold ca; split_ifs <;> omega

/-- On pairs of non-negative letters the infinite ray agrees with a sufficiently long finite one. -/
theorem RA_eq (hx : 0 ≤ x) (h : x < y) (hn : 2 * k ≤ 4 * n + 3) : RA k x y = pc (ra k n) x y := by
  rw [pc_ra h, RA]
  congr 1; apply propext
  constructor
  · rintro ⟨h1, h2⟩
    have := ca_bounds h1
    exact ⟨h1, by omega, h2⟩
  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩

theorem RB_eq (hx : 0 ≤ x) (h : x < y) (hn : 2 * k ≤ 4 * n + 2) : RB k x y = pc (rb k n) x y := by
  rw [pc_rb h, RB]
  congr 1; apply propext
  constructor
  · rintro ⟨h1, h2⟩
    have := ca_bounds h1
    exact ⟨h1, by omega, h2⟩
  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩

theorem mem_ra : u ∈ ra k n ↔
    u = k ∨ (k + 2 ≤ u ∧ u ≤ k + 2 * n + 2) ∨ (k - 2 * n - 3 ≤ u ∧ u ≤ k - 2) := by
  induction n with
  | zero => simp only [ra, List.mem_cons, List.not_mem_nil, or_false]; push_cast; omega
  | succ n ih => rw [ra]; simp only [List.mem_cons, ih]; push_cast; omega

theorem mem_rb : u ∈ rb k n ↔
    u = k ∨ (k + 2 ≤ u ∧ u ≤ k + 2 * n + 3) ∨ (k - 2 * n - 2 ≤ u ∧ u ≤ k - 2) := by
  induction n with
  | zero => simp only [rb, List.mem_cons, List.not_mem_nil, or_false]; push_cast; omega
  | succ n ih => rw [rb]; simp only [List.mem_cons, ih]; push_cast; omega

theorem nodup_ra (k : ℤ) (n : ℕ) : (ra k n).Nodup := by
  induction n with
  | zero => simp [ra]; omega
  | succ n ih =>
    rw [ra]
    simp only [List.nodup_cons, List.mem_cons, mem_ra, ih, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem nodup_rb (k : ℤ) (n : ℕ) : (rb k n).Nodup := by
  induction n with
  | zero => simp [rb]; omega
  | succ n ih =>
    rw [rb]
    simp only [List.nodup_cons, List.mem_cons, mem_rb, ih, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem getLast?_ra (k : ℤ) (n : ℕ) : (ra k n).getLast? = some k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨q, hq⟩ := ra_eq k n
    rw [ra, hq]; rw [hq] at ih; simpa using ih

theorem getLast?_rb (k : ℤ) (n : ℕ) : (rb k n).getLast? = some k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨q, hq⟩ := rb_eq k n
    rw [rb, hq]; rw [hq] at ih; simpa using ih

/-! ### The reference system -/

/-- The inventory of the ray `𝗋_i`: `𝖺_k` for `i = 2k` and `𝖻_k` for `i = 2k + 1`. -/
def rayI (i x y : ℤ) : ℤ := if i % 2 = 0 then RA (i / 2) x y else RB (i / 2) x y

theorem sum_rayI {m : ℤ} (hx : 0 ≤ x) :
    ∑ i ∈ Icc 0 m, rayI i x y =
      if 3 ≤ y - x then
        (if 2 * (x + ca (y - x)) ≤ m then 1 else 0) + (if 2 * (y - ca (y - x)) + 1 ≤ m then 1 else 0)
      else 0 := by
  have e := sum_Icc_parity (fun i => rayI i x y) 0 m
  rw [mul_zero] at e
  rw [e]
  have r0 : ∀ k : ℤ, rayI (2 * k) x y = if k = x + ca (y - x) then (if 3 ≤ y - x then 1 else 0) else 0 := by
    intro k
    have h1 : 2 * k % 2 = 0 := by omega
    rw [rayI, ite_eq_left h1, RA, show 2 * k / 2 = k by omega, ← ite_and]
    congr 1; exact propext and_comm
  have r1 : ∀ k : ℤ, rayI (2 * k + 1) x y =
      if k = y - ca (y - x) then (if 3 ≤ y - x then 1 else 0) else 0 := by
    intro k
    have h1 : ¬ (2 * k + 1) % 2 = 0 := by omega
    rw [rayI, ite_eq_right h1, RB, show (2 * k + 1) / 2 = k by omega, ← ite_and]
    congr 1; exact propext and_comm
  simp only [r0, r1]
  rw [sum_ite_eq', sum_ite_eq']
  simp only [mem_Icc]
  by_cases h3 : 3 ≤ y - x
  · have := ca_bounds h3
    simp only [ite_eq_left h3]
    generalize ca (y - x) = c at *
    split_ifs <;> omega
  · simp only [ite_eq_right h3]; simp

/-- **Lemma `A1:reference`** (pairs of length at least three): the rays `𝗋_0, …, 𝗋_m` and their
reflections contain every pair of length at least three exactly twice, and no other pair. -/
theorem ray_reference {m : ℤ} (hx : 0 ≤ x) (_ : x < y) (hy : y ≤ m) :
    ∑ i ∈ Icc 0 m, rayI i x y + ∑ i ∈ Icc 0 m, rayI i (m - y) (m - x) =
      if 3 ≤ y - x then 2 else 0 := by
  rw [sum_rayI hx, sum_rayI (by omega), show m - x - (m - y) = y - x by ring]
  split_ifs <;> omega

/-- The tails with the centres `0, …, m` contain every pair of length one or two exactly twice. -/
theorem tail_reference {m : ℤ} (hx : 0 ≤ x) (_ : x < y) (hy : y ≤ m) :
    ∑ k ∈ Icc 0 m, tlInv (fun _ => false) k x y = if 3 ≤ y - x then 0 else 2 := by
  have r : ∀ k : ℤ, tlInv (fun _ => false) k x y =
      (if k = y then (if y = x + 1 then 1 else 0) else 0) +
        (if k = x then (if y = x + 1 then 1 else 0) else 0) +
        (if k = x + 1 then (if y = x + 2 then 2 else 0) else 0) := by
    intro k
    unfold tlInv pr
    simp only [Bool.false_eq_true, ite_false]
    split_ifs <;> omega
  simp only [r]
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq']
  simp only [mem_Icc]
  split_ifs <;> omega

end Eppdc.Large
