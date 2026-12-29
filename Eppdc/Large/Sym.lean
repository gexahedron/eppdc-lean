module

public import Eppdc.Large.Inv

/-!
# Formal sums of pairs with symbolic letters

The letters of the tables are either fixed small numbers or have a fixed distance from a number `4n`
that depends on the group.  `Let` is the type of such symbolic letters and `Let.val n` their value.
A formal sum is a list of terms `(c, a, b)`, which stands for `c ⟨a, b⟩`.  The identities between
inventories that the paper verifies "by counting the pairs" are verified here by the function `vanish`,
which collects the coefficients of a formal sum; pairs with a letter outside the range `[0, m]` are
ignored.

* `eval n F x y`: the value of a formal sum.
* `inv w`: the inventory of a symbolic word, `eval_inv`.
* `eval_eq_zero`: soundness of `vanish`.
* `refl h F`: the reflection `i ↦ m - i` with `m = 4n + h`.
-/

@[expose] public section

namespace Eppdc.Large

/-- A symbolic letter: `⟨false, c⟩` is the number `c`, and `⟨true, c⟩` is the number `4n + c`. -/
structure Let where
  /-- whether `4n` is added -/
  up : Bool
  /-- the fixed part -/
  off : ℤ

namespace Let

/-- The value of a symbolic letter. -/
def val (n : ℤ) (a : Let) : ℤ := if a.up then 4 * n + a.off else a.off

/-- Equality test for symbolic letters. -/
def eqb (a b : Let) : Bool := (a.up == b.up) && decide (a.off = b.off)

theorem eq_of_eqb {a b : Let} (h : a.eqb b = true) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [eqb, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rw [h.1, h.2]

theorem eqb_iff {a b : Let} : a.eqb b = true ↔ a = b :=
  ⟨eq_of_eqb, by rintro rfl; simp [eqb]⟩

instance : DecidableEq Let := fun a b => decidable_of_iff (a.eqb b = true) eqb_iff

end Let

/-- The fixed letter `c`. -/
abbrev co (c : ℤ) : Let := ⟨false, c⟩

/-- The letter `4n + c`. -/
abbrev hi (c : ℤ) : Let := ⟨true, c⟩

@[simp] theorem val_co (n c : ℤ) : (co c).val n = c := rfl
@[simp] theorem val_hi (n c : ℤ) : (hi c).val n = 4 * n + c := rfl

/-- A formal sum of pairs of symbolic letters. -/
abbrev FS := List (ℤ × Let × Let)

variable {n h x y : ℤ} {F G : FS}

/-- The value of a formal sum. -/
def eval (n : ℤ) : FS → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | t :: F, x, y => t.1 * pr (t.2.1.val n) (t.2.2.val n) x y + eval n F x y

@[simp] theorem eval_nil : eval n [] x y = 0 := rfl
@[simp] theorem eval_cons (t : ℤ × Let × Let) :
    eval n (t :: F) x y = t.1 * pr (t.2.1.val n) (t.2.2.val n) x y + eval n F x y := rfl

@[simp] theorem eval_append : eval n (F ++ G) x y = eval n F x y + eval n G x y := by
  induction F with
  | nil => simp
  | cons t F ih => rw [List.cons_append, eval_cons, eval_cons, ih, add_assoc]

/-- A multiple of a formal sum. -/
def smul (c : ℤ) (F : FS) : FS := F.map fun t => (c * t.1, t.2)

@[simp] theorem eval_smul (c : ℤ) : eval n (smul c F) x y = c * eval n F x y := by
  induction F with
  | nil => simp [smul]
  | cons t F ih =>
    change c * t.1 * _ + eval n (smul c F) x y = _
    rw [ih, eval_cons]; ring

/-- The inventory of a symbolic word. -/
def inv : List Let → FS
  | a :: b :: l => (1, a, b) :: inv (b :: l)
  | _ => []

theorem eval_inv (w : List Let) : eval n (inv w) x y = pc (w.map (Let.val n)) x y := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      change 1 * pr (a.val n) (b.val n) x y + eval n (inv (b :: l)) x y = _
      rw [ih, one_mul]; rfl

/-- The total inventory of a list of symbolic words. -/
def invs (ws : List (List Let)) : FS := ws.flatMap inv

theorem eval_invs (ws : List (List Let)) :
    eval n (invs ws) x y = (ws.map fun w => pc (w.map (Let.val n)) x y).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change eval n (inv w ++ invs ws) x y = _
    rw [eval_append, eval_inv, ih]; rfl

/-- Adds a term to a formal sum and collects it with a term with the same pair. -/
def addT (t : ℤ × Let × Let) : FS → FS
  | [] => [t]
  | s :: F =>
    if (s.2.1.eqb t.2.1 && s.2.2.eqb t.2.2) || (s.2.1.eqb t.2.2 && s.2.2.eqb t.2.1) then
      (s.1 + t.1, s.2) :: F
    else s :: addT t F

theorem eval_addT (t : ℤ × Let × Let) : eval n (addT t F) x y = eval n (t :: F) x y := by
  induction F with
  | nil => rfl
  | cons s F ih =>
    unfold addT
    split_ifs with h
    · have : pr (s.2.1.val n) (s.2.2.val n) x y = pr (t.2.1.val n) (t.2.2.val n) x y := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Let.eqb_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, pr_symm]
      simp only [eval_cons, this]; ring
    · simp only [eval_cons, ih]; ring

/-- Collects all terms. -/
def collect : FS → FS
  | [] => []
  | t :: F => addT t (collect F)

theorem eval_collect : eval n (collect F) x y = eval n F x y := by
  induction F with
  | nil => rfl
  | cons t F ih => rw [collect, eval_addT, eval_cons, eval_cons, ih]

/-- The letter is negative or greater than `4n + h` for a reason that does not depend on `n`. -/
def outside (h : Option ℤ) (a : Let) : Bool :=
  if a.up then (match h with | some h => decide (h < a.off) | none => false) else decide (a.off < 0)

/-- All coefficients vanish, except those of pairs with a letter outside `[0, 4n + h]`. -/
def vanish (h : Option ℤ) (F : FS) : Bool :=
  (collect F).all fun t => decide (t.1 = 0) || outside h t.2.1 || outside h t.2.2

theorem pr_eq_zero {a b : ℤ} (h : (a ≠ x ∧ a ≠ y) ∨ (b ≠ x ∧ b ≠ y)) : pr a b x y = 0 := by
  unfold pr; rw [ite_eq_right]; omega

theorem outside_ne {a : Let} {h : Option ℤ} (ha : outside h a = true) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : ∀ c, h = some c → x ≤ 4 * n + c ∧ y ≤ 4 * n + c) : a.val n ≠ x ∧ a.val n ≠ y := by
  obtain ⟨u, c⟩ := a
  unfold outside at ha
  cases u
  · simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at ha
    change c ≠ x ∧ c ≠ y
    omega
  · simp only [ite_true] at ha
    change 4 * n + c ≠ x ∧ 4 * n + c ≠ y
    cases h with
    | none => exact absurd ha (by simp)
    | some h =>
      have h1 := hh h rfl
      have h2 : h < c := by simpa using ha
      omega

theorem eval_eq_zero_aux {h : Option ℤ} (hF : vanish h F = true) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : ∀ c, h = some c → x ≤ 4 * n + c ∧ y ≤ 4 * n + c) : eval n F x y = 0 := by
  rw [← eval_collect]
  unfold vanish at hF
  generalize collect F = G at hF
  induction G with
  | nil => rfl
  | cons t G ih =>
    rw [List.all_cons, Bool.and_eq_true] at hF
    rw [eval_cons, ih hF.2, add_zero]
    have h1 := hF.1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with (h1 | h1) | h1
    · rw [h1, zero_mul]
    · rw [pr_eq_zero (Or.inl (outside_ne h1 hx hy hh)), mul_zero]
    · rw [pr_eq_zero (Or.inr (outside_ne h1 hx hy hh)), mul_zero]

/-- A formal sum that passes the test `vanish none` is zero on all pairs of non-negative letters. -/
theorem eval_eq_zero (hF : vanish none F = true) (hx : 0 ≤ x) (hy : 0 ≤ y) : eval n F x y = 0 :=
  eval_eq_zero_aux hF hx hy fun _ h => nomatch h

/-- A formal sum that passes the test `vanish (some h)` is zero on all pairs in `[0, 4n + h]`. -/
theorem eval_eq_zero_of_le (hF : vanish (some h) F = true) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 4 * n + h) (hy' : y ≤ 4 * n + h) : eval n F x y = 0 :=
  eval_eq_zero_aux hF hx hy fun _ e => by cases e; exact ⟨hx', hy'⟩

/-- For `n = 0`: all non-negative letters are written as `4n + c`, so that equal letters have equal
names. -/
def Let.fix (a : Let) : Let := ⟨decide (0 ≤ a.off), a.off⟩

@[inherit_doc Let.fix]
def fixed (F : FS) : FS := F.map fun t => (t.1, t.2.1.fix, t.2.2.fix)

theorem eval_fixed : eval 0 (fixed F) x y = eval 0 F x y := by
  induction F with
  | nil => rfl
  | cons t F ih =>
    have : ∀ a : Let, a.fix.val 0 = a.val 0 := fun a => by
      obtain ⟨u, c⟩ := a; cases u <;> simp [Let.val, Let.fix]
    change t.1 * pr _ _ x y + eval 0 (fixed F) x y = _
    rw [ih, this, this]; rfl

/-- The test for `n = 0`. -/
theorem eval_zero_eq_zero (hF : vanish (some h) (fixed F) = true) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ h) (hy' : y ≤ h) : eval 0 F x y = 0 := by
  rw [← eval_fixed]; exact eval_eq_zero_of_le hF hx hy (by omega) (by omega)

/-- The reflection `i ↦ 4n + h - i` of a symbolic letter. -/
def Let.refl (h : ℤ) (a : Let) : Let := ⟨!a.up, h - a.off⟩

theorem Let.val_refl (a : Let) : (a.refl h).val n = 4 * n + h - a.val n := by
  obtain ⟨u, c⟩ := a; cases u <;> simp [Let.val, Let.refl]; ring

/-- The reflection of a formal sum. -/
def refl (h : ℤ) (F : FS) : FS := F.map fun t => (t.1, t.2.1.refl h, t.2.2.refl h)

theorem eval_refl : eval n (refl h F) x y = eval n F (4 * n + h - y) (4 * n + h - x) := by
  induction F with
  | nil => rfl
  | cons t F ih =>
    change t.1 * pr _ _ x y + eval n (refl h F) x y = _
    rw [ih, eval_cons, Let.val_refl, Let.val_refl]
    congr 2
    unfold pr; congr 1; apply propext
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [right; left; right; left] <;>
      constructor <;> linarith

/-- The same letters with respect to `n - 1`. -/
def Let.shift (a : Let) : Let := if a.up then ⟨true, a.off + 4⟩ else a

theorem Let.val_shift (a : Let) : a.shift.val n = a.val (n + 1) := by
  obtain ⟨u, c⟩ := a; cases u <;> simp [Let.val, Let.shift]; ring

/-- The formal sum for `n + 1`, written with respect to `n`. -/
def shift (F : FS) : FS := F.map fun t => (t.1, t.2.1.shift, t.2.2.shift)

theorem eval_shift : eval n (shift F) x y = eval (n + 1) F x y := by
  induction F with
  | nil => rfl
  | cons t F ih =>
    change t.1 * pr _ _ x y + eval n (shift F) x y = _
    rw [ih, eval_cons, Let.val_shift, Let.val_shift]

/-- All letters are fixed numbers. -/
def allCo (F : FS) : Bool := F.all fun t => !t.2.1.up && !t.2.2.up

theorem eval_of_allCo (hF : allCo F = true) (n n' : ℤ) : eval n F x y = eval n' F x y := by
  induction F with
  | nil => rfl
  | cons t F ih =>
    obtain ⟨c, ⟨u, a⟩, ⟨v, b⟩⟩ := t
    unfold allCo at hF
    rw [List.all_cons, Bool.and_eq_true] at hF
    rw [eval_cons, eval_cons, ih hF.2]
    have h1 := hF.1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rfl

/-! ### Words over fixed letters -/

/-- A list of integers as a symbolic word. -/
def coW (w : List ℤ) : List Let := w.map co

@[simp] theorem map_val_coW (w : List ℤ) : (coW w).map (Let.val n) = w := by
  unfold coW; rw [List.map_map]; exact List.map_id'' (fun _ => rfl) w

end Eppdc.Large
