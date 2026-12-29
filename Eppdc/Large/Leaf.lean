module

public import Eppdc.Large.NearFlex

/-!
# The complete graph with a leaf: heads and inventories

* `headL m c`: the heads `μ_i` of Table `lcl:leaf`, with the prefixes of Table `A1:Lgroup` in the
  selected complete groups.
* `headP m e`: the heads `ρ_j` in reflected coordinates (Table `A1:positive`), for `e = false`, and
  those of the right part of Lemma `A1:extra` for `e = true`.
* `left_L`, `right_P`, `central_L`: the inventories (the computation in the proof of
  Lemma `A1:Lsystems`).
-/

@[expose] public section

namespace Eppdc.Large

open Finset Sy

/-! ### Tables -/

/-- Tables `lcl:leaf` and `A1:Lgroup`: the old and the new prefix at the start with residue `t`; `z` is true
for `H = 12`, and `c = 1` for the rows in which `0S` and `0U` are added. -/
def muTab : Bool → ℕ → ℕ → List Let × List Let
  | true, 0, 0 => ([T, 0, S, 1, Q, 2, R, 4, P], [T, 1, S, 2, Q, 4, P])
  | true, 0, 1 => ([U, 0, T, 1, R, 3, S, 2, P, 4, Q], [U, 2, P, 4, R, 3, T, 1, Q])
  | true, 0, 2 => ([V, 1, T, 2, U, 3, R, 0, S], [V, 1, U, 3, R, 2, S])
  | true, 0, 3 => ([W, 1, U, 0, V, 2, S, 4, T, 3, Q], [W, 1, V, 2, T, 4, S, 3, Q])
  | true, 1, 0 => ([T, 0, S, 1, Q, 2, R, 4, P], [T, 1, S, 2, Q, 4, P])
  | true, 1, 1 => ([U, 0, T, 1, R, 3, S, 2, P, 4, Q], [U, 0, S, 2, P, 4, R, 3, T, 1, Q])
  | true, 1, 2 => ([V, 1, T, 2, U, 3, R, 0, S], [V, 1, U, 2, R, 3, S])
  | true, 1, 3 => ([W, 1, U, 0, V, 2, S, 4, T, 3, Q], [W, 1, V, 2, T, 4, S, 0, U, 3, Q])
  | false, 0, 0 => ([T, 0, S, 1, Q, 2, R, 4, X, 3, P], [T, 1, Q, 2, S, 3, X, 4, P])
  | false, 0, 1 => ([U, 0, T, 1, R, 3, S, 2, P], [U, 1, T, 2, R, 3, P])
  | false, 0, 2 => ([V, 1, T, 2, U, 3, R, 0, S, 5, P, 4, Q], [V, 1, S, 5, P, 2, U, 3, R, 4, Q])
  | false, 0, 3 => ([W, 1, U, 0, V, 2, S, 4, T, 3, Q], [W, 1, V, 2, S, 4, T, 3, Q])
  | false, 1, 0 => ([T, 0, S, 1, Q, 2, R, 4, X, 3, P], [T, 1, Q, 2, S, 3, X, 4, P])
  | false, 1, 1 => ([U, 0, T, 1, R, 3, S, 2, P], [U, 0, S, 1, T, 3, R, 2, P])
  | false, 1, 2 => ([V, 1, T, 2, U, 3, R, 0, S, 5, P, 4, Q], [V, 1, U, 2, S, 5, P, 3, R, 4, Q])
  | false, 1, 3 => ([W, 1, U, 0, V, 2, S, 4, T, 3, Q], [W, 1, V, 2, T, 4, S, 0, U, 3, Q])
  | _, _, _ => ([], [])

/-- The class of `m`: `0, 1, 2` for `m = 12, 13, 14`, and `3, …, 6` for the residues `3, 0, 1, 2` of
`m ≥ 15` modulo `4`. -/
def cls (m : ℤ) : ℕ := if m < 15 then (m - 12).toNat else 3 + ((m - 15) % 4).toNat

/-- Table `A1:positive` in reflected coordinates: `(κ, j)` belongs to the start `j⁺`. -/
def rhoBase : ℕ → ℕ → List Let × List Let
  | 0, 0 => ([co 12, co 0, co 11, co 1, co 9, co 2, co 10, co 4, co 8, co 3, co 6],
      [co 12, co 11, co 0, co 10, co 4, co 8, co 2, co 9, co 3, co 6])
  | 0, 1 => ([co 11, co 1, co 9, co 0, co 10, co 2, co 7, co 3, co 8, co 5],
      [co 11, co 3, co 7, co 0, co 10, co 1, co 9, co 2, co 8, co 5])
  | 0, 2 => ([co 10, co 1, co 8, co 2, co 9, co 3, co 7, co 0, co 5],
      [co 10, co 2, co 7, co 3, co 8, co 1, co 9, co 0, co 5])
  | 1, 0 => ([co 13, co 0, co 12, co 1, co 10, co 3, co 11, co 2, co 8, co 4, co 9],
      [co 13, co 12, co 0, co 10, co 3, co 11, co 2, co 8, co 4, co 9])
  | 1, 1 => ([co 12],
      [co 12])
  | 1, 2 => ([co 11],
      [co 11])
  | 2, 0 => ([co 14, co 1, co 12, co 2, co 13, co 3, co 10, co 0, co 11, co 5, co 9, co 4],
      [co 14, co 13, co 0, co 12, co 2, co 10, co 3, co 11, co 5, co 9, co 4])
  | 2, 1 => ([co 13, co 0, co 12, co 1, co 10, co 3, co 11, co 2, co 8, co 4, co 9],
      [co 13, co 1, co 10, co 3, co 11, co 0, co 12, co 2, co 8, co 4, co 9])
  | 2, 2 => ([co 12, co 0, co 11, co 1, co 9, co 2, co 10, co 4, co 8, co 3, co 6],
      [co 12, co 1, co 9, co 2, co 11, co 0, co 10, co 4, co 8, co 3, co 6])
  | 3, 0 => ([W, 1, U, 0, V, 2, S, 4, T, 3, Q],
      [W, V, 0, U, 2, S, 4, T, 3, Q])
  | 3, 1 => ([V, 1, T, 2, U, 3, R, 0, S, 5],
      [V, 2, T, 1, U, 3, R, 0, S, 5])
  | 3, 2 => ([U],
      [U])
  | 4, 0 => ([T, 0, S, 1, Q, 2, R, 4, X, 3, P],
      [T, S, 0, R, 2, Q, 4, X, 3, P])
  | 4, 1 => ([W, 1, U, 0, V, 2, S, 4, T, 3, Q],
      [W, 1, U, 0, V, 4, S, 2, T, 3, Q])
  | 4, 2 => ([V],
      [V])
  | 5, 0 => ([U, 0, T, 1, R, 3, S, 2, P, 5, Q, 4, hi 6],
      [U, T, 2, P, 5, S, 0, R, 3, Q, 4, hi 6])
  | 5, 1 => ([T, 0, S, 1, Q, 2, R, 4, X, 3, P],
      [T, 0, Q, 1, S, 2, R, 4, X, 3, P])
  | 5, 2 => ([W, 1, U, 0, V, 2, S, 4, T, 3, Q],
      [W, 0, V, 1, U, 2, S, 4, T, 3, Q])
  | 6, 0 => ([V, 1, T, 2, U, 3, R, 0, S, 5],
      [V, U, 0, T, 2, R, 3, S, 5])
  | 6, 1 => ([U, 0, T, 1, R, 3, S, 2, P, 5, Q, 4, hi 6],
      [U, 1, T, 3, R, 0, S, 2, P, 5, Q, 4, hi 6])
  | 6, 2 => ([T, 0, S, 1, Q, 2, R, 4, X, 3, P],
      [T, 0, S, 2, Q, 1, R, 4, X, 3, P])
  | _, _ => ([], [])

/-- Table `A1:positive` and the right part of Lemma `A1:extra`, in reflected coordinates: `(κ, j)` belongs to the start `j⁺`. -/
def rhoExtra : ℕ → ℕ → List Let × List Let
  | 0, 0 => ([co 12, co 0, co 11, co 1, co 9, co 2, co 10, co 4, co 8, co 3, co 6],
      [co 12, co 1, co 11, co 0, co 10, co 4, co 8, co 2, co 9, co 3, co 6])
  | 0, 1 => ([co 11, co 1, co 9, co 0, co 10, co 2, co 7, co 3, co 8, co 5],
      [co 11, co 3, co 7, co 0, co 10, co 1, co 9, co 2, co 8, co 5])
  | 0, 2 => ([co 10, co 1, co 8, co 2, co 9, co 3, co 7, co 0, co 5],
      [co 10, co 2, co 7, co 3, co 8, co 1, co 9, co 0, co 5])
  | 1, 0 => ([co 13, co 0, co 12, co 1, co 10, co 3, co 11, co 2, co 8, co 4, co 9],
      [co 13, co 1, co 12, co 0, co 10, co 3, co 11, co 2, co 8, co 4, co 9])
  | 1, 1 => ([co 12],
      [co 12])
  | 1, 2 => ([co 11],
      [co 11])
  | 2, 0 => ([co 14, co 1, co 12, co 2, co 13, co 3, co 10, co 0, co 11, co 5, co 9, co 4],
      [co 14, co 1, co 13, co 0, co 12, co 2, co 10, co 3, co 11, co 5, co 9, co 4])
  | 2, 1 => ([co 13, co 0, co 12, co 1, co 10, co 3, co 11, co 2, co 8, co 4, co 9],
      [co 13, co 1, co 10, co 3, co 11, co 0, co 12, co 2, co 8, co 4, co 9])
  | 2, 2 => ([co 12, co 0, co 11, co 1, co 9, co 2, co 10, co 4, co 8, co 3, co 6],
      [co 12, co 1, co 9, co 2, co 11, co 0, co 10, co 4, co 8, co 3, co 6])
  | 3, 0 => ([W, 1, U, 0, V, 2, S, 4, T, 3, Q],
      [W, 1, V, 0, U, 2, S, 4, T, 3, Q])
  | 3, 1 => ([V, 1, T, 2, U, 3, R, 0, S, 5],
      [V, 2, T, 1, U, 3, R, 0, S, 5])
  | 3, 2 => ([U],
      [U])
  | 4, 0 => ([T, 0, S, 1, Q, 2, R, 4, X, 3, P],
      [T, 1, S, 0, R, 2, Q, 4, X, 3, P])
  | 4, 1 => ([W, 1, U, 0, V, 2, S, 4, T, 3, Q],
      [W, 0, U, 1, V, 4, S, 2, T, 3, Q])
  | 4, 2 => ([V],
      [V])
  | 5, 0 => ([U, 0, T, 1, R, 3, S, 2, P, 5, Q, 4, hi 6],
      [U, 1, T, 2, P, 5, S, 0, R, 3, Q, 4, hi 6])
  | 5, 1 => ([T, 0, S, 1, Q, 2, R, 4, X, 3, P],
      [T, 0, Q, 1, S, 2, R, 4, X, 3, P])
  | 5, 2 => ([W, 1, U, 0, V, 2, S, 4, T, 3, Q],
      [W, 0, V, 1, U, 2, S, 4, T, 3, Q])
  | 6, 0 => ([V, 1, T, 2, U, 3, R, 0, S, 5],
      [V, 1, U, 0, T, 3, R, 2, S, 5])
  | 6, 1 => ([U, 0, T, 1, R, 3, S, 2, P, 5, Q, 4, hi 6],
      [U, 0, S, 3, R, 1, T, 2, P, 5, Q, 4, hi 6])
  | 6, 2 => ([T, 0, S, 1, Q, 2, R, 4, X, 3, P],
      [T, 1, Q, 2, S, 0, R, 4, X, 3, P])
  | _, _ => ([], [])

/-- The replacements at the first positive starts, with (`true`) and without the edge `⟨0, m - 1⟩`. -/
def rhoTab (e : Bool) (κ j : ℕ) : List Let × List Let := if e then rhoExtra κ j else rhoBase κ j

/-- The words `L_m` in Lemma `A1:extra`, after the replacements of Table `A1:one` and the insertion of `0`
between `1` and `m - 1`; `z` is true if the group of `m` is the group of `12`. -/
def exTab : Bool → ℕ → List Let × List Let
  | true, 0 => ([T, 0, S, 1, Q, 2, R, 4, P], [T, 1, 0, S, 2, Q, 4, P])
  | true, 1 => ([U, 0, T, 1, R, 3, S, 2, P, 4, Q], [U, 2, P, 4, R, 3, T, 0, 1, Q])
  | true, 2 => ([V, 1, T, 2, U, 3, R, 0, S], [V, 1, 0, U, 3, R, 2, S])
  | true, 3 => ([W, 1, U, 0, V, 2, S, 4, T, 3, Q], [W, 1, 0, V, 2, T, 4, S, 3, Q])
  | false, 0 => ([T, 0, S, 1, Q, 2, R, 4, X, 3, P], [T, 2, Q, 1, 0, S, 3, X, 4, P])
  | false, 1 => ([U, 0, T, 1, R, 3, S, 2, P], [U, 1, 0, T, 2, R, 3, P])
  | false, 2 => ([V, 1, T, 2, U, 3, R, 0, S, 5, P, 4, Q], [V, 2, P, 5, S, 1, 0, U, 3, R, 4, Q])
  | false, 3 => ([W, 1, U, 0, V, 2, S, 4, T, 3, Q], [W, 1, 0, V, 2, S, 4, T, 3, Q])
  | _, _ => ([], [])

/-! ### The heads -/

/-- The number of the group of `i`. -/
def gr (i : ℤ) : ℤ := (i - 12) / 4

/-- The heads at the starts `i⁻`, `12 ≤ i ≤ m`; the complete group with the number `n` is selected if
`c n = 1`. -/
def headL (m : ℤ) (c : ℕ → ℕ) (i : ℤ) : List ℤ :=
  repl i (gr i) (muTab (decide (gr i = 0)) (if 4 * gr i + 15 ≤ m then c (gr i).toNat else 0) (i % 4).toNat)

/-- The heads at the starts `i⁻` in Lemma `A1:extra`. -/
def headE (m i : ℤ) : List ℤ :=
  if i = m then repl i (gr i) (exTab (decide (gr i = 0)) (i % 4).toNat) else headL m (fun _ => 0) i

/-- The heads at the starts `(m - i)⁺`, `10 ≤ i ≤ m`, before the reflection. -/
def headP (m : ℤ) (e : Bool) (i : ℤ) : List ℤ :=
  if m - 2 ≤ i then repl i (gr i) (rhoTab e (cls m) (m - i).toNat) else lam i

/-- Long prefixes of `λ_T` for `H ≥ 16`. -/
theorem lamT_succ (n : ℕ) : [T, 0, S, 1, Q, 2, R, 4, X, 3, P].map (Let.val ((n + 1 : ℕ) : ℤ)) <+:
    lam (4 * ((n + 1 : ℕ) : ℤ) + 12) := by
  rw [lam_T, lamT, ra]
  refine ⟨ra (2 * ((n + 1 : ℕ) : ℤ) + 6) n, ?_⟩
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, val_hi, val_zero, val_one,
    val_two, val_three, val_four, List.cons.injEq, and_true, true_and]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Long prefixes of `λ_U` for `H ≥ 16`. -/
theorem lamU_succ (n : ℕ) :
    [U, 0, T, 1, R, 3, S, 2, P, 5, Q, 4, hi 6].map (Let.val ((n + 1 : ℕ) : ℤ)) <+:
    lam (4 * ((n + 1 : ℕ) : ℤ) + 13) := by
  obtain ⟨q, hq⟩ := rb_eq (2 * ((n + 1 : ℕ) : ℤ) + 6) n
  rw [lam_U, lamU, rb, hq]
  refine ⟨q, ?_⟩
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, val_hi, val_zero, val_one,
    val_two, val_three, val_four, val_five, List.cons.injEq, and_true, true_and]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Long prefixes of `λ_V` for `H ≥ 16`. -/
theorem lamV_succ (n : ℕ) :
    [V, 1, T, 2, U, 3, R, 0, S, 5, P, 4, Q].map (Let.val ((n + 1 : ℕ) : ℤ)) <+:
    lam (4 * ((n + 1 : ℕ) : ℤ) + 14) := by
  rw [lam_V, lamV, ra]
  refine ⟨ra (2 * ((n + 1 : ℕ) : ℤ) + 7) n, ?_⟩
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, val_hi, val_zero, val_one,
    val_two, val_three, val_four, val_five, List.cons.injEq, and_true, true_and]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- A prefix of `λ_V` for all `H`. -/
theorem lamV_short (n : ℕ) :
    [V, 1, T, 2, U, 3, R, 0, S, 5].map (Let.val (n : ℤ)) <+: lam (4 * (n : ℤ) + 14) := by
  obtain ⟨q, hq⟩ := ra_eq (2 * (n : ℤ) + 7) n
  rw [lam_V, lamV, hq]
  refine ⟨q, ?_⟩
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, val_hi, val_zero, val_one,
    val_two, val_three, val_five, List.cons.injEq, and_true, true_and]
  ring

/-- Long prefixes of `λ_W`. -/
theorem lamW_long (n : ℕ) :
    [W, 1, U, 0, V, 2, S, 4, T, 3, Q].map (Let.val (n : ℤ)) <+: lam (4 * (n : ℤ) + 15) := by
  rw [lam_W, lamW, rb]
  obtain ⟨q, hq⟩ := rb_eq (2 * (n : ℤ) + 7) n
  rw [hq]
  refine ⟨q, ?_⟩
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, val_hi, val_zero, val_one,
    val_two, val_three, val_four, List.cons.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- The first letter of `λ_i`. -/
theorem lam_first (i n : ℤ) (hi : 10 ≤ i) (a : Let) (ha : a.val n = i) :
    [a].map (Let.val n) <+: lam i := by
  have := (isHead_lam hi).head
  cases h : lam i with
  | nil => rw [h] at this; simp at this
  | cons b l =>
    rw [h] at this
    simp only [List.head?_cons, Option.some.injEq] at this
    exact ⟨l, by simp [ha, this]⟩

/-- The group number and the residue of the starts in one group. -/
theorem gr_eq (n t : ℕ) (ht : t < 4) : gr (4 * (n : ℤ) + 12 + t) = n ∧
    ((4 * (n : ℤ) + 12 + t) % 4).toNat = t := by unfold gr; omega

theorem prefix_mu (n t c : ℕ) (ht : t < 4) (hc : c < 2) :
    (muTab (decide ((n : ℤ) = 0)) c t).1.map (Let.val n) <+: lam (4 * n + 12 + t) := by
  cases n with
  | zero => interval_cases t <;> interval_cases c <;> decide
  | succ n =>
    rw [show decide (((n + 1 : ℕ) : ℤ) = 0) = false from decide_eq_false (by omega)]
    interval_cases t
    · rw [show 4 * ((n + 1 : ℕ) : ℤ) + 12 + ((0 : ℕ) : ℤ) = 4 * ((n + 1 : ℕ) : ℤ) + 12 by simp]
      interval_cases c <;> exact lamT_succ n
    · rw [show 4 * ((n + 1 : ℕ) : ℤ) + 12 + ((1 : ℕ) : ℤ) = 4 * ((n + 1 : ℕ) : ℤ) + 13 by
        push_cast; ring]
      interval_cases c <;> exact prefix_trans ⟨[5, Q, 4, hi 6], rfl⟩ (lamU_succ n)
    · rw [show 4 * ((n + 1 : ℕ) : ℤ) + 12 + ((2 : ℕ) : ℤ) = 4 * ((n + 1 : ℕ) : ℤ) + 14 by
        push_cast; ring]
      interval_cases c <;> exact lamV_succ n
    · rw [show 4 * ((n + 1 : ℕ) : ℤ) + 12 + ((3 : ℕ) : ℤ) = 4 * ((n + 1 : ℕ) : ℤ) + 15 by
        push_cast; ring]
      interval_cases c <;> exact lamW_long (n + 1)

theorem exTab_fst : ∀ z : Bool, ∀ t < 4, (exTab z t).1 = (muTab z 0 t).1 := by decide

theorem muTab_ok : ∀ z : Bool, ∀ c < 2, ∀ t < 4, replOk (muTab z c t) = true := by decide
theorem exTab_ok : ∀ z : Bool, ∀ t < 4, replOk (exTab z t) = true := by decide
set_option maxRecDepth 100000 in
theorem rhoTab_ok : ∀ e : Bool, ∀ κ < 7, ∀ j < 3, replOk (rhoTab e κ j) = true := by decide

variable {m x y : ℤ} {c : ℕ → ℕ}

theorem index_gr {i : ℤ} (h : 12 ≤ i) : i = 4 * ((gr i).toNat : ℤ) + 12 + ((i % 4).toNat : ℕ) ∧
    gr i = ((gr i).toNat : ℤ) ∧ (i % 4).toNat < 4 := index_eq h

theorem isHead_headL (hc : ∀ n, c n < 2) {i : ℤ} (hi : 12 ≤ i) :
    IsHead i (i / 2) (headL m c i) ∧ ∀ u ∈ headL m c i, u ∈ lam i := by
  obtain ⟨e1, e2, e3⟩ := index_gr hi
  have hc' : (if 4 * gr i + 15 ≤ m then c (gr i).toNat else 0) < 2 := by
    split_ifs <;> [exact hc _; norm_num]
  refine isHead_repl (by omega) ?_ (muTab_ok _ _ hc' _ e3)
  have := prefix_mu (gr i).toNat _ _ e3 hc'
  rwa [← e1, ← e2] at this

theorem prefix_ex {i : ℤ} (hi : 12 ≤ i) :
    (exTab (decide (gr i = 0)) (i % 4).toNat).1.map (Let.val (gr i)) <+: lam i := by
  obtain ⟨e1, e2, e3⟩ := index_gr hi
  rw [exTab_fst _ _ e3]
  have := prefix_mu (gr i).toNat _ 0 e3 (by norm_num)
  rwa [← e1, ← e2] at this

theorem isHead_headE {i : ℤ} (hi : 12 ≤ i) :
    IsHead i (i / 2) (headE m i) ∧ ∀ u ∈ headE m i, u ∈ lam i := by
  unfold headE
  split_ifs with h
  · exact isHead_repl (by omega) (prefix_ex hi) (exTab_ok _ _ (index_gr hi).2.2)
  · exact isHead_headL (fun _ => by norm_num) hi

/-- The old prefixes in Table `A1:positive` are prefixes of `λ_m, λ_{m-1}, λ_{m-2}`. -/
theorem prefix_rho (e : Bool) (hm : 12 ≤ m) (j : ℕ) (hj : j < 3) :
    (rhoTab e (cls m) j).1.map (Let.val (gr (m - j))) <+: lam (m - j) := by
  by_cases h : m < 15
  · obtain rfl | rfl | rfl : m = 12 ∨ m = 13 ∨ m = 14 := by omega
    all_goals revert j e; decide
  obtain ⟨n, q, hq, hmq⟩ : ∃ n q : ℕ, q < 4 ∧ m = 4 * n + 15 + q :=
    ⟨((m - 15) / 4).toNat, ((m - 15) % 4).toNat, by omega, by omega⟩
  have hcls : cls m = 3 + q := by unfold cls; rw [ite_eq_right h]; omega
  rw [hcls]
  have hg : ∀ (n' t : ℕ), t < 4 → m - j = 4 * n' + 12 + t → gr (m - j) = n' := fun n' t ht h => by
    rw [h]; exact (gr_eq n' t ht).1
  have hfst : ∀ e : Bool, ∀ κ < 7, 3 ≤ κ → ∀ j < 3, (rhoTab e κ j).1 = (rhoTab false κ j).1 := by decide
  rw [hfst e _ (by omega) (by omega) j hj]
  clear hcls hfst
  interval_cases q <;> interval_cases j
  · rw [hg n 3 (by norm_num) (by rw [hmq]; push_cast; ring),
      show m - ((0 : ℕ) : ℤ) = 4 * n + 15 by rw [hmq]; push_cast; ring]
    exact lamW_long n
  · rw [hg n 2 (by norm_num) (by rw [hmq]; push_cast; ring),
      show m - ((1 : ℕ) : ℤ) = 4 * n + 14 by rw [hmq]; push_cast; ring]
    exact lamV_short n
  · rw [hg n 1 (by norm_num) (by rw [hmq]; push_cast; ring)]
    exact lam_first _ _ (by omega) _ (by rw [hmq]; simp; ring)
  · rw [hg (n + 1) 0 (by norm_num) (by rw [hmq]; push_cast; ring),
      show m - ((0 : ℕ) : ℤ) = 4 * ((n + 1 : ℕ) : ℤ) + 12 by rw [hmq]; push_cast; ring]
    exact lamT_succ n
  · rw [hg n 3 (by norm_num) (by rw [hmq]; push_cast; ring),
      show m - ((1 : ℕ) : ℤ) = 4 * n + 15 by rw [hmq]; push_cast; ring]
    exact lamW_long n
  · rw [hg n 2 (by norm_num) (by rw [hmq]; push_cast; ring)]
    exact lam_first _ _ (by omega) _ (by rw [hmq]; simp; ring)
  · rw [hg (n + 1) 1 (by norm_num) (by rw [hmq]; push_cast; ring),
      show m - ((0 : ℕ) : ℤ) = 4 * ((n + 1 : ℕ) : ℤ) + 13 by rw [hmq]; push_cast; ring]
    exact lamU_succ n
  · rw [hg (n + 1) 0 (by norm_num) (by rw [hmq]; push_cast; ring),
      show m - ((1 : ℕ) : ℤ) = 4 * ((n + 1 : ℕ) : ℤ) + 12 by rw [hmq]; push_cast; ring]
    exact lamT_succ n
  · rw [hg n 3 (by norm_num) (by rw [hmq]; push_cast; ring),
      show m - ((2 : ℕ) : ℤ) = 4 * n + 15 by rw [hmq]; push_cast; ring]
    exact lamW_long n
  · rw [hg (n + 1) 2 (by norm_num) (by rw [hmq]; push_cast; ring),
      show m - ((0 : ℕ) : ℤ) = 4 * ((n + 1 : ℕ) : ℤ) + 14 by rw [hmq]; push_cast; ring]
    exact lamV_short (n + 1)
  · rw [hg (n + 1) 1 (by norm_num) (by rw [hmq]; push_cast; ring),
      show m - ((1 : ℕ) : ℤ) = 4 * ((n + 1 : ℕ) : ℤ) + 13 by rw [hmq]; push_cast; ring]
    exact lamU_succ n
  · rw [hg (n + 1) 0 (by norm_num) (by rw [hmq]; push_cast; ring),
      show m - ((2 : ℕ) : ℤ) = 4 * ((n + 1 : ℕ) : ℤ) + 12 by rw [hmq]; push_cast; ring]
    exact lamT_succ n

theorem cls_lt (hm : 12 ≤ m) : cls m < 7 := by unfold cls; split_ifs <;> omega

theorem isHead_headP (e : Bool) (hm : 12 ≤ m) {i : ℤ} (hi : 10 ≤ i) (hi' : i ≤ m) :
    IsHead i (i / 2) (headP m e i) ∧ ∀ u ∈ headP m e i, u ∈ lam i := by
  unfold headP
  split_ifs with h
  · have h1 := prefix_rho e hm (m - i).toNat (by omega)
    rw [show m - ((m - i).toNat : ℤ) = i by omega] at h1
    exact isHead_repl hi h1 (rhoTab_ok _ _ (cls_lt hm) _ (by omega))
  · exact ⟨isHead_lam hi, fun _ h => h⟩

end Eppdc.Large
