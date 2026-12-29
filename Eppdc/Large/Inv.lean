module

public import Eppdc.Large.Exchange
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.LinearCombination

/-!
# Inventories

* `pr a b`: the pair `⟨a, b⟩` as a function of two integers (symmetric, with values `0` and `1`).
* `pc w`: the inventory `[w]` of a word `w`, the sum of the pairs of consecutive letters.
* `pc_eq_ite`: on a word with distinct letters the inventory is the indicator of the edges used.
-/

@[expose] public section

namespace Eppdc.Large

/-- The unordered pair `⟨a, b⟩` as a function on ordered pairs. -/
def pr (a b x y : ℤ) : ℤ := if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0

/-- The inventory of a word. -/
def pc : List ℤ → ℤ → ℤ → ℤ
  | a :: b :: l, x, y => pr a b x y + pc (b :: l) x y
  | _, _, _ => 0

variable {a b x y m : ℤ} {w l q : List ℤ}

theorem pr_nonneg : 0 ≤ pr a b x y := by unfold pr; split_ifs <;> simp

theorem pr_symm : pr a b x y = pr b a x y := by
  unfold pr; congr 1; exact propext or_comm

theorem pr_swap : pr a b x y = pr a b y x := by
  unfold pr; congr 1; apply propext; tauto

@[simp] theorem pc_nil : pc [] x y = 0 := rfl
@[simp] theorem pc_singleton : pc [a] x y = 0 := rfl
@[simp] theorem pc_cons_cons : pc (a :: b :: l) x y = pr a b x y + pc (b :: l) x y := rfl

theorem pc_nonneg (w : List ℤ) (x y : ℤ) : 0 ≤ pc w x y := by
  induction w with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => rw [pc_cons_cons]; exact add_nonneg pr_nonneg ih

theorem pc_swap (w : List ℤ) (x y : ℤ) : pc w x y = pc w y x := by
  induction w with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => rw [pc_cons_cons, pc_cons_cons, ih, pr_swap]

theorem pc_append_cons (l : List ℤ) (b : ℤ) (q : List ℤ) (x y : ℤ) :
    pc (l ++ b :: q) x y = pc (l ++ [b]) x y + pc (b :: q) x y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons c l =>
      simp only [List.cons_append, pc_cons_cons] at ih ⊢
      rw [ih, add_assoc]

theorem pc_append_of_last (h : w.getLast? = some b) (q : List ℤ) (x y : ℤ) :
    pc (w ++ q) x y = pc w x y + pc (b :: q) x y := by
  obtain ⟨l, rfl⟩ := getLast?_eq_some_iff_append.1 h
  rw [List.append_assoc, List.singleton_append, pc_append_cons]

theorem pc_reverse (w : List ℤ) (x y : ℤ) : pc w.reverse x y = pc w x y := by
  induction w with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.reverse_cons, pc_append_of_last (b := b) (by simp), ih]
      simp only [pc_cons_cons, pc_singleton]
      rw [pr_symm]; ring

/-- The inventory of a reflected word. -/
theorem pc_reflect (m : ℤ) (w : List ℤ) (x y : ℤ) :
    pc (w.map (m - ·)) x y = pc w (m - x) (m - y) := by
  induction w with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.map_cons, pc_cons_cons] at ih ⊢
      rw [ih]
      congr 1
      unfold pr; congr 1; apply propext
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [left; right; left; right] <;>
        constructor <;> linarith

theorem pc_pos_iff (w : List ℤ) (x y : ℤ) : 0 < pc w x y ↔ UsesEdge w x y := by
  induction w with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [pc_cons_cons, usesEdge_cons_cons, ← ih]
      have h1 := pc_nonneg (b :: l) x y
      unfold pr
      split_ifs with h
      · exact iff_of_true (by omega) (Or.inl h)
      · rw [zero_add]; exact (or_iff_right h).symm

/-- On a word with distinct letters every pair occurs at most once. -/
theorem pc_eq_ite (hw : w.Nodup) (x y : ℤ) : pc w x y = if UsesEdge w x y then 1 else 0 := by
  have key : pc w x y ≤ 1 := by
    induction w with
    | nil => simp
    | cons a l ih =>
      cases l with
      | nil => simp
      | cons b l =>
        rw [pc_cons_cons]
        have ih := ih hw.of_cons
        have ha : a ∉ b :: l := (List.nodup_cons.1 hw).1
        unfold pr
        split_ifs with h
        · have : ¬ UsesEdge (b :: l) x y := by
            intro hu
            obtain ⟨h1, h2⟩ := hu.mem
            rcases h with ⟨rfl, -⟩ | ⟨-, rfl⟩
            · exact ha h1
            · exact ha h2
          rw [← pc_pos_iff] at this
          omega
        · omega
  have h0 := pc_nonneg w x y
  split_ifs with h
  · rw [← pc_pos_iff] at h; omega
  · rw [← pc_pos_iff] at h; omega

theorem isChain_of_pc {R : ℤ → ℤ → Prop} (h : ∀ x y, 0 < pc w x y → R x y) : w.IsChain R := by
  induction w with
  | nil => exact List.isChain_nil
  | cons a l ih =>
    cases l with
    | nil => exact List.isChain_singleton _
    | cons b l =>
      refine List.isChain_cons_cons.2 ⟨h a b ?_, ih fun x y hxy => h x y ?_⟩
      · rw [pc_cons_cons]
        have := pc_nonneg (b :: l) a b
        have : pr a b a b = 1 := by simp [pr]
        omega
      · rw [pc_cons_cons]
        exact add_pos_of_nonneg_of_pos pr_nonneg hxy

/-- A pair that occurs in a word consists of two letters of the word. -/
theorem pc_eq_zero (h : x ∉ w ∨ y ∉ w) : pc w x y = 0 := by
  have h0 := pc_nonneg w x y
  by_contra hne
  have := ((pc_pos_iff w x y).1 (by omega)).mem
  tauto

/-- Splitting a sum by the parity of the index. -/
theorem sum_Icc_parity (G : ℤ → ℤ) (a b : ℤ) :
    ∑ i ∈ Finset.Icc (2 * a) b, G i =
      ∑ k ∈ Finset.Icc a (b / 2), G (2 * k) + ∑ k ∈ Finset.Icc a ((b - 1) / 2), G (2 * k + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (2 * a) b) (fun i => i % 2 = 0)]
  congr 1
  · refine Finset.sum_nbij' (fun i => i / 2) (fun k => 2 * k) ?_ ?_ ?_ ?_ ?_
    all_goals simp only [Finset.mem_filter, Finset.mem_Icc]
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; congr 1; omega
  · refine Finset.sum_nbij' (fun i => i / 2) (fun k => 2 * k + 1) ?_ ?_ ?_ ?_ ?_
    all_goals simp only [Finset.mem_filter, Finset.mem_Icc]
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; congr 1; omega

theorem sum_Icc_reflect (G : ℤ → ℤ) (a b m : ℤ) :
    ∑ i ∈ Finset.Icc a b, G (m - i) = ∑ k ∈ Finset.Icc (m - b) (m - a), G k := by
  refine Finset.sum_nbij' (fun i => m - i) (fun i => m - i) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [Finset.mem_Icc]
  · intro i hi; omega
  · intro i hi; omega
  · intro i hi; omega
  · intro i hi; omega
  · intro i hi; trivial

theorem sum_Icc_split (G : ℤ → ℤ) {a b c : ℤ} (h1 : a ≤ b + 1) (h2 : b ≤ c) :
    ∑ i ∈ Finset.Icc a c, G i = ∑ i ∈ Finset.Icc a b, G i + ∑ i ∈ Finset.Icc (b + 1) c, G i := by
  rw [← Finset.sum_union]
  · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  · rw [Finset.disjoint_left]; intro i; simp only [Finset.mem_Icc]; omega

theorem sum_Icc_split' (G : ℤ → ℤ) {a b c : ℤ} (h1 : a ≤ b) (h2 : b ≤ c + 1) :
    ∑ i ∈ Finset.Icc a c, G i = ∑ i ∈ Finset.Ico a b, G i + ∑ i ∈ Finset.Icc b c, G i := by
  rw [← Finset.sum_union]
  · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
  · rw [Finset.disjoint_left]; intro i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

end Eppdc.Large
