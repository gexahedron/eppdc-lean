module

public import Eppdc.Double.Tables
public import Eppdc.Double.Low

/-!
# Small cliques: two contacts, one cut, and the direct tables

* Lemma `double:shortlow`: the pairs `(m, 2)` for `6 ≤ m ≤ 11` and `(m, 3)` for `8 ≤ m ≤ 11`.
* Lemma `double:direct`: the pairs `(4, 2)`, `(5, 2)` and `(5, 3)`.
-/

@[expose] public section

namespace Eppdc.Double

open Eppdc.Joining

/-- The finite verifications for a flexible set of systems on `nearGraph n` in which `R₀` contains
`n` and no arm `L_j` with `j ≥ 3` ends at `0`. -/
def nearCheck (n : ℕ) (bs : List Blk) : Bool :=
  Nat.ble 4 n && check 0 (n + 1) (fun u w => !(u == 0 && w == n)) bs &&
    holdsAt bs (0, true) (fun w => w.contains n) &&
    (List.range (n + 1)).all fun j => Nat.blt j 3 ||
      holdsAt bs (j, false) fun w => w.getLast? != some 0

theorem lowState_of_nearCheck {n : ℕ} {bs : List Blk} (h : nearCheck n bs = true) :
    4 ≤ n ∧ FlexibleSet (nearGraph n) (prodSet bs) ∧
      LowState n (prodSet bs) {0, n} n fun P => P = [n, 0] := by
  simp only [nearCheck, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hS : FlexibleSet (nearGraph n) (prodSet bs) := flexibleSet_of_check h2
  refine ⟨h1, hS, lowState_start (by omega) hS (fun σ hσ => ?_) fun σ hσ j hj hjn => ?_⟩
  · have := holdsAt_spec h3 hσ
    simpa using this
  · have := holdsAt_spec ((h4 j (by omega)).resolve_left (by omega)) hσ
    simpa using this

/-- **Lemma `double:shortlow` for `d = 2`.** -/
theorem doubleCase_two_of_nearCheck {n : ℕ} (bs : List Blk) (h : nearCheck n bs = true) :
    DoubleCase (n + 2) 2 := by
  obtain ⟨h1, -, h2⟩ := lowState_of_nearCheck h
  have hc : ({0, n} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  have := doubleCase_of_lowState h2 (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz; omega) (by simp) h1 (by omega)
  rwa [hc] at this

/-- **Lemma `double:shortlow` for `d = 3`**: the arm `L₄` is `4, 0, 3, 1, 2` or `4, 0, 3, 2, 1`, and
it is cut at `3`. -/
theorem doubleCase_three_of_nearCheck {n : ℕ} (bs : List Blk) (h : nearCheck n bs = true)
    (h' : (Nat.ble 6 n && holdsAt bs (4, false) fun w =>
      w == [4, 0, 3, 1, 2] || w == [4, 0, 3, 2, 1]) = true) : DoubleCase (n + 2) 3 := by
  obtain ⟨-, hS, h2⟩ := lowState_of_nearCheck h
  rw [Bool.and_eq_true, Nat.ble_eq] at h'
  obtain ⟨h1, h4⟩ := h'
  have hz : 3 ∉ ({0, n} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h5 := h2.step (j := 4) (z := 3) (PP' := fun _ => True) hS (by omega) (by omega) le_rfl
    (by omega) hz fun P hP σ hσ => by
      subst hP
      have h6 := holdsAt_spec h4 hσ
      simp only [Bool.or_eq_true, beq_iff_eq] at h6
      rcases h6 with h6 | h6
      · refine ⟨[4, 0], [1, 2], h6, by decide, fun u hu => ?_, trivial⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        omega
      · refine ⟨[4, 0], [2, 1], h6, by decide, fun u hu => ?_, trivial⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        omega
  have hc : (insert 3 ({0, n} : Finset ℕ)).card = 3 := by
    rw [Finset.card_insert_of_notMem hz, Finset.card_pair (by omega)]
  have := doubleCase_of_lowState h5 (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz; omega) (by simp) (by omega)
    (by omega)
  rwa [hc] at this

/-- **Lemma `double:direct`**: a table of rows that passes the check settles a pair `(m, d)` with
`d ≤ m - 2`; for `m = 5` the first word of every row, which is the path at `F₁`, contains `5`. -/
theorem doubleCase_of_rowCheck {m d : ℕ} (C : Finset ℕ) (st : List (ℕ × Bool))
    (rows : List (List (List ℕ)))
    (h : checkRows 1 m (fun u w => decide (u ≠ 1 ∨ w ∈ C)) st rows = true)
    (hC : C ⊆ Finset.Icc 2 m ∧ m ∈ C ∧ C.card = d) (hd : d + 1 ≠ m) (hst : st.head? = some (1, true))
    (h5 : m = 5 → ∀ o ∈ rows, 5 ∈ o.headD []) : DoubleCase m d := by
  refine ⟨C, hC.1, hC.2.1, hC.2.2, _, strongDouble_of_rows h, fun σ hσ => ⟨fun h6 => ?_, fun h6 => ?_⟩⟩
  · have h7 := h6.resolve_left hd
    have h8 := h5 h7 _ hσ
    obtain ⟨l, rfl⟩ : ∃ l, st = (1, true) :: l := by
      cases st with
      | nil => cases hst
      | cons s l => exact ⟨l, by rw [Option.some.inj hst]⟩
    rw [h7]
    exact h8
  · omega

/-- The pair `(6, 2)`: Lemma `double:shortlow`. -/
theorem case_6_2 : DoubleCase 6 2 :=
  doubleCase_two_of_nearCheck (n := 4)
    [outer, n4, Blk.refl 4 outer]
    (by decide +kernel)

/-- The pair `(7, 2)`: Lemma `double:shortlow`. -/
theorem case_7_2 : DoubleCase 7 2 :=
  doubleCase_two_of_nearCheck (n := 5)
    [outer, n5, Blk.refl 5 outer]
    (by decide +kernel)

/-- The pair `(8, 2)`: Lemma `double:shortlow`. -/
theorem case_8_2 : DoubleCase 8 2 :=
  doubleCase_two_of_nearCheck (n := 6)
    [outer, b10a, near6, Blk.refl 6 near6, Blk.refl 6 b10a, Blk.refl 6 outer]
    (by decide +kernel)

/-- The pair `(9, 2)`: Lemma `double:shortlow`. -/
theorem case_9_2 : DoubleCase 9 2 :=
  doubleCase_two_of_nearCheck (n := 7)
    [outer, b10a, near7, Blk.refl 7 near7, Blk.refl 7 b10a, Blk.refl 7 outer]
    (by decide +kernel)

/-- The pair `(10, 2)`: Lemma `double:shortlow`. -/
theorem case_10_2 : DoubleCase 10 2 :=
  doubleCase_two_of_nearCheck (n := 8)
    [outer, b10a, b10b, near8, Blk.refl 8 near8, Blk.refl 8 b10b, Blk.refl 8 b10a,
      Blk.refl 8 outer]
    (by decide +kernel)

/-- The pair `(11, 2)`: Lemma `double:shortlow`. -/
theorem case_11_2 : DoubleCase 11 2 :=
  doubleCase_two_of_nearCheck (n := 9)
    [outer, b10a, b10b, near9, Blk.refl 9 near9, Blk.refl 9 b10b, Blk.refl 9 b10a,
      Blk.refl 9 outer]
    (by decide +kernel)

/-- The pair `(8, 3)`: Lemma `double:shortlow`. -/
theorem case_8_3 : DoubleCase 8 3 :=
  doubleCase_three_of_nearCheck (n := 6)
    [outer, b10a, near6, Blk.refl 6 near6, Blk.refl 6 b10a, Blk.refl 6 outer]
    (by decide +kernel) (by decide +kernel)

/-- The pair `(9, 3)`: Lemma `double:shortlow`. -/
theorem case_9_3 : DoubleCase 9 3 :=
  doubleCase_three_of_nearCheck (n := 7)
    [outer, b10a, near7, Blk.refl 7 near7, Blk.refl 7 b10a, Blk.refl 7 outer]
    (by decide +kernel) (by decide +kernel)

/-- The pair `(10, 3)`: Lemma `double:shortlow`. -/
theorem case_10_3 : DoubleCase 10 3 :=
  doubleCase_three_of_nearCheck (n := 8)
    [outer, b10a, b10b, near8, Blk.refl 8 near8, Blk.refl 8 b10b, Blk.refl 8 b10a,
      Blk.refl 8 outer]
    (by decide +kernel) (by decide +kernel)

/-- The pair `(11, 3)`: Lemma `double:shortlow`. -/
theorem case_11_3 : DoubleCase 11 3 :=
  doubleCase_three_of_nearCheck (n := 9)
    [outer, b10a, b10b, near9, Blk.refl 9 near9, Blk.refl 9 b10b, Blk.refl 9 b10a,
      Blk.refl 9 outer]
    (by decide +kernel) (by decide +kernel)

/-! ### Lemma `double:direct` -/

/-- The pair `(4, 2)`: Lemma `double:direct`, Table `double:t-42`. -/
theorem case_4_2 : DoubleCase 4 2 :=
  doubleCase_of_rowCheck {2, 4} starts42 rows42 (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide)

/-- The pair `(5, 2)`: Lemma `double:direct`, Table `double:t-52`. -/
theorem case_5_2 : DoubleCase 5 2 :=
  doubleCase_of_rowCheck {2, 5} starts52 rows52 (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide)

/-- The pair `(5, 3)`: Lemma `double:direct`, Table `double:t-53`. -/
theorem case_5_3 : DoubleCase 5 3 :=
  doubleCase_of_rowCheck {2, 3, 5} starts53 rows53 (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide)

end Eppdc.Double
