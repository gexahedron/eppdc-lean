module

public import Eppdc.Large.Model

/-!
# The available graphs, in terms of neighbours and deleted pairs

* `pairsL J`, `pairsR m J`, `tails C`: the pairs in `J`, the reflections of the pairs in `J`, and the pairs
  `⟨k - 1, k + 1⟩` with `k ∈ C`.
* `avail_N`, `avail_L`: Lemma `A1:available` for the relation `Amod`.
* `Blk`: neighbours, special pairs and tail pairs in an interval, with the union and the reflection.
* `models_of`: the argument on independent deletions in the proof of `A1:partial`.
-/

@[expose] public section

namespace Eppdc.Large

open Finset Sy

variable {m x y : ℤ} {c : ℕ → ℕ}

/-- The pairs of a list as pairs of integers. -/
def pairsL (J : List (ℕ × ℕ)) : Finset (ℤ × ℤ) := (J.map fun p => ((p.1 : ℤ), (p.2 : ℤ))).toFinset

/-- The reflections of pairs. -/
def reflP (m : ℤ) (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := P.image fun p => (m - p.2, m - p.1)

/-- The reflections of the pairs of a list. -/
def pairsR (m : ℤ) (J : List (ℕ × ℕ)) : Finset (ℤ × ℤ) := reflP m (pairsL J)

/-- The pairs `⟨k - 1, k + 1⟩` with `k ∈ C`. -/
def tails (C : Finset ℤ) : Finset (ℤ × ℤ) := C.image fun k => (k - 1, k + 1)

theorem mem_reflP {P : Finset (ℤ × ℤ)} : (x, y) ∈ reflP m P ↔ (m - y, m - x) ∈ P := by
  unfold reflP
  rw [mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, h, h2⟩
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simpa using h
  · exact fun h => ⟨_, h, by simp⟩

theorem mem_tails {C : Finset ℤ} : (x, y) ∈ tails C ↔ y = x + 2 ∧ x + 1 ∈ C := by
  unfold tails
  rw [mem_image]
  constructor
  · rintro ⟨k, h, h2⟩
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨by ring, by simpa using h⟩
  · rintro ⟨rfl, h⟩; exact ⟨_, h, by simp; ring⟩

/-- The test for a set `J`: distinct pairs `ij` with `i < j`. -/
def okJ (J : List (ℕ × ℕ)) : Bool := decide J.Nodup && J.all fun p => decide (p.1 < p.2)

theorem eval_pairFS {J : List (ℕ × ℕ)} (hJ : okJ J = true) (hxy : x < y) (n : ℤ) :
    eval n (pairFS J) x y = if (x, y) ∈ pairsL J then 1 else 0 := by
  induction J with
  | nil => simp [pairFS, pairsL]
  | cons p J ih =>
    unfold okJ at hJ ih
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.nodup_cons] at hJ ih
    have ih := ih ⟨hJ.1.2, hJ.2.2⟩
    have h1 : eval n (pairFS (p :: J)) x y = pr p.1 p.2 x y + eval n (pairFS J) x y := by
      change 1 * pr _ _ x y + _ = _
      rw [one_mul]; rfl
    have h2 : (x, y) ∈ pairsL (p :: J) ↔ (x = p.1 ∧ y = p.2) ∨ (x, y) ∈ pairsL J := by
      simp [pairsL]
    have h3 : x = p.1 ∧ y = p.2 → (x, y) ∉ pairsL J := by
      rintro ⟨rfl, rfl⟩ h
      simp only [pairsL, List.mem_toFinset, List.mem_map, Prod.mk.injEq, Nat.cast_inj] at h
      obtain ⟨q, hq, h4, h5⟩ := h
      exact hJ.1.1 (by rwa [show p = q from Prod.ext h4.symm h5.symm])
    have h6 : pr p.1 p.2 x y = if x = p.1 ∧ y = p.2 then 1 else 0 := by
      have := hJ.2.1
      unfold pr; congr 1; apply propext; omega
    rw [h1, ih, h6]
    simp only [h2]
    by_cases h7 : x = p.1 ∧ y = p.2
    · rw [ite_eq_left h7, ite_eq_right (h3 h7), ite_eq_left (Or.inl h7)]; rfl
    · simp [h7]

theorem shortPr_eq {C : Finset ℤ} {ℓ : ℤ} (hC : ∀ k ∈ C, ℓ ≤ k ∧ k ≤ m - 5) :
    shortPr m ℓ (fun k => decide (k ∈ C)) x y = if (x, y) ∈ tails C then 1 else 0 := by
  unfold shortPr
  congr 1; apply propext
  rw [mem_tails, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hC _ h.2, h.2⟩⟩

/-- The letter with the offset `o` (`0, 1, 2, 3` for `S, T, U, V`) is omitted in the row `c`. -/
def omB (c o : ℕ) : Bool :=
  (c == 1 && o == 0) || (c == 2 && (o == 0 || o == 2)) || (c == 3 && (o == 0 || o == 1 || o == 2))

/-- The edges `0S` and `0U` are added in a selected group. -/
def adB (c o : ℕ) : Bool := c == 1 && (o == 0 || o == 2)

/-- The vertex `y` belongs to a complete group in which it is distinguished by `B`. -/
def inGrp (B : ℕ → ℕ → Bool) (m : ℤ) (c : ℕ → ℕ) (y : ℤ) : Prop :=
  11 ≤ y ∧ y ≤ 4 * grp m + 10 ∧ B (c ((y - 11) / 4).toNat) ((y - 11) % 4).toNat = true

instance (B : ℕ → ℕ → Bool) (m : ℤ) (c : ℕ → ℕ) (y : ℤ) : Decidable (inGrp B m c y) := by
  unfold inGrp; infer_instance

instance (N : Finset ℤ) (P : Finset (ℤ × ℤ)) (x y : ℤ) : Decidable (Amod N P x y) := by
  unfold Amod; infer_instance

theorem eval_group {B : ℕ → ℕ → Bool} {F : ℕ → FS} {k : ℕ}
    (hF : ∀ c < k, F c = (((List.range 4).filter (B c)).map fun o : ℕ => ((1, 0, hi (11 + o)) : ℤ × Let × Let)))
    (hc : ∀ n, c n < k) (hx : 0 ≤ x) (hxy : x < y) :
    ∑ n ∈ range (grp m), eval n (F (c n)) x y = if x = 0 ∧ inGrp B m c y then 1 else 0 := by
  have h1 : ∀ n ∈ range (grp m), eval n (F (c n)) x y =
      if n = ((y - 11) / 4).toNat then (if x = 0 ∧ inGrp B m c y then 1 else 0) else 0 := by
    intro n hn
    have hn := mem_range.1 hn
    rw [hF _ (hc n)]
    have h2 : ∀ l : List ℕ, l.Nodup →
        eval n (l.map fun o : ℕ => ((1, 0, hi (11 + o)) : ℤ × Let × Let)) x y =
          if x = 0 ∧ 11 + 4 * (n : ℤ) ≤ y ∧ (y - 11 - 4 * n).toNat ∈ l then 1 else 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons o l ih =>
        rw [List.nodup_cons] at hl
        rw [List.map_cons, eval_cons, ih hl.2, val_zero, val_hi, one_mul]
        unfold pr
        simp only [List.mem_cons]
        by_cases h3 : x = 0 ∧ y = 4 * n + (11 + o)
        · have h4 : (y - 11 - 4 * (n : ℤ)).toNat = o := by omega
          rw [h4, ite_eq_left (by omega), ite_eq_right (fun h => hl.1 h.2.2),
            ite_eq_left ⟨h3.1, by omega, Or.inl rfl⟩]; rfl
        · rw [ite_eq_right (by omega), zero_add]
          congr 1; apply propext
          constructor
          · exact fun h => ⟨h.1, h.2.1, Or.inr h.2.2⟩
          · rintro ⟨h4, h5, h6 | h6⟩ <;> [omega; exact ⟨h4, h5, h6⟩]
    rw [h2 _ (List.Nodup.filter _ List.nodup_range)]
    simp only [List.mem_filter, List.mem_range]
    split_ifs with h3 h4 h5 h4 h5
    · rfl
    · exfalso; apply h5
      refine ⟨h3.1, by omega, by omega, ?_⟩
      rw [← h4, show ((y - 11) % 4).toNat = (y - 11 - 4 * (n : ℤ)).toNat by omega]; exact h3.2.2.2
    · omega
    · exfalso; apply h3
      obtain ⟨h5, h6, h7, h8⟩ := h5
      rw [← h4, show ((y - 11) % 4).toNat = (y - 11 - 4 * (n : ℤ)).toNat by omega] at h8
      exact ⟨h5, by omega, by omega, h8⟩
    · rfl
    · rfl
  rw [sum_congr rfl h1, sum_ite_eq']
  by_cases h : x = 0 ∧ inGrp B m c y
  · rw [ite_eq_left h, ite_eq_left (mem_range.2 (by have := h.2.1; have := h.2.2.1; omega))]
  · rw [ite_eq_right h, ite_self]

theorem omSum_eq (hc : ∀ n, c n < 4) (hx : 0 ≤ x) (hxy : x < y) :
    omSum m c x y = if x = 0 ∧ inGrp omB m c y then 1 else 0 :=
  eval_group (B := omB) (k := 4) (by decide) hc hx hxy

theorem adSum_eq (hc : ∀ n, c n < 2) (hx : 0 ≤ x) (hxy : x < y) :
    adSum m c x y = if x = 0 ∧ inGrp adB m c y then 1 else 0 :=
  eval_group (B := adB) (k := 2) (by decide) hc hx hxy

theorem eval_zeroFS {Z : List ℕ} (hZ : Z.Nodup) (hx : 0 ≤ x) (hxy : x < y) (n : ℤ) :
    eval n (zeroFS Z) x y = if x = 0 ∧ y ∈ Z.map (fun z : ℕ => (z : ℤ)) then 1 else 0 := by
  induction Z with
  | nil => simp [zeroFS]
  | cons z Z ih =>
    rw [List.nodup_cons] at hZ
    have h1 : eval n (zeroFS (z :: Z)) x y = pr 0 z x y + eval n (zeroFS Z) x y := by
      change 1 * pr _ _ x y + _ = _
      rw [one_mul]; rfl
    have h2 : pr 0 z x y = if x = 0 ∧ y = z then 1 else 0 := by
      unfold pr; congr 1; apply propext; omega
    rw [h1, ih hZ.2, h2]
    by_cases h3 : x = 0 ∧ y = z
    · obtain ⟨rfl, rfl⟩ := h3
      simp [hZ.1]
    · by_cases h4 : x = 0
      · have h5 : y ≠ z := fun h => h3 ⟨h4, h⟩
        simp [h4, h5]
      · simp [h4]

theorem table10_J : ∀ t ∈ table10, okJ t.2.1 = true ∧ (dset t.1).Nodup ∧ ∀ z ∈ dset t.1, 2 ≤ z ∧ z ≤ 8 := by
  decide

/-- The two conditions in Lemma `A1:available` that compare indicators. -/
theorem count_one {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] (h1 : ¬ (p ∧ q))
    (h2 : ¬ (p ∧ r)) (h3 : ¬ (q ∧ r)) :
    ((if p then (1 : ℤ) else 0) + (if q then 1 else 0) + if r then 1 else 0) =
      if p ∨ q ∨ r then 1 else 0 := by
  by_cases p <;> by_cases q <;> by_cases r <;> simp_all

section

variable {N C : Finset ℤ}

/-- **Lemma `A1:available` (i)** for the relation `Amod`: `N` is the set of the neighbours of `0`. -/
theorem avail_N {t t' : ℕ × List (ℕ × ℕ) × Groups} (hm : 10 ≤ m) (ht : t ∈ table10) (ht' : t' ∈ table10)
    (h0 : t'.1 = 0) (hc : ∀ n, c n < 4)
    (hN : ∀ y, 1 ≤ y → y ≤ m →
      (y ∈ N ↔ y ≠ m ∧ ¬ inGrp omB m c y ∧ y ∉ (dset t.1).map (fun z : ℕ => (z : ℤ))))
    (hN1 : N ⊆ Icc 1 m) (hP : PairsIn N (pairsL t.2.1 ∪ pairsR m t'.2.1 ∪ tails C))
    (hd1 : Disjoint (pairsL t.2.1) (pairsR m t'.2.1))
    (hd2 : Disjoint (pairsL t.2.1 ∪ pairsR m t'.2.1) (tails C)) (hC : ∀ k ∈ C, 5 ≤ k ∧ k ≤ m - 5) :
    IsFlexible (zG m (Amod N (pairsL t.2.1 ∪ pairsR m t'.2.1 ∪ tails C))) := by
  refine (flexibleSet_N (c := c) (Q := fun k => decide (k ∈ C)) hm ht ht' h0 hc
    fun x y hx hxy hy => ?_).isFlexible
  obtain ⟨j1, j2, j3⟩ := table10_J t ht
  have j1' := (table10_J t' ht').1
  have hdel : delN m t.1 t.2.1 t'.2.1 c (fun k => decide (k ∈ C)) x y =
      if Amod N (pairsL t.2.1 ∪ pairsR m t'.2.1 ∪ tails C) x y then 0 else 1 := by
    unfold delN
    rw [omSum_eq hc hx hxy, eval_zeroFS j2 hx hxy, eval_pairFS j1 hxy, eval_pairFS j1' (by omega),
      shortPr_eq hC]
    have hR : (m - y, m - x) ∈ pairsL t'.2.1 ↔ (x, y) ∈ pairsR m t'.2.1 := mem_reflP.symm
    simp only [hR]
    by_cases hx0 : x = 0
    · have h1 : ∀ q ∈ pairsL t.2.1 ∪ pairsR m t'.2.1 ∪ tails C, q ≠ (x, y) := fun q hq h => by
        have := mem_Icc.1 (hN1 (hP.left q hq)); rw [h] at this; simp only at this; omega
      have h2 : (x, y) ∉ pairsL t.2.1 := fun h => h1 _ (by simp [h]) rfl
      have h3 : (x, y) ∉ pairsR m t'.2.1 := fun h => h1 _ (by simp [h]) rfl
      have h4 : (x, y) ∉ tails C := fun h => h1 _ (by simp [h]) rfl
      have h5 : pr 0 m x y = if y = m then 1 else 0 := by
        unfold pr; congr 1; apply propext; omega
      have h6 : y ∈ (dset t.1).map (fun z : ℕ => (z : ℤ)) → 2 ≤ y ∧ y ≤ 8 := fun h => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
        have := j3 z hz; omega
      have h7 : inGrp omB m c y → 11 ≤ y ∧ y < m := fun h => ⟨h.1, by
        have := h.1; have := h.2.1; unfold grp at *; omega⟩
      have h8 : Amod N (pairsL t.2.1 ∪ pairsR m t'.2.1 ∪ tails C) x y ↔
          ¬ (y = m ∨ inGrp omB m c y ∨ y ∈ (dset t.1).map (fun z : ℕ => (z : ℤ))) := by
        unfold Amod
        rw [hN y (by omega) hy]
        have : ¬ x ≠ 0 := not_not.2 hx0
        tauto
      rw [h5, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
      simp only [hx0, true_and, add_zero]
      have h9 := count_one (p := y = m) (q := inGrp omB m c y)
        (r := y ∈ (dset t.1).map (fun z : ℕ => (z : ℤ))) (fun h => by have := h7 h.2; omega)
        (fun h => by have := h6 h.2; omega) (fun h => by have := h6 h.2; have := h7 h.1; omega)
      rw [hx0] at h8
      rw [show (if y = m ∨ inGrp omB m c y ∨ y ∈ (dset t.1).map (fun z : ℕ => (z : ℤ)) then (1 : ℤ) else 0) =
        if Amod N (pairsL t.2.1 ∪ pairsR m t'.2.1 ∪ tails C) 0 y then 0 else 1 by
          by_cases h : y = m ∨ inGrp omB m c y ∨ y ∈ (dset t.1).map (fun z : ℕ => (z : ℤ))
          · rw [ite_eq_left h, ite_eq_right (fun h' => h8.1 h' h)]
          · rw [ite_eq_right h, ite_eq_left (h8.2 h)]] at h9
      rw [← h9]
    · have h5 : pr 0 m x y = 0 := by unfold pr; rw [ite_eq_right (by omega)]
      have h8 : Amod N (pairsL t.2.1 ∪ pairsR m t'.2.1 ∪ tails C) x y ↔
          ¬ ((x, y) ∈ pairsL t.2.1 ∨ (x, y) ∈ pairsR m t'.2.1 ∨ (x, y) ∈ tails C) := by
        unfold Amod
        rw [mem_union, mem_union]
        tauto
      have h9 := count_one (p := (x, y) ∈ pairsL t.2.1) (q := (x, y) ∈ pairsR m t'.2.1)
        (r := (x, y) ∈ tails C) (fun h => Finset.disjoint_left.1 hd1 h.1 h.2)
        (fun h => Finset.disjoint_left.1 hd2 (mem_union_left _ h.1) h.2)
        (fun h => Finset.disjoint_left.1 hd2 (mem_union_right _ h.1) h.2)
      simp only [h5, hx0, false_and, ite_false, add_zero, zero_add]
      rw [h9]
      by_cases h : (x, y) ∈ pairsL t.2.1 ∨ (x, y) ∈ pairsR m t'.2.1 ∨ (x, y) ∈ tails C
      · rw [ite_eq_left h, ite_eq_right (fun h' => h8.1 h' h)]
      · rw [ite_eq_right h, ite_eq_left (h8.2 h)]
  rw [hdel]
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

/-- **Lemma `A1:available` (ii)** for the relation `Amod`: `N` is the set of the neighbours of `0`. -/
theorem avail_L {t : List ℕ × List (ℕ × ℕ) × Groups} {t' : ℕ × List (ℕ × ℕ) × Groups} (hm : 12 ≤ m)
    (ht : IsRow12 t) (hJ : okJ t.2.1 = true) (hZ : t.1.Nodup) (hZ2 : ∀ z ∈ t.1, 2 ≤ z ∧ z ≤ 10)
    (ht' : t' ∈ table10) (h0 : t'.1 = 0) (hc : ∀ n, c n < 2)
    (hN : ∀ y, 1 ≤ y → y ≤ m →
      (y ∈ N ↔ y = 1 ∨ inGrp adB m c y ∨ y ∈ t.1.map (fun z : ℕ => (z : ℤ))))
    (hN1 : N ⊆ Icc 1 m) (hP : PairsIn N (pairsL t.2.1 ∪ pairsR m t'.2.1 ∪ tails C))
    (hd1 : Disjoint (pairsL t.2.1) (pairsR m t'.2.1))
    (hd2 : Disjoint (pairsL t.2.1 ∪ pairsR m t'.2.1) (tails C)) (hC : ∀ k ∈ C, 6 ≤ k ∧ k ≤ m - 5) :
    IsFlexible (zG m (Amod N (pairsL t.2.1 ∪ pairsR m t'.2.1 ∪ tails C))) := by
  refine (flexibleSet_L (c := c) (Q := fun k => decide (k ∈ C)) hm ht ht' h0 hc
    fun x y hx hxy hy => ?_).isFlexible
  have j1' := (table10_J t' ht').1
  have hcnt : cntL m t.1 t.2.1 t'.2.1 c (fun k => decide (k ∈ C)) x y =
      if Amod N (pairsL t.2.1 ∪ pairsR m t'.2.1 ∪ tails C) x y then 1 else 0 := by
    unfold cntL
    rw [adSum_eq hc hx hxy, eval_zeroFS hZ hx hxy, eval_pairFS hJ hxy, eval_pairFS j1' (by omega),
      shortPr_eq hC]
    have hR : (m - y, m - x) ∈ pairsL t'.2.1 ↔ (x, y) ∈ pairsR m t'.2.1 := mem_reflP.symm
    simp only [hR]
    by_cases hx0 : x = 0
    · have h1 : ∀ q ∈ pairsL t.2.1 ∪ pairsR m t'.2.1 ∪ tails C, q ≠ (x, y) := fun q hq h => by
        have := mem_Icc.1 (hN1 (hP.left q hq)); rw [h] at this; simp only at this; omega
      have h2 : (x, y) ∉ pairsL t.2.1 := fun h => h1 _ (by simp [h]) rfl
      have h3 : (x, y) ∉ pairsR m t'.2.1 := fun h => h1 _ (by simp [h]) rfl
      have h4 : (x, y) ∉ tails C := fun h => h1 _ (by simp [h]) rfl
      have h5 : pr 0 1 x y = if y = 1 then 1 else 0 := by
        unfold pr; congr 1; apply propext; omega
      have h6 : y ∈ t.1.map (fun z : ℕ => (z : ℤ)) → 2 ≤ y ∧ y ≤ 10 := fun h => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
        have := hZ2 z hz; omega
      have h8 : Amod N (pairsL t.2.1 ∪ pairsR m t'.2.1 ∪ tails C) x y ↔
          (y = 1 ∨ y ∈ t.1.map (fun z : ℕ => (z : ℤ)) ∨ inGrp adB m c y) := by
        unfold Amod
        rw [hN y (by omega) hy]
        have : ¬ x ≠ 0 := not_not.2 hx0
        tauto
      rw [h5, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
      simp only [hx0, true_and, sub_zero, ite_true]
      have h9 := count_one (p := y = 1) (q := y ∈ t.1.map (fun z : ℕ => (z : ℤ)))
        (r := inGrp adB m c y) (fun h => by have := h6 h.2; omega)
        (fun h => by have := h.2.1; omega) (fun h => by have := h6 h.1; have := h.2.1; omega)
      rw [hx0] at h8
      rw [h9]
      exact if_congr h8.symm rfl rfl
    · have h8 : Amod N (pairsL t.2.1 ∪ pairsR m t'.2.1 ∪ tails C) x y ↔
          ¬ ((x, y) ∈ pairsL t.2.1 ∨ (x, y) ∈ pairsR m t'.2.1 ∨ (x, y) ∈ tails C) := by
        unfold Amod
        rw [mem_union, mem_union]
        tauto
      have h9 := count_one (p := (x, y) ∈ pairsL t.2.1) (q := (x, y) ∈ pairsR m t'.2.1)
        (r := (x, y) ∈ tails C) (fun h => Finset.disjoint_left.1 hd1 h.1 h.2)
        (fun h => Finset.disjoint_left.1 hd2 (mem_union_left _ h.1) h.2)
        (fun h => Finset.disjoint_left.1 hd2 (mem_union_right _ h.1) h.2)
      simp only [hx0, false_and, ite_false, add_zero]
      by_cases h : (x, y) ∈ pairsL t.2.1 ∨ (x, y) ∈ pairsR m t'.2.1 ∨ (x, y) ∈ tails C
      · rw [ite_eq_left h] at h9
        rw [ite_eq_right (fun h' => h8.1 h' h)]; linarith
      · rw [ite_eq_right h] at h9
        rw [ite_eq_left (h8.2 h)]; linarith
  rw [hcnt]
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

end

/-! ### Independent deletions -/

/-- Neighbours `N`, special pairs `J` and centres `C` of tail pairs in the interval `[a, b]`; all pairs have
their ends in `N` and are disjoint. -/
structure Blk (a b : ℤ) (N : Finset ℤ) (J : Finset (ℤ × ℤ)) (C : Finset ℤ) : Prop where
  sub : N ⊆ Icc a b
  pair : PairsIn N (J ∪ tails C)
  lt : ∀ p ∈ J, p.1 < p.2
  disj : Disjoint J (tails C)

theorem tails_union (C C' : Finset ℤ) : tails (C ∪ C') = tails C ∪ tails C' := image_union _ _

theorem card_tails (C : Finset ℤ) : (tails C).card = C.card :=
  card_image_of_injective _ fun a b h => by simp only [Prod.mk.injEq] at h; omega

section

variable {a b a' b' : ℤ} {N N' C C' : Finset ℤ} {J J' : Finset (ℤ × ℤ)}

theorem Blk.centre (h : Blk a b N J C) {k : ℤ} (hk : k ∈ C) : k - 1 ∈ N ∧ k + 1 ∈ N := by
  have h1 : (k - 1, k + 1) ∈ J ∪ tails C := mem_union_right _ (mem_tails.2 ⟨by ring, by simpa using hk⟩)
  exact ⟨h.pair.left _ h1, h.pair.right _ h1⟩

/-- Two blocks in disjoint intervals. -/
theorem Blk.union (h : Blk a b N J C) (h' : Blk a' b' N' J' C') (hb : b < a') (haa : a ≤ a')
    (hbb : b ≤ b') : Blk a b' (N ∪ N') (J ∪ J') (C ∪ C') ∧ (N ∪ N').card = N.card + N'.card ∧
      (C ∪ C').card = C.card + C'.card := by
  have hN : ∀ v ∈ N, ∀ w ∈ N', v < w := fun v hv w hw => by
    have := mem_Icc.1 (h.sub hv); have := mem_Icc.1 (h'.sub hw); omega
  have hNd : Disjoint N N' := Finset.disjoint_left.2 fun v hv hw => lt_irrefl _ (hN v hv v hw)
  have hCd : Disjoint C C' := Finset.disjoint_left.2 fun k hk hk' =>
    lt_irrefl _ (hN _ (h.centre hk).1 _ (h'.centre hk').1)
  have hmem : ∀ p, p ∈ (J ∪ J') ∪ tails (C ∪ C') ↔ p ∈ J ∪ tails C ∨ p ∈ J' ∪ tails C' := fun p => by
    rw [tails_union]; simp only [mem_union]; tauto
  refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, card_union_of_disjoint hNd, card_union_of_disjoint hCd⟩
  · intro v hv
    rcases mem_union.1 hv with hv | hv
    · have := mem_Icc.1 (h.sub hv); exact mem_Icc.2 (by omega)
    · have := mem_Icc.1 (h'.sub hv); exact mem_Icc.2 (by omega)
  · intro p hp
    rcases (hmem p).1 hp with hp | hp <;> [exact h.pair.ne p hp; exact h'.pair.ne p hp]
  · intro p hp
    rcases (hmem p).1 hp with hp | hp
    · exact mem_union_left _ (h.pair.left p hp)
    · exact mem_union_right _ (h'.pair.left p hp)
  · intro p hp
    rcases (hmem p).1 hp with hp | hp
    · exact mem_union_left _ (h.pair.right p hp)
    · exact mem_union_right _ (h'.pair.right p hp)
  · intro p hp q hq hpq
    rcases (hmem p).1 hp with hp | hp <;> rcases (hmem q).1 hq with hq | hq
    · exact h.pair.disj p hp q hq hpq
    · have h1 := hN _ (h.pair.left p hp) _ (h'.pair.left q hq)
      have h2 := hN _ (h.pair.left p hp) _ (h'.pair.right q hq)
      have h3 := hN _ (h.pair.right p hp) _ (h'.pair.left q hq)
      have h4 := hN _ (h.pair.right p hp) _ (h'.pair.right q hq)
      omega
    · have h1 := hN _ (h.pair.left q hq) _ (h'.pair.left p hp)
      have h2 := hN _ (h.pair.left q hq) _ (h'.pair.right p hp)
      have h3 := hN _ (h.pair.right q hq) _ (h'.pair.left p hp)
      have h4 := hN _ (h.pair.right q hq) _ (h'.pair.right p hp)
      omega
    · exact h'.pair.disj p hp q hq hpq
  · intro p hp
    rcases mem_union.1 hp with hp | hp <;> [exact h.lt p hp; exact h'.lt p hp]
  · rw [tails_union, Finset.disjoint_left]
    intro p hp hp'
    rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hp' with hp' | hp'
    · exact Finset.disjoint_left.1 h.disj hp hp'
    · exact lt_irrefl _ (hN _ (h.pair.left p (mem_union_left _ hp)) _
        (h'.pair.left p (mem_union_right _ hp')))
    · exact lt_irrefl _ (hN _ (h.pair.left p (mem_union_right _ hp')) _
        (h'.pair.left p (mem_union_left _ hp)))
    · exact Finset.disjoint_left.1 h'.disj hp hp'

/-- The reflection of a block. -/
theorem Blk.refl (h : Blk a b N J C) (m : ℤ) :
    Blk (m - b) (m - a) (N.image (m - ·)) (reflP m J) (C.image (m - ·)) := by
  have hN : ∀ v, v ∈ N.image (m - ·) ↔ m - v ∈ N := fun v => by
    rw [mem_image]
    exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hv => ⟨_, hv, by ring⟩⟩
  have hC : ∀ v, v ∈ C.image (m - ·) ↔ m - v ∈ C := fun v => by
    rw [mem_image]
    exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hv => ⟨_, hv, by ring⟩⟩
  have hT : ∀ v w, (v, w) ∈ tails (C.image (m - ·)) ↔ (m - w, m - v) ∈ tails C := fun v w => by
    rw [mem_tails, mem_tails, hC]
    constructor
    · rintro ⟨rfl, h2⟩; exact ⟨by ring, by rwa [show m - (v + 2) + 1 = m - (v + 1) by ring]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by rwa [show m - (v + 1) = m - w + 1 by linarith]⟩
  have hmem : ∀ v w, (v, w) ∈ reflP m J ∪ tails (C.image (m - ·)) ↔ (m - w, m - v) ∈ J ∪ tails C :=
    fun v w => by rw [mem_union, mem_union, mem_reflP, hT]
  refine ⟨fun v hv => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have := mem_Icc.1 (h.sub ((hN v).1 hv)); exact mem_Icc.2 (by omega)
  · rintro ⟨v, w⟩ hp; have := h.pair.ne _ ((hmem v w).1 hp); simp only at this ⊢; omega
  · rintro ⟨v, w⟩ hp; exact (hN v).2 (h.pair.right _ ((hmem v w).1 hp))
  · rintro ⟨v, w⟩ hp; exact (hN w).2 (h.pair.left _ ((hmem v w).1 hp))
  · rintro ⟨v, w⟩ hp ⟨v', w'⟩ hq hpq
    have := h.pair.disj _ ((hmem v w).1 hp) _ ((hmem v' w').1 hq) (by simp only at hpq ⊢; omega)
    simp only [Prod.mk.injEq] at this ⊢; omega
  · rintro ⟨v, w⟩ hp; have := h.lt _ (mem_reflP.1 hp); simp only at this ⊢; omega
  · rw [Finset.disjoint_left]
    rintro ⟨v, w⟩ hp hp'
    exact Finset.disjoint_left.1 h.disj (mem_reflP.1 hp) ((hT v w).1 hp')

theorem card_reflect (m : ℤ) (N : Finset ℤ) : (N.image (m - ·)).card = N.card :=
  card_image_of_injective _ fun a b h => by change m - a = m - b at h; omega

theorem card_reflP (m : ℤ) (J : Finset (ℤ × ℤ)) : (reflP m J).card = J.card :=
  card_image_of_injective _ fun a b h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)

/-- **Independent deletions** in the proof of `A1:partial`: if the left set `JL`, the right set `JR` and the tail
pairs can be chosen independently, then all numbers of pairs up to the total number occur. -/
theorem models_of {JL JR : Finset (ℤ × ℤ)} (h : Blk 1 m N (JL ∪ JR) C) (hLR : Disjoint JL JR)
    (hL : JL.card ≤ 2) (hR : JR.card ≤ 2) (h1 : 1 ≤ C.card ∨ JL.card = 1 ∨ JR.card = 1)
    (hav : ∀ (α β : Bool), ∀ C' ⊆ C, IsFlexible (zG m (Amod N
      ((if α then JL else ∅) ∪ (if β then JR else ∅) ∪ tails C'))))
    (e : ℕ) (he : e ≤ JL.card + JR.card + C.card) : Model m N.card e := by
  obtain ⟨α, β, k, hk, hsum⟩ : ∃ (α β : Bool) (k : ℕ), k ≤ C.card ∧
      (if α then JL.card else 0) + (if β then JR.card else 0) + k = e := by
    by_cases e1 : e ≤ C.card
    · exact ⟨false, false, e, e1, by simp⟩
    by_cases e2 : JL.card ≤ e ∧ e ≤ JL.card + C.card
    · exact ⟨true, false, e - JL.card, by omega, by simp; omega⟩
    by_cases e3 : JR.card ≤ e ∧ e ≤ JR.card + C.card
    · exact ⟨false, true, e - JR.card, by omega, by simp; omega⟩
    · exact ⟨true, true, e - JL.card - JR.card, by omega, by simp; omega⟩
  obtain ⟨C', hC', hC'k⟩ := exists_subset_card_eq hk
  let JL' : Finset (ℤ × ℤ) := if α then JL else ∅
  let JR' : Finset (ℤ × ℤ) := if β then JR else ∅
  have hL' : JL' ⊆ JL := by unfold JL'; split_ifs <;> simp
  have hR' : JR' ⊆ JR := by unfold JR'; split_ifs <;> simp
  have hT : tails C' ⊆ tails C := image_subset_image hC'
  have hsub : JL' ∪ JR' ∪ tails C' ⊆ JL ∪ JR ∪ tails C :=
    union_subset_union (union_subset_union hL' hR') hT
  refine ⟨N, JL' ∪ JR' ∪ tails C', h.sub, rfl, ?_, h.pair.mono hsub, fun p hp => ?_, hav α β C' hC'⟩
  · rw [card_union_of_disjoint (Finset.disjoint_of_subset_left (union_subset_union hL' hR')
      (Finset.disjoint_of_subset_right hT h.disj)), card_union_of_disjoint
      (Finset.disjoint_of_subset_left hL' (Finset.disjoint_of_subset_right hR' hLR)), card_tails, hC'k,
      ← hsum]
    unfold JL' JR'
    cases α <;> cases β <;> simp
  · rcases mem_union.1 (hsub hp) with hp | hp
    · exact h.lt p hp
    · obtain ⟨v, w⟩ := p
      have := (mem_tails.1 hp).1
      simp only; omega

end

end Eppdc.Large
