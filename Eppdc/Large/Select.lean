module

public import Eppdc.Large.Avail

/-!
# Choice of the neighbours and of the deleted edges (Proposition `A1:partial`)

`denseTwo_large`: Proposition `A1:partial`, that is, `prop:dense` (ii) for `m ≥ 12`, for `m = 11` and `d ≥ 5`, and
for `m = 10` and `d ≥ 4`.
-/

@[expose] public section

namespace Eppdc.Large

open Finset Sy

variable {m : ℤ} {c : ℕ → ℕ}

/-! ### Lemma `A1:available` with independent deletions -/

/-- The models that are given by Lemma `A1:available` (i). -/
theorem models_N {s : ℕ} {JL JR : List (ℕ × ℕ)} {N C : Finset ℤ} (hm : 10 ≤ m)
    (hL : ∀ J ∈ [JL, []], ∃ t ∈ table10, t.1 = s ∧ t.2.1 = J)
    (hR : ∀ J ∈ [JR, []], ∃ t ∈ table10, t.1 = 0 ∧ t.2.1 = J)
    (hc : ∀ n, c n < 4)
    (hN : ∀ y, 1 ≤ y → y ≤ m →
      (y ∈ N ↔ y ≠ m ∧ ¬ inGrp omB m c y ∧ y ∉ (dset s).map (fun z : ℕ => (z : ℤ))))
    (h : Blk 1 m N (pairsL JL ∪ pairsR m JR) C) (hd : Disjoint (pairsL JL) (pairsR m JR))
    (hC : ∀ k ∈ C, 5 ≤ k ∧ k ≤ m - 5) (h2 : (pairsL JL).card ≤ 2) (h3 : (pairsL JR).card ≤ 2)
    (h1 : 1 ≤ C.card ∨ (pairsL JL).card = 1 ∨ (pairsL JR).card = 1) (e : ℕ)
    (he : e ≤ (pairsL JL).card + (pairsL JR).card + C.card) : Model m N.card e := by
  have hcR : (pairsR m JR).card = (pairsL JR).card := card_reflP m _
  refine models_of h hd h2 (by omega) (by omega) (fun α β C' hC' => ?_) e (by omega)
  obtain ⟨t, ht, rfl, ht1⟩ := hL (if α then JL else []) (by cases α <;> simp)
  obtain ⟨t', ht', h0, ht1'⟩ := hR (if β then JR else []) (by cases β <;> simp)
  have e1 : (if α then pairsL JL else ∅) = pairsL t.2.1 := by rw [ht1]; cases α <;> rfl
  have e2 : (if β then pairsR m JR else ∅) = pairsR m t'.2.1 := by rw [ht1']; cases β <;> rfl
  have s1 : pairsL t.2.1 ⊆ pairsL JL := by rw [← e1]; split_ifs <;> simp
  have s2 : pairsR m t'.2.1 ⊆ pairsR m JR := by rw [← e2]; split_ifs <;> simp
  have hT : tails C' ⊆ tails C := image_subset_image hC'
  rw [e1, e2]
  exact avail_N hm ht ht' h0 hc hN h.sub
    (h.pair.mono (union_subset_union (union_subset_union s1 s2) hT))
    (Finset.disjoint_of_subset_left s1 (Finset.disjoint_of_subset_right s2 hd))
    (Finset.disjoint_of_subset_left (union_subset_union s1 s2) (Finset.disjoint_of_subset_right hT h.disj))
    fun k hk => hC k (hC' hk)

theorem table12_J : ∀ t ∈ table12, okJ t.2.1 = true ∧ t.1.Nodup ∧ ∀ z ∈ t.1, 2 ≤ z ∧ z ≤ 10 := by
  decide

/-- The models that are given by Lemma `A1:available` (ii). -/
theorem models_L {Z : List ℕ} {JL JR : List (ℕ × ℕ)} {N C : Finset ℤ} (hm : 12 ≤ m)
    (hL : ∀ J ∈ [JL, []], ∃ t ∈ table12, t.1 = Z ∧ t.2.1 = J)
    (hR : ∀ J ∈ [JR, []], ∃ t ∈ table10, t.1 = 0 ∧ t.2.1 = J)
    (hc : ∀ n, c n < 2)
    (hN : ∀ y, 1 ≤ y → y ≤ m →
      (y ∈ N ↔ y = 1 ∨ inGrp adB m c y ∨ y ∈ Z.map (fun z : ℕ => (z : ℤ))))
    (h : Blk 1 m N (pairsL JL ∪ pairsR m JR) C) (hd : Disjoint (pairsL JL) (pairsR m JR))
    (hC : ∀ k ∈ C, 6 ≤ k ∧ k ≤ m - 5) (h2 : (pairsL JL).card ≤ 2) (h3 : (pairsL JR).card ≤ 2)
    (h1 : 1 ≤ C.card ∨ (pairsL JL).card = 1 ∨ (pairsL JR).card = 1) (e : ℕ)
    (he : e ≤ (pairsL JL).card + (pairsL JR).card + C.card) : Model m N.card e := by
  have hcR : (pairsR m JR).card = (pairsL JR).card := card_reflP m _
  refine models_of h hd h2 (by omega) (by omega) (fun α β C' hC' => ?_) e (by omega)
  obtain ⟨t, ht, rfl, ht1⟩ := hL (if α then JL else []) (by cases α <;> simp)
  obtain ⟨t', ht', h0, ht1'⟩ := hR (if β then JR else []) (by cases β <;> simp)
  have e1 : (if α then pairsL JL else ∅) = pairsL t.2.1 := by rw [ht1]; cases α <;> rfl
  have e2 : (if β then pairsR m JR else ∅) = pairsR m t'.2.1 := by rw [ht1']; cases β <;> rfl
  have s1 : pairsL t.2.1 ⊆ pairsL JL := by rw [← e1]; split_ifs <;> simp
  have s2 : pairsR m t'.2.1 ⊆ pairsR m JR := by rw [← e2]; split_ifs <;> simp
  have hT : tails C' ⊆ tails C := image_subset_image hC'
  obtain ⟨o1, o2, o3⟩ := table12_J t ht
  rw [e1, e2]
  exact avail_L hm (isRow12_of_mem ht) o1 o2 o3 ht' h0 hc hN h.sub
    (h.pair.mono (union_subset_union (union_subset_union s1 s2) hT))
    (Finset.disjoint_of_subset_left s1 (Finset.disjoint_of_subset_right s2 hd))
    (Finset.disjoint_of_subset_left (union_subset_union s1 s2) (Finset.disjoint_of_subset_right hT h.disj))
    fun k hk => hC k (hC' hk)

/-! ### Blocks -/

section

variable {a b a' b' : ℤ} {N N' C C' : Finset ℤ} {J J' : Finset (ℤ × ℤ)}

/-- A form of `Blk` that can be checked by evaluation. -/
theorem Blk.of_dec (h : N ⊆ Icc a b ∧ (∀ p ∈ J ∪ tails C, p.1 ≠ p.2 ∧ p.1 ∈ N ∧ p.2 ∈ N ∧
    ∀ q ∈ J ∪ tails C, (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) → p = q) ∧
    (∀ p ∈ J, p.1 < p.2) ∧ Disjoint J (tails C)) : Blk a b N J C :=
  ⟨h.1, ⟨fun p hp => (h.2.1 p hp).1, fun p hp => (h.2.1 p hp).2.1, fun p hp => (h.2.1 p hp).2.2.1,
    fun p hp => (h.2.1 p hp).2.2.2⟩, h.2.2.1, h.2.2.2⟩

theorem Blk.widen (h : Blk a b N J C) (ha : a' ≤ a) (hb : b ≤ b') : Blk a' b' N J C :=
  ⟨fun v hv => by have := mem_Icc.1 (h.sub hv); exact mem_Icc.2 (by omega), h.pair, h.lt, h.disj⟩

theorem Blk.disjJ (h : Blk a b N J C) (h' : Blk a' b' N' J' C') (hb : b < a') : Disjoint J J' :=
  Finset.disjoint_left.2 fun p hp hp' => by
    have h1 := mem_Icc.1 (h.sub (h.pair.left p (mem_union_left _ hp)))
    have h2 := mem_Icc.1 (h'.sub (h'.pair.left p (mem_union_left _ hp')))
    omega

/-- The translation of a block without special pairs. -/
theorem Blk.shift (h : Blk a b N ∅ C) (s : ℤ) :
    Blk (s + a) (s + b) (N.image (s + ·)) ∅ (C.image (s + ·)) := by
  have h1 := (h.refl 0).refl s
  have h2 : ∀ M : Finset ℤ, (M.image (0 - ·)).image (s - ·) = M.image (s + ·) := fun M => by
    rw [image_image]; congr 1; funext v; simp
  rw [h2, h2] at h1
  have h3 : reflP s (reflP 0 ∅) = ∅ := rfl
  rw [h3] at h1
  simpa using h1

theorem card_shift (s : ℤ) (N : Finset ℤ) : (N.image (s + ·)).card = N.card :=
  card_image_of_injective _ fun a b h => by simpa using h

end

/-- The union of the sets `f 0, …, f (t - 1)`. -/
def gU (f : ℕ → Finset ℤ) : ℕ → Finset ℤ
  | 0 => ∅
  | t + 1 => gU f t ∪ f t

theorem mem_gU {f : ℕ → Finset ℤ} {t : ℕ} {v : ℤ} : v ∈ gU f t ↔ ∃ n < t, v ∈ f n := by
  induction t with
  | zero => simp [gU]
  | succ t ih =>
    rw [gU, mem_union, ih]
    constructor
    · rintro (⟨n, hn, h⟩ | h) <;> [exact ⟨n, by omega, h⟩; exact ⟨t, by omega, h⟩]
    · rintro ⟨n, hn, h⟩
      by_cases h1 : n = t
      · exact Or.inr (h1 ▸ h)
      · exact Or.inl ⟨n, by omega, h⟩

/-- Blocks in consecutive complete groups. -/
theorem blk_groups {fN fC : ℕ → Finset ℤ} (hf : ∀ n : ℕ, Blk (4 * n + 11) (4 * n + 14) (fN n) ∅ (fC n)) (t : ℕ) :
    Blk 11 (4 * t + 10) (gU fN t) ∅ (gU fC t) ∧ (gU fN t).card = ∑ n ∈ range t, (fN n).card ∧
      (gU fC t).card = ∑ n ∈ range t, (fC n).card := by
  induction t with
  | zero => exact ⟨Blk.of_dec ⟨by simp [gU], by simp [gU, tails], by simp, by simp⟩, rfl, rfl⟩
  | succ t ih =>
    have h := ih.1.union (hf t) (by omega) (by omega) (by omega)
    rw [union_empty] at h
    refine ⟨?_, ?_, ?_⟩
    · have := h.1
      rwa [show 4 * (t : ℤ) + 14 = 4 * ((t + 1 : ℕ) : ℤ) + 10 by push_cast; ring] at this
    · rw [gU, h.2.1, ih.2.1, sum_range_succ]
    · rw [gU, h.2.2, ih.2.2, sum_range_succ]

theorem sum_two_values (k t a u v : ℕ) (hk : k ≤ t) (ha : a = k) :
    ∑ n ∈ range t, (if n < a then u else v) = k * u + (t - k) * v := by
  subst ha
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [sum_range_add, sum_congr rfl fun n hn => ite_eq_left (mem_range.1 hn),
    sum_congr rfl fun n (_ : n ∈ range r) => ite_eq_right (by omega : ¬ a + n < a)]
  simp

/-! ### At most three neighbours -/

theorem mem_zero_table10 : ∀ J ∈ [([] : List (ℕ × ℕ)), []], ∃ t ∈ table10, t.1 = 0 ∧ t.2.1 = J := by decide

/-- One graph with a leaf for the numbers `d ≤ 3`, for a given row with a boundary with twelve words. -/
theorem model_row {t : List ℕ × List (ℕ × ℕ) × Groups} (hm : 12 ≤ m) (ht : IsRow12 t)
    (hJ : okJ t.2.1 = true) (hZ : t.1.Nodup) (hZ2 : ∀ z ∈ t.1, 2 ≤ z ∧ z ≤ 10)
    {N : Finset ℤ} (hN : N = insert 1 (t.1.map (fun z : ℕ => (z : ℤ))).toFinset)
    (h : Blk 1 10 N (pairsL t.2.1) ∅) : Model m N.card (pairsL t.2.1).card := by
  have h' := h.widen (a' := 1) (b' := m) le_rfl (by omega)
  have e1 : pairsR m table10_0.2.1 = ∅ := rfl
  have e2 : tails ∅ = ∅ := rfl
  have h3 := h'.pair
  rw [e2, union_empty] at h3
  have key := avail_L (c := fun _ => 0) (N := N) (C := ∅) hm ht hJ hZ hZ2 table10_0_mem rfl
    (fun _ => by norm_num) (fun y h1 h2 => by
      have h4 : ¬ inGrp adB m (fun _ => 0) y := by
        rintro ⟨-, -, h⟩; simp [adB] at h
      rw [hN, mem_insert, List.mem_toFinset]; tauto) h'.sub
    (by rw [e1, e2, union_empty, union_empty]; exact h3) (by rw [e1]; simp) (by rw [e2]; simp) (by simp)
  rw [e1, e2, union_empty, union_empty] at key
  exact ⟨N, _, h'.sub, rfl, rfl, h3, h.lt, key⟩

/-- The case "At most three neighbours" in the proof of `A1:partial`. -/
theorem model_le_three (hm : 12 ≤ m) (d e : ℕ) (hd : 1 ≤ d) (hd3 : d ≤ 3) (he : 2 * e ≤ d) :
    Model m d e := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (d = 1 ∧ e = 0) ∨ (d = 2 ∧ e = 0) ∨ (d = 2 ∧ e = 1) ∨ (d = 3 ∧ e = 0) ∨ (d = 3 ∧ e = 1) := by omega
  · exact model_row (t := table12_0) (N := {1}) hm (isRow12_of_mem table12_0_mem) (by decide) (by decide)
      (by decide) (by decide) (Blk.of_dec (by decide))
  · refine ⟨{1, m - 1}, ∅, ?_, card_pair (by omega), rfl, ⟨by simp, by simp, by simp, by simp⟩, by simp, ?_⟩
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      exact mem_Icc.2 (by omega)
    · have h := (extra_flexible hm).isFlexible
      have e1 : (fun x y : ℤ => x = 0 → y = 1 ∨ y = m - 1) = Amod {1, m - 1} ∅ := by
        funext x y; simp [Amod]
      rwa [e1] at h
  · exact model_row (t := smallRow1) (N := {1, 3}) hm isRow12_small1 (by decide) (by decide)
      (by decide) (by decide) (Blk.of_dec (by decide))
  · exact model_row (t := table12_1) (N := {1, 6, 7}) hm (isRow12_of_mem (by decide)) (by decide) (by decide)
      (by decide) (by decide) (Blk.of_dec (by decide))
  · exact model_row (t := smallRow2) (N := {1, 2, 3}) hm isRow12_small2 (by decide) (by decide)
      (by decide) (by decide) (Blk.of_dec (by decide))

/-! ### The case `4 ≤ d ≤ 7 + 2g` -/

/-- Table `A1:lowdegree`: the set `Z`, the left set and the centres of the tail pairs, for `m ≥ 13`. -/
def lowZ : ℕ → List ℕ
  | 4 => [6, 7, 8]
  | 5 => [6, 7, 8, 9]
  | 6 => [5, 6, 7, 8, 9]
  | _ => [4, 5, 6, 7, 8, 9]
@[inherit_doc lowZ] def lowJ : ℕ → List (ℕ × ℕ)
  | 4 => [(1, 7)]
  | 5 => []
  | _ => [(1, 5)]
@[inherit_doc lowZ] def lowC : ℕ → Finset ℤ
  | 4 => {7}
  | _ => {7, 8}
/-- The neighbours in Table `A1:lowdegree`. -/
def lowN (k : ℕ) : Finset ℤ := insert 1 ((lowZ k).map (fun z : ℕ => (z : ℤ))).toFinset

theorem low_rows : ∀ k < 8, 4 ≤ k → ∀ J ∈ [lowJ k, []], ∃ t ∈ table12, t.1 = lowZ k ∧ t.2.1 = J := by
  decide

theorem low_blk (k : ℕ) (h4 : 4 ≤ k) (h8 : k < 8) : Blk 1 10 (lowN k) (pairsL (lowJ k)) (lowC k) := by
  interval_cases k <;> exact Blk.of_dec (by decide)

theorem low_card : ∀ k < 8, 4 ≤ k → (lowN k).card = k ∧ (pairsL (lowJ k)).card + (lowC k).card = k / 2 ∧
    (pairsL (lowJ k)).card ≤ 1 ∧ 1 ≤ (lowC k).card ∧ ∀ v ∈ lowC k, 6 ≤ v ∧ v ≤ 8 := by decide

/-- The neighbours and the centre in a selected complete group. -/
def selN (n : ℕ) : Finset ℤ := ({11, 13} : Finset ℤ).image (4 * (n : ℤ) + ·)
@[inherit_doc selN] def selC (n : ℕ) : Finset ℤ := ({12} : Finset ℤ).image (4 * (n : ℤ) + ·)

theorem sel_blk (n : ℕ) : Blk (4 * n + 11) (4 * n + 14) (selN n) ∅ (selC n) :=
  (Blk.of_dec (a := 11) (b := 14) (N := {11, 13}) (J := ∅) (C := {12}) (by decide)).shift _

theorem mem_selN {n : ℕ} {v : ℤ} : v ∈ selN n ↔ v = 4 * n + 11 ∨ v = 4 * n + 13 := by simp [selN]

/-- The selection of the first `t` complete groups. -/
def selc (t n : ℕ) : ℕ := if n < t then 1 else 0

theorem inGrp_sel {t : ℕ} (ht : t ≤ grp m) (y : ℤ) :
    inGrp adB m (selc t) y ↔ ∃ n < t, y = 4 * (n : ℤ) + 11 ∨ y = 4 * n + 13 := by
  unfold inGrp selc adB
  constructor
  · rintro ⟨h1, h2, h3⟩
    split_ifs at h3 with h4
    · refine ⟨_, h4, ?_⟩
      simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, beq_iff_eq] at h3
      omega
    · simp at h3
  · rintro ⟨n, hn, h⟩
    have h1 : ((y - 11) / 4).toNat = n := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [h1, ite_eq_left hn]
    simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, beq_iff_eq]
    omega

theorem low_mem {k t : ℕ} (ht : t ≤ grp m) (y : ℤ) : y ∈ lowN k ∪ gU selN t ↔
    y = 1 ∨ inGrp adB m (selc t) y ∨ y ∈ (lowZ k).map (fun z : ℕ => (z : ℤ)) := by
  rw [mem_union, lowN, mem_insert, List.mem_toFinset, mem_gU, inGrp_sel ht]
  simp only [mem_selN]
  exact or_assoc.trans (or_congr_right or_comm)

/-- The case `4 ≤ d ≤ 7 + 2g` and `m ≥ 13` in the proof of `A1:partial`. -/
theorem model_low (hm : 13 ≤ m) (d e : ℕ) (h4 : 4 ≤ d) (hd : d ≤ 7 + 2 * grp m) (he : 2 * e ≤ d) :
    Model m d e := by
  obtain ⟨k, t, hk4, hk8, ht, hdk⟩ : ∃ k t : ℕ, 4 ≤ k ∧ k < 8 ∧ t ≤ grp m ∧ d = k + 2 * t := by
    by_cases h : (d - 4) / 2 ≤ grp m
    · exact ⟨d - 2 * ((d - 4) / 2), (d - 4) / 2, by omega, by omega, h, by omega⟩
    · exact ⟨d - 2 * grp m, grp m, by omega, by omega, le_rfl, by omega⟩
  have hgm : 4 * (grp m : ℤ) + 11 ≤ m := by unfold grp; omega
  obtain ⟨c1, c2, c3, c4, c5⟩ := low_card k hk8 hk4
  have hb := low_blk k hk4 hk8
  have hcN : ∀ t, (gU selN t).card = 2 * t := fun t => by
    rw [(blk_groups sel_blk t).2.1, sum_congr rfl fun n _ => show (selN n).card = 2 from card_shift _ _]
    simp; ring
  have hcC : ∀ t, (gU selC t).card = t := fun t => by
    rw [(blk_groups sel_blk t).2.2, sum_congr rfl fun n _ => show (selC n).card = 1 from card_shift _ _]
    simp
  have hCr : ∀ t : ℕ, ∀ v ∈ gU selC t, 12 ≤ v ∧ v ≤ 4 * (t : ℤ) + 8 := fun t v hv => by
    obtain ⟨n, hn, h⟩ := mem_gU.1 hv
    have : v = 4 * n + 12 := by simpa [selC] using h
    omega
  by_cases hR : t = 0 ∨ 4 * (t : ℤ) + 8 ≤ m - 5
  · -- all selected groups have tail pairs
    have hu := hb.union (blk_groups sel_blk t).1 (by omega) (by omega)
      (by omega : (10 : ℤ) ≤ 4 * t + 10)
    have key := models_L (c := selc t) (Z := lowZ k) (JL := lowJ k) (JR := []) (e := e) (by omega)
      (low_rows k hk8 hk4) mem_zero_table10 (fun n => by unfold selc; split_ifs <;> norm_num)
      (fun y _ _ => low_mem ht y) (hu.1.widen le_rfl (by omega)) (by simp [pairsR, pairsL, reflP])
      (fun v hv => by
        rcases mem_union.1 hv with hv | hv
        · have := c5 v hv; omega
        · have := hCr t v hv; omega) (by omega) (by simp [pairsL])
      (by rw [hu.2.2]; omega) (by
        rw [hu.2.2, hcC]
        have : (pairsL []).card = 0 := rfl
        omega)
    rwa [hu.2.1, c1, hcN, ← hdk] at key
  · -- the pair `SU` of the last group is a right set
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hu := hb.union (blk_groups sel_blk t).1 (by omega) (by omega)
      (by omega : (10 : ℤ) ≤ 4 * t + 10)
    rw [union_empty] at hu
    have main : ∀ JR : List (ℕ × ℕ), (∀ J ∈ [JR, []], ∃ t ∈ table10, t.1 = 0 ∧ t.2.1 = J) →
        pairsR m JR = {(4 * (t : ℤ) + 11, 4 * (t : ℤ) + 13)} → (pairsL JR).card = 1 → Model m d e := by
      intro JR h1 h2 h3
      have hl : Blk (4 * t + 11) m (selN t) (pairsR m JR) ∅ := by
        rw [h2]
        refine Blk.of_dec ⟨fun v hv => ?_, ?_, ?_, by simp [tails]⟩
        · have := mem_selN.1 hv; exact mem_Icc.2 (by omega)
        · simp [tails, mem_selN]
        · simp
      have hu2 := hu.1.union hl (by omega) (by omega) (by omega)
      have hNe : lowN k ∪ gU selN t ∪ selN t = lowN k ∪ gU selN (t + 1) := by rw [gU, union_assoc]
      rw [hNe] at hu2
      have key := models_L (c := selc (t + 1)) (Z := lowZ k) (JL := lowJ k) (JR := JR) (e := e) (by omega)
        (low_rows k hk8 hk4) h1 (fun n => by unfold selc; split_ifs <;> norm_num)
        (fun y _ _ => low_mem ht y) hu2.1 (hb.disjJ hl (by omega))
        (fun v hv => by
          rw [union_empty] at hv
          rcases mem_union.1 hv with hv | hv
          · have := c5 v hv; omega
          · have := hCr t v hv; omega) (by omega) (by omega)
        (by omega) (by
          rw [hu2.2.2, hu.2.2, hcC, h3, card_empty]; omega)
      have hc2 : (lowN k ∪ gU selN (t + 1)).card = d := by
        rw [← hNe, card_union_of_disjoint, hu.2.1, c1, hcN, show (selN t).card = 2 from card_shift _ _]
        · omega
        · exact Finset.disjoint_left.2 fun v hv hv' => by
            have := mem_Icc.1 (hu.1.sub hv); have := mem_selN.1 hv'; omega
      rwa [hc2] at key
    push_cast at hR
    have h5 : m = 4 * (t : ℤ) + 15 ∨ m = 4 * (t : ℤ) + 16 := by omega
    rcases h5 with h5 | h5
    · refine main [(2, 4)] (by decide) ?_ rfl
      ext ⟨v, w⟩
      rw [pairsR, mem_reflP]; simp [pairsL]; omega
    · refine main [(3, 5)] (by decide) ?_ rfl
      ext ⟨v, w⟩
      rw [pairsR, mem_reflP]; simp [pairsL]; omega

/-- The case `4 ≤ d ≤ 7` and `m = 12` in the proof of `A1:partial`. -/
theorem model_twelve (d e : ℕ) (h4 : 4 ≤ d) (h7 : d < 8) (he : 2 * e ≤ d) : Model 12 d e := by
  have hin : ∀ y, ¬ inGrp adB 12 (fun _ => 0) y := fun y h => by have := h.2.2; simp [adB] at this
  have hN : ∀ k, ∀ y : ℤ, y ∈ lowN k ↔ y = 1 ∨ inGrp adB 12 (fun _ => 0) y ∨
      y ∈ (lowZ k).map (fun z : ℕ => (z : ℤ)) := fun k y => by
    rw [lowN, mem_insert, List.mem_toFinset]
    have := hin y; tauto
  by_cases h : d = 4
  · subst h
    exact models_L (c := fun _ => 0) (Z := lowZ 4) (JL := lowJ 4) (JR := []) (N := lowN 4) (C := {7}) le_rfl
      (by decide) (by decide) (fun _ => by norm_num) (fun y _ _ => hN 4 y) (Blk.of_dec (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) e
      (le_trans (by omega : e ≤ 2) (by decide))
  · have key := fun h1 h2 h3 h4 h5 h6 h7 => models_L (m := 12) (c := fun _ => 0) (Z := lowZ d)
      (JL := lowJ d) (JR := [(3, 5)]) (N := lowN d) (C := {7}) le_rfl h1 (by decide)
      (fun _ => by norm_num) (fun y _ _ => hN d y) h2 h3 (by decide) h4 h5 h6 e h7
    have hcd := low_card d h7 h4
    interval_cases d
    · omega
    · exact key (by decide) (Blk.of_dec (by decide)) (by decide) (by decide) (by decide) (by decide)
        (le_trans (by omega : e ≤ 2) (by decide))
    · exact key (by decide) (Blk.of_dec (by decide)) (by decide) (by decide) (by decide) (by decide)
        (le_trans (by omega : e ≤ 3) (by decide))
    · exact key (by decide) (Blk.of_dec (by decide)) (by decide) (by decide) (by decide) (by decide)
        (le_trans (by omega : e ≤ 3) (by decide))

/-! ### The case `d ≥ 2g + 8` -/

/-- Table `A1:firstten`: the left set and the centres of the tail pairs. -/
def firJ : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 3), (2, 5)]
  | 1 => [(1, 3)]
  | _ => [(1, 5)]
@[inherit_doc firJ] def firC : ℕ → Finset ℤ
  | 0 => {5, 8, 9}
  | 1 => {5, 8, 9}
  | 2 => {5, 8, 9}
  | _ => {8, 9}
/-- The neighbours in Table `A1:firstten`. -/
def firN (s : ℕ) : Finset ℤ := (Icc 1 10).filter fun y => y ∉ (dset s).map (fun z : ℕ => (z : ℤ))

theorem fir_rows : ∀ s < 5, ∀ J ∈ [firJ s, []], ∃ t ∈ table10, t.1 = s ∧ t.2.1 = J := by decide

theorem fir_blk (s : ℕ) (hs : s < 5) : Blk 1 10 (firN s) (pairsL (firJ s)) (firC s) := by
  interval_cases s <;> exact Blk.of_dec (by decide)

theorem fir_card : ∀ s < 5, (firN s).card = 10 - s ∧
    (pairsL (firJ s)).card + (firC s).card = (10 - s) / 2 ∧ (pairsL (firJ s)).card ≤ 2 ∧
    1 ≤ (firC s).card ∧ ∀ v ∈ firC s, 5 ≤ v ∧ v ≤ 9 := by decide

/-- The neighbours and the centres in a complete group, with (`b = true`) or without the omission of `0S`
and `0U`. -/
def omiN (b : Bool) (n : ℕ) : Finset ℤ :=
  (if b then ({12, 14} : Finset ℤ) else {11, 12, 13, 14}).image (4 * (n : ℤ) + ·)
@[inherit_doc omiN] def omiC (b : Bool) (n : ℕ) : Finset ℤ :=
  (if b then ({13} : Finset ℤ) else {12, 13}).image (4 * (n : ℤ) + ·)

theorem omi_blk (b : Bool) (n : ℕ) : Blk (4 * n + 11) (4 * n + 14) (omiN b n) ∅ (omiC b n) := by
  cases b
  · exact (Blk.of_dec (a := 11) (b := 14) (N := {11, 12, 13, 14}) (J := ∅) (C := {12, 13})
      (by decide)).shift _
  · exact (Blk.of_dec (a := 11) (b := 14) (N := {12, 14}) (J := ∅) (C := {13}) (by decide)).shift _

theorem omi_card (b : Bool) (n : ℕ) : (omiN b n).card = (if b then 2 else 4) ∧
    (omiC b n).card = if b then 1 else 2 := by
  unfold omiN omiC
  rw [card_shift, card_shift]
  cases b <;> decide

set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
theorem mem_omiN {b : Bool} {n : ℕ} {v : ℤ} : v ∈ omiN b n ↔
    v = 4 * n + 12 ∨ v = 4 * n + 14 ∨ b = false ∧ (v = 4 * n + 11 ∨ v = 4 * n + 13) := by
  cases b <;> simp [omiN] <;> omega

/-- Table `A1:lastten`: the number `q`, the row of Table `A1:Ngroup` in the last complete group, the
neighbours, the right set and the centres of the tail pairs, all before the reflection. -/
def lastRow : ℕ → ℕ × ℕ × Finset ℤ × List (ℕ × ℕ) × Finset ℤ
  | 0 => (4, 0, {1, 2, 3, 4}, [(1, 3), (2, 4)], ∅)
  | 1 => (5, 1, {1, 2, 3, 4}, [(1, 3), (2, 4)], ∅)
  | 2 => (5, 0, {1, 2, 3, 4, 5}, [(1, 3), (2, 4)], ∅)
  | 3 => (6, 2, {1, 2, 3, 5}, [(1, 3), (2, 5)], ∅)
  | 4 => (6, 0, {1, 2, 3, 4, 5, 6}, [(1, 3), (2, 5)], {5})
  | 5 => (7, 3, {1, 2, 3, 4}, [(1, 3), (2, 4)], ∅)
  | 6 => (7, 1, {1, 2, 3, 4, 5, 6}, [(1, 3), (2, 5)], {5})
  | _ => (7, 0, {1, 2, 3, 4, 5, 6, 7}, [(1, 3), (2, 5)], {5})

/-- The number of the neighbours in a row of Table `A1:lastten`. -/
def lastNum (i : ℕ) : ℕ := (lastRow i).2.2.1.card

theorem last_blk (i : ℕ) (hi : i < 8) :
    Blk 1 (lastRow i).1 (lastRow i).2.2.1 (pairsL (lastRow i).2.2.2.1) (lastRow i).2.2.2.2 := by
  interval_cases i <;> exact Blk.of_dec (by decide)

theorem last_ok : ∀ i < 8, (∀ J ∈ [(lastRow i).2.2.2.1, []], ∃ t ∈ table10, t.1 = 0 ∧ t.2.1 = J) ∧
    (pairsL (lastRow i).2.2.2.1).card = 2 ∧ 2 + (lastRow i).2.2.2.2.card = lastNum i / 2 ∧
    (∀ v ∈ (lastRow i).2.2.2.2, v = 5) ∧ (lastRow i).2.1 < 4 ∧ 4 ≤ (lastRow i).1 ∧ (lastRow i).1 < 8 := by
  decide

/-- The omissions in the last complete group: the offset of the vertex `m - b` in the group is `q - b`. -/
theorem last_omit : ∀ i < 8, ∀ b ≤ (lastRow i).1, ((b : ℤ) ∈ (lastRow i).2.2.1 ↔
    b ≠ 0 ∧ ¬ ((lastRow i).1 - b < 4 ∧ omB (lastRow i).2.1 ((lastRow i).1 - b) = true)) := by decide

/-- The omissions in the complete groups: `0S` and `0U` in the first `a` groups, and the row `r` in the
last one. -/
def omc (a g r n : ℕ) : ℕ := if n < a then 2 else if n + 1 = g then r else 0

/-- The case `2g + 8 ≤ d ≤ m - 1` and `m ≥ 15`, for a choice of the parameters. -/
theorem model_high_row {g s a i : ℕ} (hs : s < 5) (hi : i < 8) (ha : a ≤ g)
    (hm : m = 4 * (g : ℤ) + 11 + (lastRow i).1) (e : ℕ)
    (he : e ≤ (10 - s) / 2 + (a + 2 * (g - a)) + lastNum i / 2) :
    Model m ((10 - s) + (2 * a + 4 * (g - a)) + lastNum i) e := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := last_ok i hi
  obtain ⟨f1, f2, f3, f4, f5⟩ := fir_card s hs
  have hg : grp m = g + 1 := by unfold grp; omega
  let fN : ℕ → Finset ℤ := fun n => omiN (decide (n < a)) n
  let fC : ℕ → Finset ℤ := fun n => omiC (decide (n < a)) n
  have hG := blk_groups (fN := fN) (fC := fC) (fun n => omi_blk _ n) g
  have hGN : (gU fN g).card = 2 * a + 4 * (g - a) := by
    rw [hG.2.1, sum_congr rfl fun n _ => show (fN n).card = if n < a then 2 else 4 by
      rw [(omi_card _ n).1]; simp, sum_two_values a g a 2 4 ha rfl]; ring
  have hGC : (gU fC g).card = a + 2 * (g - a) := by
    rw [hG.2.2, sum_congr rfl fun n _ => show (fC n).card = if n < a then 1 else 2 by
      rw [(omi_card _ n).2]; simp, sum_two_values a g a 1 2 ha rfl]; ring
  have hu := (fir_blk s hs).union hG.1 (by omega) (by omega) (by omega : (10 : ℤ) ≤ 4 * g + 10)
  rw [union_empty] at hu
  have hl := (last_blk i hi).refl m
  have hu2 := hu.1.union hl (by omega) (by omega) (by omega)
  have hGr : ∀ v ∈ gU fC g, 12 ≤ v ∧ v ≤ 4 * (g : ℤ) + 9 := fun v hv => by
    obtain ⟨n, hn, h⟩ := mem_gU.1 hv
    have : v = 4 * n + 12 ∨ v = 4 * n + 13 := by
      change v ∈ omiC _ n at h
      unfold omiC at h
      split_ifs at h <;> simp at h <;> omega
    omega
  have key := models_N (c := omc a (g + 1) (lastRow i).2.1) (s := s) (JL := firJ s)
    (JR := (lastRow i).2.2.2.1) (e := e) (by omega) (fir_rows s hs) l1
    (fun n => by unfold omc; split_ifs <;> first | exact l5 | norm_num)
    (fun y hy hy' => ?_) (hu2.1.widen le_rfl (by omega)) (hu.1.disjJ hl (by omega))
    (fun v hv => by
      rcases mem_union.1 hv with hv | hv
      · rcases mem_union.1 hv with hv | hv
        · have := f5 v hv; omega
        · have := hGr v hv; omega
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
        have := l4 w hw; omega) f3 (by omega)
    (by rw [hu2.2.2, hu.2.2]; omega) (by rw [hu2.2.2, hu.2.2, card_reflect, hGC]; omega)
  · rwa [hu2.2.1, hu.2.1, card_reflect, f1, hGN] at key
  · -- the neighbours of `0`
    have hlow : y ∈ (dset s).map (fun z : ℕ => (z : ℤ)) → y ≤ 10 := by
      have : ∀ s < 5, ∀ z ∈ dset s, z ≤ 10 := by decide
      intro h
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
      have := this s hs z hz; omega
    rw [mem_union, mem_union, firN, mem_filter, mem_Icc, mem_gU]
    have hlastmem : y ∈ (lastRow i).2.2.1.image (m - ·) ↔ m - y ∈ (lastRow i).2.2.1 := by
      rw [mem_image]
      exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun h => ⟨_, h, by ring⟩⟩
    rw [hlastmem]
    have hlastr : m - y ∈ (lastRow i).2.2.1 → 4 * (g : ℤ) + 11 ≤ y := fun h => by
      have := mem_Icc.1 ((last_blk i hi).sub h); omega
    have hmid : ∀ n < g, y ∈ fN n → 4 * (n : ℤ) + 11 ≤ y ∧ y ≤ 4 * n + 14 := fun n _ h =>
      mem_Icc.1 ((omi_blk _ n).sub h)
    by_cases h1 : y ≤ 10
    · have h2 : ¬ inGrp omB m (omc a (g + 1) (lastRow i).2.1) y := fun h => by have := h.1; omega
      constructor
      · rintro ((h | ⟨n, hn, h⟩) | h)
        · exact ⟨by omega, h2, h.2⟩
        · have := hmid n hn h; omega
        · have := hlastr h; omega
      · exact fun h => Or.inl (Or.inl ⟨⟨hy, h1⟩, h.2.2⟩)
    have h2 : y ∉ (dset s).map (fun z : ℕ => (z : ℤ)) := fun h => h1 (hlow h)
    by_cases h3 : y ≤ 4 * (g : ℤ) + 10
    · have h4 : ((y - 11) / 4).toNat < g := by omega
      have h5 : inGrp omB m (omc a (g + 1) (lastRow i).2.1) y ↔
          ((y - 11) / 4).toNat < a ∧ (((y - 11) % 4).toNat = 0 ∨ ((y - 11) % 4).toNat = 2) := by
        unfold inGrp omc
        constructor
        · rintro ⟨-, -, h⟩
          split_ifs at h with h6 h7
          · exact ⟨h6, by simpa [omB] using h⟩
          · omega
          · simp [omB] at h
        · rintro ⟨h6, h7⟩
          refine ⟨by omega, by omega, ?_⟩
          rw [ite_eq_left h6]; simpa [omB] using h7
      rw [h5]
      constructor
      · rintro ((h | ⟨n, hn, h⟩) | h)
        · omega
        · have h6 := mem_omiN.1 h
          rw [decide_eq_false_iff_not] at h6
          exact ⟨by omega, by omega, h2⟩
        · have := hlastr h; omega
      · rintro ⟨h6, h7, -⟩
        refine Or.inl (Or.inr ⟨((y - 11) / 4).toNat, h4, mem_omiN.2 ?_⟩)
        rw [decide_eq_false_iff_not]
        omega
    · obtain ⟨b, hb⟩ : ∃ b : ℕ, m - y = b := ⟨(m - y).toNat, by omega⟩
      have h4 := last_omit i hi b (by omega)
      have h5 : inGrp omB m (omc a (g + 1) (lastRow i).2.1) y ↔
          (lastRow i).1 - b < 4 ∧ omB (lastRow i).2.1 ((lastRow i).1 - b) = true := by
        unfold inGrp omc
        constructor
        · rintro ⟨h6, h7, h8⟩
          rw [hg] at h7
          push_cast at h7
          have e1 : ((y - 11) / 4).toNat = g := by omega
          have e2 : ((y - 11) % 4).toNat = (lastRow i).1 - b := by omega
          rw [e1, e2, ite_eq_right (by omega), ite_eq_left rfl] at h8
          exact ⟨by omega, h8⟩
        · rintro ⟨h6, h7⟩
          have e1 : ((y - 11) / 4).toNat = g := by omega
          have e2 : ((y - 11) % 4).toNat = (lastRow i).1 - b := by omega
          refine ⟨by omega, by rw [hg]; push_cast; omega, ?_⟩
          rw [e1, e2, ite_eq_right (by omega), ite_eq_left rfl]; exact h7
      rw [h5, hb, h4]
      constructor
      · rintro ((h | ⟨n, hn, h⟩) | h)
        · omega
        · have := hmid n hn h; omega
        · exact ⟨by omega, h.2, h2⟩
      · rintro ⟨h6, h7, -⟩
        exact Or.inr ⟨by omega, h7⟩

/-- The case `2g + 8 ≤ d ≤ m - 1` and `m ≥ 15` in the proof of `A1:partial`. -/
theorem model_high (hm : 15 ≤ m) (d e : ℕ) (h4 : 2 * grp m + 8 ≤ d) (hd : (d : ℤ) ≤ m - 1)
    (he : 2 * e ≤ d) : Model m d e := by
  obtain ⟨g, hg⟩ : ∃ g, grp m = g + 1 := ⟨grp m - 1, by unfold grp; omega⟩
  have hq : ∃ q : ℕ, 4 ≤ q ∧ q < 8 ∧ m = 4 * (g : ℤ) + 11 + q := by
    refine ⟨(m - 4 * g - 11).toNat, ?_, ?_, ?_⟩ <;> unfold grp at hg <;> omega
  obtain ⟨q, hq4, hq8, hmq⟩ := hq
  have num : lastNum 0 = 4 ∧ lastNum 1 = 4 ∧ lastNum 2 = 5 ∧ lastNum 3 = 4 ∧ lastNum 4 = 6 ∧
      lastNum 5 = 4 ∧ lastNum 6 = 6 ∧ lastNum 7 = 7 := by decide
  -- a choice of the row with an even number of neighbours, or the last row for odd `q` and `d = m - 1`
  have main : ∀ i < 8, (lastRow i).1 = q → ∀ s a : ℕ, s < 5 → a ≤ g →
      d = (10 - s) + (2 * a + 4 * (g - a)) + lastNum i →
      d / 2 ≤ (10 - s) / 2 + (a + 2 * (g - a)) + lastNum i / 2 → Model m d e := by
    intro i hi hiq s a hs ha h1 h2
    rw [h1]
    exact model_high_row hs hi ha (by rw [hiq]; exact hmq) e (by omega)
  have even : ∀ i < 8, (lastRow i).1 = q → (lastNum i = 4 ∨ lastNum i = 6) →
      2 * g + 6 + lastNum i ≤ d → d ≤ 10 + 4 * g + lastNum i → Model m d e := by
    intro i hi hiq hn h1 h2
    by_cases h3 : (d - (2 * g + 6 + lastNum i)) / 2 ≤ g
    · exact main i hi hiq (4 - (d - (2 * g + 6 + lastNum i)) % 2)
        (g - (d - (2 * g + 6 + lastNum i)) / 2) (by omega) (by omega) (by omega) (by omega)
    · exact main i hi hiq (4 - (d - (4 * g + 6 + lastNum i))) 0 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := num
  interval_cases q
  · exact even 0 (by norm_num) rfl (Or.inl n0) (by omega) (by omega)
  · by_cases h5 : d ≤ 14 + 4 * g
    · exact even 1 (by norm_num) rfl (Or.inl n1) (by omega) (by omega)
    · exact main 2 (by norm_num) rfl 0 0 (by norm_num) (by omega) (by omega) (by omega)
  · by_cases h5 : d ≤ 14 + 4 * g
    · exact even 3 (by norm_num) rfl (Or.inl n3) (by omega) (by omega)
    · exact even 4 (by norm_num) rfl (Or.inr n4) (by omega) (by omega)
  · by_cases h5 : d ≤ 14 + 4 * g
    · exact even 5 (by norm_num) rfl (Or.inl n5) (by omega) (by omega)
    · by_cases h6 : d ≤ 16 + 4 * g
      · exact even 6 (by norm_num) rfl (Or.inr n6) (by omega) (by omega)
      · exact main 7 (by norm_num) rfl 0 0 (by norm_num) (by omega) (by omega) (by omega)

/-! ### The remaining values for `10 ≤ m ≤ 14` -/

/-- Table `A1:middle`: `m`, `s`, the centres of the tail pairs and the right set. -/
def midRows : List (ℕ × ℕ × Finset ℤ × List (ℕ × ℕ)) :=
  [(10, 0, {5}, [(1, 3)]), (10, 1, {5}, [(1, 3), (2, 5)]), (10, 2, ∅, [(1, 3), (2, 4)]),
   (10, 3, ∅, [(1, 3), (2, 4)]), (10, 4, ∅, [(1, 3)]), (10, 5, ∅, [(1, 3)]),
   (11, 0, {5}, [(1, 3), (2, 4)]), (11, 1, {5}, [(1, 3), (2, 4)]), (11, 2, {5}, [(1, 3), (2, 4)]),
   (11, 3, ∅, [(1, 3), (2, 4)]), (11, 4, ∅, [(1, 3), (2, 4)]), (11, 5, ∅, [(2, 4)]),
   (12, 0, {5}, [(1, 3), (2, 4)]), (12, 1, {5, 6}, [(1, 3), (2, 4)]), (12, 2, {5}, [(1, 3), (2, 4)]),
   (12, 3, {7}, [(1, 3), (2, 5)]),
   (13, 0, {5, 8}, [(1, 3), (2, 5)]), (13, 1, {5, 8}, [(1, 3), (2, 5)]), (13, 2, {5, 8}, [(1, 3), (2, 5)]),
   (13, 3, {8}, [(1, 3), (2, 5)]), (13, 4, {8}, [(1, 3), (2, 5)]),
   (14, 0, {5, 8, 9}, [(1, 3)]), (14, 1, {5, 6, 9}, [(1, 3), (2, 5)]), (14, 2, {5, 8}, [(1, 3), (2, 4)]),
   (14, 3, {7, 8}, [(1, 3), (2, 4)]), (14, 4, {8}, [(1, 3), (2, 4)]), (14, 5, {8}, [(1, 3), (2, 4)])]

/-- The neighbours in Table `A1:middle`. -/
def midN (m s : ℕ) : Finset ℤ :=
  (Icc 1 ((m : ℤ) - 1)).filter fun y => y ∉ (dset s).map (fun z : ℕ => (z : ℤ))

theorem mid_rows : ∀ r ∈ midRows, (∀ J ∈ [firJ r.2.1, []], ∃ t ∈ table10, t.1 = r.2.1 ∧ t.2.1 = J) ∧
    (∀ J ∈ [r.2.2.2, []], ∃ t ∈ table10, t.1 = 0 ∧ t.2.1 = J) ∧ (10 ≤ r.1 ∧ r.1 ≤ 14) := by decide

set_option maxRecDepth 100000 in
theorem mid_blk : ∀ r ∈ midRows,
    (midN r.1 r.2.1 ⊆ Icc 1 (r.1 : ℤ) ∧
      (∀ p ∈ pairsL (firJ r.2.1) ∪ pairsR r.1 r.2.2.2 ∪ tails r.2.2.1,
        p.1 ≠ p.2 ∧ p.1 ∈ midN r.1 r.2.1 ∧ p.2 ∈ midN r.1 r.2.1 ∧
        ∀ q ∈ pairsL (firJ r.2.1) ∪ pairsR r.1 r.2.2.2 ∪ tails r.2.2.1,
          (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) → p = q) ∧
      (∀ p ∈ pairsL (firJ r.2.1) ∪ pairsR r.1 r.2.2.2, p.1 < p.2) ∧
      Disjoint (pairsL (firJ r.2.1) ∪ pairsR r.1 r.2.2.2) (tails r.2.2.1)) ∧
    Disjoint (pairsL (firJ r.2.1)) (pairsR r.1 r.2.2.2) := by decide

theorem mid_card : ∀ r ∈ midRows, (∀ k ∈ r.2.2.1, 5 ≤ k ∧ k ≤ (r.1 : ℤ) - 5) ∧
    (pairsL (firJ r.2.1)).card ≤ 2 ∧ (pairsL r.2.2.2).card ≤ 2 ∧
    (1 ≤ r.2.2.1.card ∨ (pairsL (firJ r.2.1)).card = 1 ∨ (pairsL r.2.2.2).card = 1) ∧
    (midN r.1 r.2.1).card = r.1 - 1 - r.2.1 ∧
    (pairsL (firJ r.2.1)).card + (pairsL r.2.2.2).card + r.2.2.1.card = (r.1 - 1 - r.2.1) / 2 := by
  decide

theorem mid_all : ∀ m < 15, ∀ s < 6, m < 10 ∨ (m = 12 ∧ 4 ≤ s) ∨ (m = 13 ∧ 5 ≤ s) ∨
    ∃ r ∈ midRows, r.1 = m ∧ r.2.1 = s := by decide

/-- The case `10 ≤ m ≤ 14` with the remaining values of `d` in the proof of `A1:partial`. -/
theorem model_mid (k s : ℕ) (hk : 10 ≤ k) (hk' : k < 15) (hs : s < 6) (h12 : k = 12 → s < 4)
    (h13 : k = 13 → s < 5) (e : ℕ) (he : 2 * e ≤ k - 1 - s) : Model k (k - 1 - s) e := by
  obtain ⟨r, hr, rfl, rfl⟩ : ∃ r ∈ midRows, r.1 = k ∧ r.2.1 = s := by
    rcases mid_all k hk' s hs with h | h | h | h
    · omega
    · have := h12 h.1; omega
    · have := h13 h.1; omega
    · exact h
  obtain ⟨a1, a2, a3⟩ := mid_rows r hr
  obtain ⟨b1, b2⟩ := mid_blk r hr
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mid_card r hr
  rw [← c5]
  refine models_N (c := fun _ => 0) (by omega) a1 a2 (fun _ => by norm_num) (fun y h1 h2 => ?_)
    (Blk.of_dec b1) b2 c1 c2 c3 c4 e (by omega)
  have h3 : ¬ inGrp omB r.1 (fun _ => 0) y := fun h => by have := h.2.2; simp [omB] at this
  rw [midN, mem_filter, mem_Icc]
  constructor
  · rintro ⟨h4, h5⟩; exact ⟨by omega, h3, h5⟩
  · rintro ⟨h4, -, h5⟩; exact ⟨⟨h1, by omega⟩, h5⟩

/-! ### Conclusion -/

/-- All values of `d` and of the number of deleted edges in Proposition `A1:partial`. -/
theorem model_all (k d e : ℕ) (hd : 1 ≤ d) (hdk : d < k)
    (hrange : 12 ≤ k ∨ (k = 11 ∧ 5 ≤ d) ∨ (k = 10 ∧ 4 ≤ d)) (he : 2 * e ≤ d) : Model k d e := by
  have hmid : ∀ s, d = k - 1 - s → 10 ≤ k → k < 15 → s < 6 → (k = 12 → s < 4) → (k = 13 → s < 5) →
      Model k d e := fun s h h1 h2 h3 h4 h5 => by
    rw [h]; exact model_mid k s h1 h2 h3 h4 h5 e (by omega)
  by_cases h3 : d ≤ 3
  · exact model_le_three (by omega) d e hd h3 he
  by_cases h12 : k < 12
  · exact hmid (k - 1 - d) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h7 : d ≤ 7 + 2 * grp k
  · by_cases hk : k = 12
    · subst hk
      have : grp ((12 : ℕ) : ℤ) = 0 := by decide
      exact model_twelve d e (by omega) (by omega) he
    · exact model_low (by omega) d e (by omega) h7 he
  by_cases h15 : k < 15
  · have : grp (k : ℤ) = 0 := by unfold grp; omega
    exact hmid (k - 1 - d) (by omega) (by omega) h15 (by omega) (by omega) (by omega)
  · exact model_high (by omega) d e (by omega) (by omega) he

universe u

open Classical in
/-- **Proposition `A1:partial`:** `prop:dense` (ii) for `m ≥ 12`, for `m = 11` and `d ≥ 5`, and for `m = 10`
and `d ≥ 4`, where `m = |K|` and `d` is the number of the neighbours of `u` in `K`. -/
theorem denseTwo_large {V : Type u} [DecidableEq V] (G : SimpleGraph V) (K : Finset V) (u : V)
    (hu : u ∉ K)
    (hrange : 12 ≤ K.card ∨ (K.card = 11 ∧ 5 ≤ (K.filter fun a => G.Adj u a).card) ∨
      (K.card = 10 ∧ 4 ≤ (K.filter fun a => G.Adj u a).card))
    (hnbr : ∃ a ∈ K, G.Adj u a) (hnon : ∃ b ∈ K, ¬ G.Adj u b)
    (hmiss : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ G.Adj a b → G.Adj u a ∧ G.Adj u b)
    (hmatch : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a ≠ b → a ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → b = c) :
    HasFlexibleOrderFrom G (insert u K) u := by
  obtain ⟨a, ha, hua⟩ := hnbr
  obtain ⟨b, hb, hub⟩ := hnon
  have h1 : 1 ≤ (K.filter fun a => G.Adj u a).card :=
    Finset.card_pos.2 ⟨a, mem_filter.2 ⟨ha, hua⟩⟩
  have h2 : (K.filter fun a => G.Adj u a).card < K.card :=
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨b, hb, hub⟩)
  refine hasFlexibleOrder_of_model G K u hu hmiss hmatch fun e he => ?_
  exact model_all _ _ e h1 h2 hrange (by convert he)

end Eppdc.Large
