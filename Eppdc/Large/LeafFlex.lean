module

public import Eppdc.Large.LeafSum

/-!
# The complete graph with a leaf: flexibility

* `flexibleSet_L`: Lemma `A1:available` (ii), for any boundary that is given by a checked table.
* `Lset m`: the set `𝔏_m`; `Lset_flexible`, `Lset_R0`, `Lset_R0_mem`, `Lset_R0_not_mem`, `Lset_R1`,
  `Lset_Lm`: Lemma `A1:Lsystems`.
* `extra_flexible`: Lemma `A1:extra`.
* `small_one`, `small_two`: the two graphs of Lemma `lcl:small`, for `m ≥ 12`.
-/

@[expose] public section

namespace Eppdc.Large

open Finset Sy

variable {m x y : ℤ} {c : ℕ → ℕ}

/-- A row `(Z, J)` with a checked boundary with twelve words. -/
def IsRow12 (t : List ℕ × List (ℕ × ℕ) × Groups) : Prop :=
  IsBoundary 6 (bset t.2.2) (eval 0 (inv12' t.1 t.2.1))

/-- The multiplicity of an edge, halved, in Lemma `A1:available` (ii): the edges of `Λ_m` and the edges
`0x` with `x ∈ Z ∪ C`, without the edges in `J`, in the reflection of `J'`, and the pairs `⟨k - 1, k + 1⟩`
with `k ∈ Q`. -/
def cntL (m : ℤ) (Z : List ℕ) (J J' : List (ℕ × ℕ)) (c : ℕ → ℕ) (Q : ℤ → Bool) (x y : ℤ) : ℤ :=
  (if x = 0 then pr 0 1 x y else 1) + eval 0 (zeroFS Z) x y + adSum m c x y - eval 0 (pairFS J) x y -
    eval 0 (pairFS J') (m - y) (m - x) - shortPr m 6 Q x y

theorem zsum_eq (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ m) :
    1 - zsum m x y = if x = 0 then pr 0 1 x y else 1 := by
  have h1 : ∀ j ∈ Icc 2 m, pr 0 j x y = if j = y then (if x = 0 then 1 else 0) else 0 := by
    intro j hj
    have := mem_Icc.1 hj
    unfold pr
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [zsum, sum_congr rfl h1, sum_ite_eq']
  unfold pr
  simp only [mem_Icc]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The systems of Lemma `A1:available` (ii). -/
def setL (m : ℤ) (t : List ℕ × List (ℕ × ℕ) × Groups) (t' : ℕ × List (ℕ × ℕ) × Groups) (c : ℕ → ℕ)
    (Q : ℤ → Bool) : Set (Start ℤ → List ℤ) :=
  asmSet m 6 (bset t.2.2) (bset t'.2.2) (headL m c) (headP m false) Q

/-- **Lemma `A1:available` (ii).**  Here `t` is the row `(Z, J)` and `t'` the row `(0, J')` of Table
`lcl:ten`, and the complete group with the number `n` is selected if `c n = 1`. -/
theorem flexibleSet_L {t : List ℕ × List (ℕ × ℕ) × Groups} {t' : ℕ × List (ℕ × ℕ) × Groups}
    {Q : ℤ → Bool} {A : ℤ → ℤ → Prop} (hm : 12 ≤ m) (ht : IsRow12 t) (ht' : t' ∈ table10)
    (h0 : t'.1 = 0) (hc : ∀ n, c n < 2)
    (hA : ∀ x y, 0 ≤ x → x < y → y ≤ m → (A x y → cntL m t.1 t.2.1 t'.2.1 c Q x y = 1) ∧
      (¬ A x y → cntL m t.1 t.2.1 t'.2.1 c Q x y = 0)) :
    FlexibleSet (zG m A) (setL m t t' c Q) := by
  refine flexibleSet_asmSet rfl (fun _ => rfl) ht.toIsWeakBoundary (boundary10 ht')
    (Or.inr rfl) (by omega) (fun i hi _ => (isHead_headL hc (by omega)).1)
    (fun i hi hi' => (isHead_headP false hm hi hi').1) fun x y hx hxy hy => ?_
  rw [zG_adj hx hxy hy]
  have h1 := left_L hc hm hx hxy
  have h2 := right_P false hm (by omega : 0 ≤ m - y) (by omega : m - y < m - x)
  have h3 := central_L false hm hx hxy hy
  have h4 : zeroFS (dset 0) = [] := rfl
  have key := asmInv_eq (m := m) (ℓ := 6) (I := eval 0 (inv12' t.1 t.2.1)) (I' := eval 0 (inv10' t'.1 t'.2.1))
    (hL := headL m c) (hR := headP m false) (Q := Q)
    (A := GamL m x y + 2 * adSum m c x y + 2 * eval 0 (zeroFS t.1) x y - 2 * eval 0 (pairFS t.2.1) x y)
    (B := eval (grp m) (baseF (res m)) (m - y) (m - x) + chP m false (m - y) (m - x) -
      2 * eval 0 (pairFS t'.2.1) (m - y) (m - x)) hx hxy hy (by norm_num)
    (by omega)
    (by
      rw [show (2 : ℤ) * 6 = 12 by norm_num, show (6 : ℤ) - 1 = 5 by norm_num]
      simp only [inv12', eval_append, eval_smul]
      linarith)
    (by
      rw [h0]
      simp only [inv10', eval_append, eval_smul, h4, eval_nil]
      linarith)
  have h5 := hA x y hx hxy hy
  have h6 := zsum_eq hx hxy hy
  unfold cntL at h5
  rw [← h6] at h5
  simp only [Bool.false_eq_true, ite_false] at h3
  constructor
  · intro h; have := h5.1 h; linarith
  · intro h; have := h5.2 h; linarith

theorem adSum_zero : adSum m (fun _ => 0) x y = 0 := sum_eq_zero fun _ _ => rfl

theorem shortPr_noQ (ℓ : ℤ) : shortPr m ℓ noQ x y = 0 := by simp [shortPr]

theorem isRow12_of_mem {t : List ℕ × List (ℕ × ℕ) × Groups} (ht : t ∈ table12) : IsRow12 t :=
  boundary12 ht

theorem table12_0_mem : table12_0 ∈ table12 := by decide

/-! ### The set `𝔏_m` -/

/-- The graph `Λ_m` in the natural order: `1, …, m` form a complete graph, and `0` has the only
neighbour `1`. -/
def leafG (m : ℤ) : OGraph ℤ := zG m fun x y => x = 0 → y = 1

/-- The set `𝔏_m` of Lemma `A1:Lsystems`. -/
def Lset (m : ℤ) : Set (Start ℤ → List ℤ) := setL m table12_0 table10_0 (fun _ => 0) noQ

/-- **Lemma `A1:Lsystems`, first part:** `𝔏_m` is a flexible set of systems on the natural order of
`Λ_m`. -/
theorem Lset_flexible (hm : 12 ≤ m) : FlexibleSet (leafG m) (Lset m) := by
  refine flexibleSet_L hm (isRow12_of_mem table12_0_mem) table10_0_mem rfl (fun _ => by norm_num)
    fun x y hx hxy hy => ?_
  have h1 : cntL m table12_0.1 table12_0.2.1 table10_0.2.1 (fun _ => 0) noQ x y =
      if x = 0 then pr 0 1 x y else 1 := by
    unfold cntL
    rw [adSum_zero, shortPr_noQ]
    change _ + 0 + 0 - 0 - 0 - 0 = _
    ring
  rw [h1]
  unfold pr
  constructor <;> intro h <;> split_ifs <;> first | rfl | (exfalso; omega)

/-- Letters of the old prefix that are not in the new one do not occur after the replacement. -/
theorem not_mem_repl {i n : ℤ} {p : List Let × List Let} (hi : 10 ≤ i)
    (hp : p.1.map (Let.val n) <+: lam i) (hok : replOk p = true) {a : Let} (ha : a ∈ p.1)
    (ha' : a ∉ p.2) : a.val n ∉ repl i n p := by
  obtain ⟨q, h1, h2⟩ := repl_split hp
  have hnd := (isHead_lam hi).nodup
  rw [h1] at hnd
  obtain ⟨b1, b2, b3⟩ := List.nodup_append.1 hnd
  unfold replOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rw [h2]
  intro h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨b, hb, hab⟩ := List.mem_map.1 h
    have := List.inj_on_of_nodup_map b1 (hok.1.1.1.2 b hb) ha hab
    exact ha' (this ▸ hb)
  · exact b3 _ (List.mem_map_of_mem ha) _ h rfl

/-- The word `R_j`, `j ≤ 2`, of the families with a leaf before the reflection. -/
theorem rightWord_P (hm : 12 ≤ m) (e : Bool) (β' : ℤ → List ℤ) (Q ε : ℤ → Bool) (j : ℕ) (hj : j < 3) :
    rightWord m β' (headP m e) Q ε (m - j) = repl (m - j) (gr (m - j)) (rhoTab e (cls m) j) ++
      tl ((m - j) / 2) (dir (m - j) (ε (m - (m - j) / 2))) (Q (m - (m - j) / 2)) := by
  rw [rightWord, ite_eq_right (by omega), headP, ite_eq_left (by omega),
    show (m - (m - (j : ℤ))).toNat = j by omega]

/-- The letters `m` and `m - 1` in the frame of the group of `m`. -/
def topL (κ : ℕ) (d : ℤ) : Let := if κ < 3 then co (12 + κ - d) else hi (15 + (κ - 3) - d - if 4 ≤ κ then 4 else 0)

theorem topL_val (hm : 12 ≤ m) (d : ℤ) : (topL (cls m) d).val (gr m) = m - d := by
  unfold topL cls gr
  split_ifs with h1 h2 h2 <;> simp only [val_co, val_hi] <;> push_cast <;> omega

set_option maxRecDepth 100000 in
theorem rho_start : ∀ κ < 7, (rhoTab false κ 0).2.take 2 = [topL κ 0, topL κ 1] ∧
    (0 : Let) ∈ (rhoTab false κ 0).2 ∨ (rhoTab false κ 0).2.take 2 = [topL κ 0, topL κ 1] ∧
    co 0 ∈ (rhoTab false κ 0).2 := by decide

set_option maxRecDepth 100000 in
theorem rho_omit : ∀ κ < 7, co 1 ∈ (rhoTab false κ 0).1 ∧ co 1 ∉ (rhoTab false κ 0).2 := by decide

section Leaf

variable {σ : Start ℤ → List ℤ}

/-- **Lemma `A1:Lsystems`:** in every member of `𝔏_m` the arm `R₀` begins with `0, 1`. -/
theorem Lset_R0 (hm : 12 ≤ m) (hσ : σ ∈ Lset m) : [0, 1] <+: σ (0, true) := by
  obtain ⟨β, -, β', -, ε, rfl⟩ := hσ
  have h1 := rightWord_P hm false β' noQ ε 0 (by norm_num)
  rw [Nat.cast_zero, sub_zero] at h1
  rw [asmWord_right, sub_zero, h1]
  have h2 : (rhoTab false (cls m) 0).2.take 2 = [topL (cls m) 0, topL (cls m) 1] := by
    rcases rho_start _ (cls_lt hm) with h | h <;> exact h.1
  rw [repl, ← List.take_append_drop 2 (rhoTab false (cls m) 0).2, h2]
  simp only [List.map_append, List.map_cons, List.map_nil, topL_val hm]
  rw [show m - (m - 0) = 0 by ring, show m - (m - 1) = 1 by ring, List.append_assoc, List.append_assoc]
  exact List.prefix_append _ _

/-- **Lemma `A1:Lsystems`:** in every member of `𝔏_m` the arm `R₀` contains `m`. -/
theorem Lset_R0_mem (hm : 12 ≤ m) (hσ : σ ∈ Lset m) : m ∈ σ (0, true) := by
  obtain ⟨β, -, β', -, ε, rfl⟩ := hσ
  have h1 := rightWord_P hm false β' noQ ε 0 (by norm_num)
  rw [Nat.cast_zero, sub_zero] at h1
  rw [asmWord_right, sub_zero, h1]
  refine List.mem_map.2 ⟨0, List.mem_append_left _ (List.mem_append_left _ ?_), by ring⟩
  rcases rho_start _ (cls_lt hm) with h | h
  · exact List.mem_map.2 ⟨0, h.2, rfl⟩
  · exact List.mem_map.2 ⟨co 0, h.2, rfl⟩

/-- **Lemma `A1:Lsystems`:** in every member of `𝔏_m` the arm `R₀` does not contain `m - 1`. -/
theorem Lset_R0_not_mem (hm : 12 ≤ m) (hσ : σ ∈ Lset m) : m - 1 ∉ σ (0, true) := by
  obtain ⟨β, -, β', -, ε, rfl⟩ := hσ
  have h1 := rightWord_P hm false β' noQ ε 0 (by norm_num)
  have h3 := prefix_rho false hm 0 (by norm_num)
  rw [Nat.cast_zero, sub_zero] at h1 h3
  rw [asmWord_right, sub_zero, h1]
  intro h
  obtain ⟨u, hu, h2⟩ := List.mem_map.1 h
  obtain rfl : u = 1 := by linarith
  rcases List.mem_append.1 hu with h4 | h4
  · have h5 := rho_omit _ (cls_lt hm)
    exact not_mem_repl (by omega) h3 (rhoTab_ok _ _ (cls_lt hm) _ (by norm_num)) h5.1 h5.2 h4
  · have := mem_tl h4; omega

/-- **Lemma `A1:Lsystems`:** in every member of `𝔏_m` the arm `R₁` is non-trivial. -/
theorem Lset_R1 (hm : 12 ≤ m) (hσ : σ ∈ Lset m) : 2 ≤ (σ (1, true)).length := by
  obtain ⟨β, -, β', -, ε, rfl⟩ := hσ
  have h1 := rightWord_P hm false β' noQ ε 1 (by norm_num)
  rw [Nat.cast_one] at h1
  have h2 := (isHead_headP false hm (i := m - 1) (by omega) (by omega)).1.head
  rw [headP, ite_eq_left (by omega), show (m - (m - 1)).toNat = 1 by omega] at h2
  rw [asmWord_right, h1, List.length_map, List.length_append]
  have h3 : 1 ≤ (repl (m - 1) (gr (m - 1)) (rhoTab false (cls m) 1)).length := by
    cases h : repl (m - 1) (gr (m - 1)) (rhoTab false (cls m) 1) with
    | nil => rw [h] at h2; simp at h2
    | cons a l => simp
  have h4 := List.length_pos_iff.2 (tl_ne_nil (k := (m - 1) / 2)
    (d := dir (m - 1) (ε (m - (m - 1) / 2))) (q := noQ (m - (m - 1) / 2)))
  omega

/-- **Lemma `A1:Lsystems`:** in every member of `𝔏_m` the arms `L_i`, `12 ≤ i ≤ m`, and in particular
`L_m`, do not contain `0`. -/
theorem Lset_Lm (hσ : σ ∈ Lset m) {i : ℤ} (hi : 12 ≤ i) : 0 ∉ σ (i, false) := by
  obtain ⟨β, -, β', -, ε, rfl⟩ := hσ
  rw [asmWord_left, leftWord, ite_eq_right (by omega)]
  intro h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨e1, e2, e3⟩ := index_gr hi
    have h5 := prefix_mu (gr i).toNat _ 0 e3 (by norm_num)
    rw [← e1, ← e2] at h5
    have h4 : headL m (fun _ => 0) i = repl i (gr i) (muTab (decide (gr i = 0)) 0 (i % 4).toNat) := by
      rw [headL]; congr 2; split_ifs <;> rfl
    rw [h4] at h
    have h6 := (by decide : ∀ z : Bool, ∀ t < 4, (0 : Let) ∈ (muTab z 0 t).1 ∧ (0 : Let) ∉ (muTab z 0 t).2)
      (decide (gr i = 0)) _ e3
    exact not_mem_repl (a := 0) (by omega) h5 (muTab_ok _ _ (by norm_num) _ e3) h6.1 h6.2 h
  · have := mem_tl h; omega

end Leaf

/-! ### Two neighbours -/

/-- **Lemma `A1:extra`:** the natural order of the graph obtained from `Λ_m` by adding the edge
`⟨0, m - 1⟩` is flexible. -/
theorem extra_flexible (hm : 12 ≤ m) :
    FlexibleSet (zG m fun x y => x = 0 → y = 1 ∨ y = m - 1)
      (asmSet m 6 (bset table12_0.2.2) (bset table10_0.2.2) (headE m) (headP m true) noQ) := by
  refine flexibleSet_asmSet rfl (fun _ => rfl) (boundary12 table12_0_mem).toIsWeakBoundary
    (boundary10 table10_0_mem) (Or.inr rfl) (by omega) (fun i hi _ => (isHead_headE (by omega)).1)
    (fun i hi hi' => (isHead_headP true hm hi hi').1) fun x y hx hxy hy => ?_
  rw [zG_adj hx hxy hy]
  have h1 := left_E hm hx hxy
  have h2 := right_P true hm (by omega : 0 ≤ m - y) (by omega : m - y < m - x)
  have h3 := central_L true hm hx hxy hy
  have e1 : inv12' table12_0.1 table12_0.2.1 = inv12 := by decide
  have e2 : inv10' table10_0.1 table10_0.2.1 = inv10 := by decide
  rw [e1, e2]
  have key := asmInv_eq (m := m) (ℓ := 6) (I := eval 0 inv12) (I' := eval 0 inv10)
    (hL := headE m) (hR := headP m true) (Q := noQ)
    (A := GamL m x y + exI m x y)
    (B := eval (grp m) (baseF (res m)) (m - y) (m - x) + chP m true (m - y) (m - x)) hx hxy hy
    (by norm_num) (by omega)
    (by
      rw [show (2 : ℤ) * 6 = 12 by norm_num, show (6 : ℤ) - 1 = 5 by norm_num]
      exact h1)
    h2
  have h6 := zsum_eq hx hxy hy
  rw [ite_eq_left rfl] at h3
  rw [shortPr_noQ] at key
  have h7 : asmInv m 6 (eval 0 inv12) (eval 0 inv10) (headE m) (headP m true) noQ x y =
      2 * ((if x = 0 then pr 0 1 x y else 1) + pr 0 (m - 1) x y) := by
    rw [key, ← h6]; linarith
  rw [h7]
  unfold pr
  constructor <;> intro h <;> split_ifs <;> first | rfl | (exfalso; omega)

/-! ### One deleted edge at two or three neighbours -/

/-- The groups for the starts `7⁻, …, 11⁻` of `𝓑₁₂`. -/
def lastGroups : Groups := table12_0.2.2.drop 3

/-- The arms of Lemma `lcl:small` (i). -/
def smallRow1 : List ℕ × List (ℕ × ℕ) × Groups :=
  ([3], [(1, 3)],
   [[[[0], [1]]], [[[2], [3, 2, 1]], [[2, 1], [3, 2]]],
    [[[4, 1, 0, 3], [5, 1, 2], [6, 1, 4, 2, 3, 0]], [[4, 1, 0, 3], [5, 1, 4, 2, 3, 0], [6, 1, 2]],
     [[4, 1, 2], [5, 1, 0, 3], [6, 1, 4, 2, 3, 0]], [[4, 1, 2, 3, 0], [5, 1, 0, 3], [6, 1, 4, 2]],
     [[4, 1, 2], [5, 1, 4, 2, 3, 0], [6, 1, 0, 3]], [[4, 1, 2, 3, 0], [5, 1, 4, 2], [6, 1, 0, 3]]]] ++
    lastGroups)

/-- The arms of Lemma `lcl:small` (ii). -/
def smallRow2 : List ℕ × List (ℕ × ℕ) × Groups :=
  ([2, 3], [(1, 3)],
   [[[[0], [1]]], [[[2], [3, 2, 0, 1]], [[2, 0, 1], [3, 2]]],
    [[[4, 1, 2, 0, 3], [5, 1, 2], [6, 1, 4, 2, 3, 0]], [[4, 1, 2, 0, 3], [5, 1, 4, 2, 3, 0], [6, 1, 2]],
     [[4, 1, 2], [5, 1, 2, 0, 3], [6, 1, 4, 2, 3, 0]], [[4, 1, 2, 3, 0], [5, 1, 2, 0, 3], [6, 1, 4, 2]],
     [[4, 1, 2], [5, 1, 4, 2, 3, 0], [6, 1, 2, 0, 3]], [[4, 1, 2, 3, 0], [5, 1, 4, 2], [6, 1, 2, 0, 3]]]] ++
    lastGroups)

set_option maxRecDepth 100000 in
theorem isRow12_small1 : IsRow12 smallRow1 :=
  isBoundary_of_check (by norm_num) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem isRow12_small2 : IsRow12 smallRow2 :=
  isBoundary_of_check (by norm_num) (by decide) (by decide) (by decide)

end Eppdc.Large
