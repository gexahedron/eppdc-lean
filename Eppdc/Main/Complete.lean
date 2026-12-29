module

public import Eppdc.Main.Words
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Complete graphs

The translates of the zigzag Hamiltonian path `0, -1, 1, -2, 2, …` of the complete graph on the
residues modulo `n`.  For odd `n` all `n` translates are used; for even `n = 2 r` the first `r`
translates and their images under a permutation `σ` of the vertices.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

/-- The zigzag sequence `z_j = (-1)^j ⌈j/2⌉`. -/
def zig (j : ℕ) : ℤ := if j % 2 = 0 then (j : ℤ) / 2 else -(((j : ℤ) + 1) / 2)

theorem zig_succ_of_odd {j : ℕ} (h : j % 2 = 1) : zig (j + 1) = zig j + (j + 1) := by
  unfold zig; split_ifs <;> push_cast <;> omega

theorem zig_succ_of_even {j : ℕ} (h : j % 2 = 0) : zig (j + 1) = zig j - (j + 1) := by
  unfold zig; split_ifs <;> push_cast <;> omega

theorem zig_add_of_odd {j : ℕ} (h : j % 2 = 1) : zig j + zig (j + 1) = 0 := by
  unfold zig; split_ifs <;> push_cast <;> omega

theorem zig_add_of_even {j : ℕ} (h : j % 2 = 0) : zig j + zig (j + 1) = -1 := by
  unfold zig; split_ifs <;> push_cast <;> omega

theorem intCast_zmod_inj {n : ℕ} {x y : ℤ} (h : (x : ZMod n) = (y : ZMod n)) (h1 : x - y < n)
    (h2 : y - x < n) : x = y := by
  have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub x y n).1 h
  have := Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨by omega, h2⟩)
  omega

theorem exists_rep {n : ℕ} (hn : 0 < n) (lo : ℤ) (a : ZMod n) :
    ∃ x : ℤ, lo ≤ x ∧ x < lo + n ∧ (x : ZMod n) = a := by
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective a
  have h0 : (n : ℤ) ≠ 0 := by omega
  refine ⟨lo + (y - lo) % n, ?_, ?_, ?_⟩
  · have := Int.emod_nonneg (y - lo) h0; omega
  · have := Int.emod_lt_of_pos (y - lo) (show (0 : ℤ) < n by omega); omega
  · push_cast [ZMod.intCast_mod]
    ring

theorem zig_injOn {n j k : ℕ} (hj : j < n) (hk : k < n)
    (h : (zig j : ZMod n) = (zig k : ZMod n)) : j = k := by
  have : zig j = zig k := by
    refine intCast_zmod_inj h ?_ ?_ <;> unfold zig <;> split_ifs <;> omega
  unfold zig at this
  split_ifs at this <;> omega

/-- The translate `Z + i` of the zigzag path modulo `n`. -/
def zword (n : ℕ) (i : ZMod n) : List (ZMod n) := (List.range n).map fun j => i + (zig j : ZMod n)

theorem usesEdge_map_range {α : Type*} (f : ℕ → α) (n : ℕ) (a b : α) :
    UsesEdge ((List.range n).map f) a b ↔
      ∃ j, j + 1 < n ∧ ((f j = a ∧ f (j + 1) = b) ∨ (f j = b ∧ f (j + 1) = a)) := by
  have key : ∀ x y : α, (x, y) ∈ ((List.range n).map f).zip ((List.range n).map f).tail ↔
      ∃ j, j + 1 < n ∧ f j = x ∧ f (j + 1) = y := by
    intro x y
    rw [List.mem_iff_getElem?]
    refine exists_congr fun j => ?_
    rw [List.getElem?_zip_eq_some, List.getElem?_tail, List.getElem?_map, List.getElem?_map]
    by_cases h : j + 1 < n
    · simp [h, show j < n by omega]
    · simp [h]
  unfold UsesEdge
  rw [key, key, ← exists_or]
  exact exists_congr fun j => by tauto

theorem zword_head {n : ℕ} (hn : 0 < n) (i : ZMod n) : (zword n i).head? = some i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [zword, List.range_succ_eq_map, zig]

theorem zword_last {n : ℕ} (hn : 0 < n) (i : ZMod n) :
    (zword n i).getLast? = some (i + (zig (n - 1) : ZMod n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [zword, List.range_succ]

theorem zword_nodup {n : ℕ} (i : ZMod n) : (zword n i).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro j hj k hk h
  exact zig_injOn (List.mem_range.1 hj) (List.mem_range.1 hk) (add_left_cancel h)

theorem isChain_top_of_nodup {α : Type*} {l : List α} (h : l.Nodup) :
    l.IsChain (⊤ : SimpleGraph α).Adj :=
  (List.Pairwise.isChain h).imp fun _ _ hab => (top_adj _ _).2 hab

theorem usesEdge_zword {n : ℕ} (i a b : ZMod n) : UsesEdge (zword n i) a b ↔
    ∃ j, j + 1 < n ∧ ((i + (zig j : ZMod n) = a ∧ i + (zig (j + 1) : ZMod n) = b) ∨
      (i + (zig j : ZMod n) = b ∧ i + (zig (j + 1) : ZMod n) = a)) :=
  usesEdge_map_range _ _ _ _

/-! ### Odd order -/

theorem zword_two_of_even {n : ℕ} (hn : n % 2 = 1) {a b : ZMod n} {δ : ℕ} (h0 : 0 < δ)
    (h1 : δ < n) (h2 : δ % 2 = 0) (hδ : ((δ : ℤ) : ZMod n) = b - a) :
    ∃ i₁ i₂ : ZMod n, i₁ ≠ i₂ ∧ ∀ i, UsesEdge (zword n i) a b ↔ i = i₁ ∨ i = i₂ := by
  have hnn : ((n : ℤ) : ZMod n) = 0 := by simp
  refine ⟨a - (zig (δ - 1) : ZMod n), a - (zig (n - δ - 1) : ZMod n), ?_, fun i => ?_⟩
  · intro h
    have := zig_injOn (n := n) (by omega) (by omega) (sub_right_injective h)
    omega
  rw [usesEdge_zword]
  constructor
  · rintro ⟨j, hj, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · have hd : ((zig (j + 1) - zig j : ℤ) : ZMod n) = ((δ : ℤ) : ZMod n) := by
        rw [hδ, ← ha, ← hb]; push_cast; ring
      rcases Nat.mod_two_eq_zero_or_one j with hp | hp
      · right
        rw [zig_succ_of_even hp] at hd
        have : -((j : ℤ) + 1) = δ - n := by
          refine intCast_zmod_inj (n := n) ?_ (by omega) (by omega)
          rw [Int.cast_sub (δ : ℤ), hnn, sub_zero, ← hd]
          congr 1; ring
        have hj' : j = n - δ - 1 := by omega
        rw [← ha, ← hj']; ring
      · left
        rw [zig_succ_of_odd hp] at hd
        have : ((j : ℤ) + 1) = δ := by
          refine intCast_zmod_inj (n := n) ?_ (by omega) (by omega)
          rw [← hd]
          congr 1; ring
        have hj' : j = δ - 1 := by omega
        rw [← ha, ← hj']; ring
    · exfalso
      have hd : ((zig j - zig (j + 1) : ℤ) : ZMod n) = ((δ : ℤ) : ZMod n) := by
        rw [hδ, ← ha, ← hb]; push_cast; ring
      rcases Nat.mod_two_eq_zero_or_one j with hp | hp
      · rw [zig_succ_of_even hp] at hd
        have : ((j : ℤ) + 1) = δ := by
          refine intCast_zmod_inj (n := n) ?_ (by omega) (by omega)
          rw [← hd]
          congr 1; ring
        omega
      · rw [zig_succ_of_odd hp] at hd
        have : -((j : ℤ) + 1) = δ - n := by
          refine intCast_zmod_inj (n := n) ?_ (by omega) (by omega)
          rw [Int.cast_sub (δ : ℤ), hnn, sub_zero, ← hd]
          congr 1; ring
        omega
  · have hb : b = a + ((δ : ℤ) : ZMod n) := by rw [hδ]; ring
    rintro (rfl | rfl)
    · refine ⟨δ - 1, by omega, .inl ⟨by ring, ?_⟩⟩
      rw [zig_succ_of_odd (by omega), hb, show ((δ - 1 : ℕ) : ℤ) + 1 = δ by omega]
      push_cast; ring
    · refine ⟨n - δ - 1, by omega, .inl ⟨by ring, ?_⟩⟩
      rw [zig_succ_of_even (by omega), hb, show ((n - δ - 1 : ℕ) : ℤ) + 1 = n - δ by omega,
        Int.cast_sub, Int.cast_sub (n : ℤ), hnn]
      ring

theorem zword_two {n : ℕ} (hn : n % 2 = 1) {a b : ZMod n} (hab : a ≠ b) :
    ∃ i₁ i₂ : ZMod n, i₁ ≠ i₂ ∧ ∀ i, UsesEdge (zword n i) a b ↔ i = i₁ ∨ i = i₂ := by
  obtain ⟨x, h1, h2, h3⟩ := exists_rep (by omega) 0 (b - a)
  have hx : x ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero] at h3
    exact hab (sub_eq_zero.1 h3.symm).symm
  rcases Int.emod_two_eq_zero_or_one x with hp | hp
  · refine zword_two_of_even hn (δ := x.toNat) (by omega) (by omega) (by omega) ?_
    rw [Int.toNat_of_nonneg h1, h3]
  · obtain ⟨i₁, i₂, h, h'⟩ := zword_two_of_even hn (a := b) (b := a) (δ := (n - x).toNat)
      (by omega) (by omega) (by omega) (by
        rw [Int.toNat_of_nonneg (by omega), Int.cast_sub, h3]
        simp)
    exact ⟨i₁, i₂, h, fun i => (UsesEdge.symm_iff _ _ _).trans (h' i)⟩

/-- The complete graph of odd order. -/
theorem hasCyclicCover_top_odd {n : ℕ} (hn : n % 2 = 1) :
    HasCyclicCover (⊤ : SimpleGraph (ZMod n)) := by
  obtain ⟨r, hr⟩ : ∃ r, n = 2 * r + 1 := ⟨n / 2, by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hnn : (2 * r + 1 : ZMod n) = 0 := by
    have : ((n : ℕ) : ZMod n) = 0 := by simp
    rw [hr] at this ⊢
    exact_mod_cast this
  let v : Fin n → ZMod n := fun k => (k.1 : ZMod n) * r
  have hv : Function.Bijective v := by
    refine (Fintype.bijective_iff_injective_and_card v).2 ⟨fun k l h => ?_, by simp [ZMod.card]⟩
    have h : (k.1 : ZMod n) * r = (l.1 : ZMod n) * r := h
    have h' : ((k.1 : ℤ) : ZMod n) = ((l.1 : ℤ) : ZMod n) := by
      push_cast
      linear_combination (-2) * h + ((k.1 : ZMod n) - l.1) * hnn
    have := intCast_zmod_inj h' (by omega) (by omega)
    omega
  refine ⟨n, v, fun k => zword n (v k), hv, fun k => zword_head (by omega) _, fun k => ?_,
    fun k => isChain_top_of_nodup (zword_nodup _), fun k => zword_nodup _, fun a b hab => ?_⟩
  · rw [zword_last (by omega)]
    congr 1
    have h1 : zig (n - 1) = r := by unfold zig; split_ifs <;> omega
    change (k.1 : ZMod n) * r + _ = ((finRotate n k).1 : ZMod n) * r
    rw [h1, finRotate_val, ZMod.natCast_mod]
    push_cast; ring
  · obtain ⟨i₁, i₂, h, h'⟩ := zword_two hn hab.ne
    obtain ⟨k₁, rfl⟩ := hv.2 i₁
    obtain ⟨k₂, rfl⟩ := hv.2 i₂
    rw [Finset.card_eq_two]
    refine ⟨k₁, k₂, fun h' => h (congrArg v h'), ?_⟩
    ext k
    simp [h', hv.1.eq_iff]

/-! ### Even order -/

/-- For `n = 2 r` every edge lies on exactly one of the paths `Z + i`, `0 ≤ i < r`. -/
theorem zword_one {n r : ℕ} (hn : n = 2 * r) (hr : 0 < r) {a b : ZMod n} (hab : a ≠ b) :
    ∃ i, i < r ∧ ∀ k, k < r → (UsesEdge (zword n (k : ZMod n)) a b ↔ k = i) := by
  have hnn : ((n : ℤ) : ZMod n) = 0 := by simp
  obtain ⟨s, hs1, hs2, hs⟩ := exists_rep (n := n) (by omega) (-1) (a + b)
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = (s + 1) / 2 := ⟨((s + 1) / 2).toNat, by omega⟩
  refine ⟨i, by omega, fun k hk => ?_⟩
  rw [usesEdge_zword]
  constructor
  · rintro ⟨j, hj, h⟩
    have hsum : ((2 * k + (zig j + zig (j + 1)) : ℤ) : ZMod n) = (s : ZMod n) := by
      rw [hs]
      rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rw [← ha, ← hb] <;> push_cast <;> ring
    rcases Nat.mod_two_eq_zero_or_one j with hp | hp
    · rw [zig_add_of_even hp] at hsum
      have := intCast_zmod_inj hsum (by omega) (by omega)
      omega
    · rw [zig_add_of_odd hp] at hsum
      have := intCast_zmod_inj hsum (by omega) (by omega)
      omega
  · rintro rfl
    obtain ⟨x, hx1, hx2, hx⟩ := exists_rep (n := n) (by omega) (-(r : ℤ)) (a - (k : ZMod n))
    have ha : ∀ y : ℤ, y = x → (k : ZMod n) + (y : ZMod n) = a := by
      rintro y rfl; rw [hx]; ring
    have hb : ∀ y : ℤ, 2 * k + x + y = s → (k : ZMod n) + (y : ZMod n) = b := by
      intro y hy
      have h1 : ((2 * k + x + y : ℤ) : ZMod n) = a + b := by rw [hy, hs]
      push_cast at h1
      rw [hx] at h1
      linear_combination h1
    rcases Int.emod_two_eq_zero_or_one s with hp | hp
    · have h0 : x ≠ 0 := by
        rintro rfl
        exact hab ((ha 0 rfl).symm.trans (hb 0 (by omega)))
      have h1 : x ≠ -r := by
        intro h
        apply hab
        rw [← ha x rfl, ← hb (-x) (by omega)]
        have : ((x + x : ℤ) : ZMod n) = ((-n : ℤ) : ZMod n) := by congr 1; omega
        rw [Int.cast_neg, hnn] at this
        push_cast at this ⊢
        linear_combination this
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · refine ⟨(-2 * x - 1).toNat, by omega, .inl ⟨ha _ ?_, hb _ ?_⟩⟩ <;>
          unfold zig <;> split_ifs <;> omega
      · refine ⟨(2 * x - 1).toNat, by omega, .inr ⟨hb _ ?_, ha _ ?_⟩⟩ <;>
          unfold zig <;> split_ifs <;> omega
    · rcases lt_or_ge x 0 with hneg | hpos
      · refine ⟨(-2 * x - 2).toNat, by omega, .inr ⟨hb _ ?_, ha _ ?_⟩⟩ <;>
          unfold zig <;> split_ifs <;> omega
      · refine ⟨(2 * x).toNat, by omega, .inl ⟨ha _ ?_, hb _ ?_⟩⟩ <;>
          unfold zig <;> split_ifs <;> omega

/-- The permutation `σ` of the paper on representatives: it fixes `0, …, r - 1` and shifts
`r, …, 2 r - 1` cyclically. -/
def sg (r m : ℕ) : ℕ := if m < r then m else if m = 2 * r - 1 then r else m + 1

/-- The permutation `σ` of the residues modulo `2 r`. -/
def sgm (n r : ℕ) (x : ZMod n) : ZMod n := (sg r x.val : ZMod n)

theorem natCast_zmod_inj {n x y : ℕ} (h : (x : ZMod n) = (y : ZMod n)) (h1 : x < n)
    (h2 : y < n) : x = y := by
  have h' : ((x : ℤ) : ZMod n) = ((y : ℤ) : ZMod n) := by exact_mod_cast h
  have := intCast_zmod_inj h' (by omega) (by omega)
  omega

theorem sgm_bijective {n r : ℕ} (hn : n = 2 * r) (hr : 0 < r) : Function.Bijective (sgm n r) := by
  have : NeZero n := ⟨by omega⟩
  refine Finite.injective_iff_bijective.1 fun x y h => ?_
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have h1 := natCast_zmod_inj h (by unfold sg; split_ifs <;> omega)
    (by unfold sg; split_ifs <;> omega)
  apply ZMod.val_injective
  unfold sg at h1
  split_ifs at h1 <;> omega

/-- The complete graph of even order. -/
theorem hasCyclicCover_top_even {n r : ℕ} (hn : n = 2 * r) (hr : 0 < r) :
    HasCyclicCover (⊤ : SimpleGraph (ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  have hnn : ((r : ZMod n) + r) = 0 := by
    have : ((n : ℕ) : ZMod n) = 0 := by simp
    rw [← this]
    conv_rhs => rw [show ((n : ℕ) : ZMod n) = ((r + r : ℕ) : ZMod n) by congr 1; omega]
    push_cast; rfl
  have hsg : ∀ m, m < n → sgm n r (m : ZMod n) = (sg r m : ZMod n) := by
    intro m hm
    rw [sgm, ZMod.val_natCast_of_lt hm]
  let σ : ZMod n ≃ ZMod n := Equiv.ofBijective _ (sgm_bijective hn hr)
  have hσ : ∀ m, m < n → σ (m : ZMod n) = (sg r m : ZMod n) := hsg
  let v' : ℕ → ℕ := fun k => if k % 2 = 0 then r + k / 2 else k / 2
  let v : Fin n → ZMod n := fun k => (v' k.1 : ZMod n)
  let w : Fin n → List (ZMod n) := fun k =>
    if k.1 % 2 = 0 then (zword n ((k.1 / 2 : ℕ) : ZMod n)).reverse
    else (zword n ((k.1 / 2 : ℕ) : ZMod n)).map σ
  have hlast : ∀ m : ℕ, (zword n (m : ZMod n)).getLast? = some ((r + m : ℕ) : ZMod n) := by
    intro m
    rw [zword_last (by omega)]
    congr 1
    have h1 : zig (n - 1) = -r := by unfold zig; split_ifs <;> omega
    rw [h1]
    push_cast
    linear_combination -hnn
  have hnodup : ∀ k, (w k).Nodup := by
    intro k
    simp only [w]
    split_ifs
    · exact List.nodup_reverse.2 (zword_nodup _)
    · exact (zword_nodup _).map σ.injective
  refine ⟨n, v, w, ?_, fun k => ?_, fun k => ?_, fun k => isChain_top_of_nodup (hnodup k), hnodup,
    fun a b hab => ?_⟩
  · refine (Fintype.bijective_iff_injective_and_card v).2 ⟨fun k l h => ?_, by simp [ZMod.card]⟩
    have hk := k.2
    have hl := l.2
    have := natCast_zmod_inj h (by simp only [v']; split_ifs <;> omega)
      (by simp only [v']; split_ifs <;> omega)
    simp only [v'] at this
    apply Fin.ext
    split_ifs at this <;> omega
  · simp only [w, v, v']
    split_ifs with h
    · rw [List.head?_reverse, hlast]
    · have hk := k.2
      rw [List.head?_map, zword_head (by omega), Option.map_some, hσ _ (by omega), sg,
        ite_eq_left (by omega)]
  · have hk := k.2
    simp only [w, v, finRotate_val]
    split_ifs with h
    · rw [List.getLast?_reverse, zword_head (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [v']
      rw [ite_eq_right (by omega), show (k.1 + 1) / 2 = k.1 / 2 by omega]
    · rw [List.getLast?_map, hlast, Option.map_some, hσ _ (by omega)]
      congr 2
      by_cases h' : k.1 + 1 = n
      · rw [h', Nat.mod_self]
        simp only [v', sg]
        split_ifs <;> omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        simp only [v', sg]
        split_ifs <;> omega
  · obtain ⟨i₁, h₁, h₁'⟩ := zword_one hn hr hab.ne
    obtain ⟨i₂, h₂, h₂'⟩ := zword_one hn hr (a := σ.symm a) (b := σ.symm b)
      (fun h => hab.ne (σ.symm.injective h))
    rw [Finset.card_eq_two]
    refine ⟨⟨2 * i₁, by omega⟩, ⟨2 * i₂ + 1, by omega⟩, fun h => ?_, ?_⟩
    · have := congrArg Fin.val h
      simp only at this
      omega
    · ext k
      have hk := k.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, w, Fin.ext_iff]
      split_ifs with h
      · rw [usesEdge_reverse, h₁' _ (by omega)]
        omega
      · have := usesEdge_map σ (zword n ((k.1 / 2 : ℕ) : ZMod n)) (σ.symm a) (σ.symm b)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
        rw [this, h₂' _ (by omega)]
        omega

/-- Complete graphs have covers in cyclic order. -/
theorem hasCyclicCover_of_complete {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : ∀ a b : V, a ≠ b → G.Adj a b) (hV : Nonempty V) : HasCyclicCover G := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have : NeZero (Fintype.card V) := ⟨hpos.ne'⟩
  have h : HasCyclicCover (⊤ : SimpleGraph (ZMod (Fintype.card V))) := by
    rcases Nat.mod_two_eq_zero_or_one (Fintype.card V) with hp | hp
    · exact hasCyclicCover_top_even (r := Fintype.card V / 2) (by omega) (by omega)
    · exact hasCyclicCover_top_odd hp
  let e : ZMod (Fintype.card V) ≃ V := Fintype.equivOfCardEq (ZMod.card _)
  refine h.of_iso (H := G) ⟨e, ?_⟩
  intro a b
  rw [top_adj]
  exact ⟨fun h h' => h.ne (congrArg e h'), fun h => hG _ _ fun h' => h (e.injective h')⟩

/-- Complete graphs have Eulerian perfect path double covers. -/
theorem exists_eulerian_of_complete {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : ∀ a b : V, a ≠ b → G.Adj a b) (hV : Nonempty V) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC ∧ P.IsEulerian :=
  (hasCyclicCover_of_complete G hG hV).exists_eulerian

end Eppdc
