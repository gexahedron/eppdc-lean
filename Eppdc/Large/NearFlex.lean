module

public import Eppdc.Large.Near
public import Eppdc.Large.Exchange

/-!
# The complete graph without one edge: flexibility (Propositions `A1:near` and Lemma `A1:Nsystems`)

* `zG m A`: the ordered graph on `{0, …, m}` in the natural order with the edges `xy`, `x < y`, `A x y`.
* `flexibleSet_N`: Lemma `A1:available` (i).
* `Nset m`: the set `𝔑_m`; `Nset_flexible`, `Nset_R0`, `Nset_terminal`: Lemma `A1:Nsystems`.
* `flex_of_list`: transport of a flexible order from `{0, …, m}` to the ambient graph.
* `denseOne_large`: Proposition `A1:near`.
-/

@[expose] public section

namespace Eppdc.Large

open Finset Sy

/-- The ordered graph on `{0, …, m}` in the natural order in which `x < y` are adjacent if `A x y`. -/
def zG (m : ℤ) (A : ℤ → ℤ → Prop) : OGraph ℤ where
  graph :=
    { Adj := fun u v => u ≠ v ∧ (0 ≤ u ∧ u ≤ m) ∧ (0 ≤ v ∧ v ≤ m) ∧ A (min u v) (max u v)
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.2.1, h.2.1, by
        rw [min_comm, max_comm]; exact h.2.2.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  verts := Icc 0 m
  rank := id
  rank_injOn := Function.injective_id.injOn
  adj_mem := fun _ _ h => ⟨mem_Icc.2 h.2.1, mem_Icc.2 h.2.2.1⟩

variable {m x y : ℤ}

theorem zG_adj {A : ℤ → ℤ → Prop} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ m) :
    (zG m A).graph.Adj x y ↔ A x y := by
  change (x ≠ y ∧ (0 ≤ x ∧ x ≤ m) ∧ (0 ≤ y ∧ y ≤ m) ∧ A (min x y) (max x y)) ↔ _
  rw [min_eq_left hxy.le, max_eq_right hxy.le]
  constructor
  · exact fun h => h.2.2.2
  · exact fun h => ⟨by omega, by omega, by omega, h⟩

/-- The residue of `m - 11` modulo `4`. -/
def res (m : ℤ) : ℕ := ((m - 11) % 4).toNat

/-- The sum `Γ + Φ` of the paper. -/
def GamN (m x y : ℤ) : ℤ := if m = 10 then eval 0 gamTen x y else eval (grp m) (gamN (res m)) x y

/-- The sum of the edges at `0` that are omitted in the complete groups. -/
def omSum (m : ℤ) (c : ℕ → ℕ) (x y : ℤ) : ℤ := ∑ n ∈ range (grp m), eval n (omN (c n)) x y

/-- The left part of an assembled family, for all `m ≥ 10`. -/
theorem left_N {c : ℕ → ℕ} (hc : ∀ n, c n < 4) (hm : 10 ≤ m) (hx : 0 ≤ x) (hxy : x < y) :
    eval 0 inv10 x y + ∑ i ∈ Icc 10 m, pc (headN m c i) x y =
      ∑ k ∈ Icc 0 (5 - 1), tlInv noQ k x y + ∑ i ∈ Icc 0 m, rayI i x y +
        (GamN m x y - 2 * omSum m c x y) := by
  by_cases h : m = 10
  · subst h
    rw [sum_headN_ten hx hxy, GamN, ite_eq_left rfl, omSum, show grp 10 = 0 by decide, range_zero,
      sum_empty]
    ring
  · rw [GamN, ite_eq_right h, omSum]
    exact sum_headN hc hx hxy (grp m) (res m) (by unfold res; omega) (by unfold res grp; omega)

/-- Equation `lcl:central`: `Γ + Γᵀ + Φ + Φᵀ = -2⟨0, m⟩`. -/
theorem GamN_central (hm : 10 ≤ m) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ m) :
    GamN m x y + GamN m (m - y) (m - x) = -2 * pr 0 m x y := by
  unfold GamN
  by_cases h : m = 10
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have := eval_zero_eq_zero (h := 10) (F := gamTen ++ refl 10 gamTen ++ [(2, 0, co 10)]) (by decide)
      hx (by omega) (by omega) hy
    rw [eval_append, eval_append, eval_refl] at this
    norm_num at this ⊢
    linarith
  · rw [ite_eq_right h, ite_eq_right h]
    have tab : ∀ r : ℕ, r < 4 → vanish (some (11 + r)) (gamN r ++ refl (11 + r) (gamN r) ++
        [(2, 0, hi (11 + r))]) = true := by decide
    have hr : res m < 4 := by unfold res; omega
    have hm' : 4 * (grp m : ℤ) + (11 + res m) = m := by unfold res grp; omega
    have := eval_eq_zero_of_le (n := grp m) (tab _ hr) hx (by omega : 0 ≤ y) (by omega) (by omega)
    rw [eval_append, eval_append, eval_refl, hm'] at this
    simp only [eval_cons, eval_nil, val_zero] at this
    rw [show (hi (11 + res m)).val (grp m) = m from hm'] at this
    linarith

/-- The number of times that an edge of the complete graph is deleted in Lemma `A1:available` (i): the edge
`0m`, the edges `0x` with `x ∈ D_s ∪ C`, the edges in `J`, in the reflection of `J'`, and the pairs
`⟨k - 1, k + 1⟩` with `k ∈ Q`. -/
def delN (m : ℤ) (s : ℕ) (J J' : List (ℕ × ℕ)) (c : ℕ → ℕ) (Q : ℤ → Bool) (x y : ℤ) : ℤ :=
  pr 0 m x y + omSum m c x y + eval 0 (zeroFS (dset s)) x y + eval 0 (pairFS J) x y +
    eval 0 (pairFS J') (m - y) (m - x) + shortPr m 5 Q x y

theorem omSum_zero : omSum m (fun _ => 0) x y = 0 := sum_eq_zero fun _ _ => rfl

/-- The systems of Lemma `A1:available` (i). -/
def setN (m : ℤ) (t t' : ℕ × List (ℕ × ℕ) × Groups) (c : ℕ → ℕ) (Q : ℤ → Bool) :
    Set (Start ℤ → List ℤ) :=
  asmSet m 5 (bset t.2.2) (bset t'.2.2) (headN m c) (headN m fun _ => 0) Q

/-- **Lemma `A1:available` (i).**  Here `t` is the row `(s, J)` and `t'` the row `(0, J')` of Table
`lcl:ten`, and `c n` is the number of the row of Table `A1:Ngroup` in the complete group with number `n`. -/
theorem flexibleSet_N {t t' : ℕ × List (ℕ × ℕ) × Groups} {c : ℕ → ℕ} {Q : ℤ → Bool} {A : ℤ → ℤ → Prop}
    (hm : 10 ≤ m) (ht : t ∈ table10) (ht' : t' ∈ table10) (h0 : t'.1 = 0) (hc : ∀ n, c n < 4)
    (hA : ∀ x y, 0 ≤ x → x < y → y ≤ m → (A x y → delN m t.1 t.2.1 t'.2.1 c Q x y = 0) ∧
      (¬ A x y → delN m t.1 t.2.1 t'.2.1 c Q x y = 1)) :
    FlexibleSet (zG m A) (setN m t t' c Q) := by
  refine flexibleSet_asmSet rfl (fun _ => rfl) (boundary10 ht).toIsWeakBoundary (boundary10 ht')
    (Or.inl rfl) (by omega) (fun i hi _ => (isHead_headN hc (by omega)).1)
    (fun i hi _ => (isHead_headN (fun _ => by norm_num) hi).1) fun x y hx hxy hy => ?_
  rw [zG_adj hx hxy hy]
  have h1 := left_N hc hm hx hxy
  have h2 := left_N (c := fun _ => 0) (fun _ => by norm_num) hm (by omega : 0 ≤ m - y)
    (by omega : m - y < m - x)
  have h3 := GamN_central hm hx hxy hy
  have h4 : zeroFS (dset 0) = [] := rfl
  have key := asmInv_eq (m := m) (ℓ := 5) (I := eval 0 (inv10' t.1 t.2.1)) (I' := eval 0 (inv10' t'.1 t'.2.1))
    (hL := headN m c) (hR := headN m fun _ => 0) (Q := Q)
    (A := GamN m x y - 2 * omSum m c x y - 2 * eval 0 (zeroFS (dset t.1)) x y - 2 * eval 0 (pairFS t.2.1) x y)
    (B := GamN m (m - y) (m - x) - 2 * eval 0 (pairFS t'.2.1) (m - y) (m - x)) hx hxy hy (by norm_num)
    (by omega)
    (by
      rw [show (2 : ℤ) * 5 = 10 by norm_num]
      simp only [inv10', eval_append, eval_smul]
      linarith)
    (by
      rw [h0]
      simp only [inv10', eval_append, eval_smul, h4]
      rw [omSum_zero] at h2
      simp only [eval_nil] at h2 ⊢
      change _ = ∑ k ∈ Icc 0 4, _ + _ + _ at h2
      linarith)
  have h5 := hA x y hx hxy hy
  unfold delN at h5
  constructor
  · intro h; have := h5.1 h; linarith
  · intro h; have := h5.2 h; linarith

/-! ### The set `𝔑_m` -/

/-- The complete graph on `{0, …, m}` without the edge `0m`, in the natural order. -/
def nearG (m : ℤ) : OGraph ℤ := zG m fun x y => ¬ (x = 0 ∧ y = m)

/-- The set `𝔑_m` of Lemma `A1:Nsystems`. -/
def Nset (m : ℤ) : Set (Start ℤ → List ℤ) := setN m table10_0 table10_0 (fun _ => 0) noQ

theorem table10_0_mem : table10_0 ∈ table10 := by decide

/-- **Lemma `A1:Nsystems`, first part:** `𝔑_m` is a flexible set of systems on the natural order of
the complete graph on `{0, …, m}` without the edge `0m`. -/
theorem Nset_flexible (hm : 10 ≤ m) : FlexibleSet (nearG m) (Nset m) := by
  refine flexibleSet_N hm table10_0_mem table10_0_mem rfl (fun _ => by norm_num) fun x y hx hxy hy => ?_
  have h1 : delN m table10_0.1 table10_0.2.1 table10_0.2.1 (fun _ => 0) noQ x y = pr 0 m x y := by
    unfold delN
    rw [omSum_zero]
    have h2 : shortPr m 5 noQ x y = 0 := by simp [shortPr]
    rw [h2]
    change pr 0 m x y + 0 + 0 + 0 + 0 + 0 = _
    ring
  rw [h1]
  unfold pr
  constructor <;> intro h <;> split_ifs <;> first | rfl | (exfalso; omega)

/-- The letters of `λ_i` occur on the heads of `𝔑_m`. -/
theorem mem_headN_zero {i u : ℤ} (hi : 10 ≤ i) (hu : u ∈ lam i) : u ∈ headN m (fun _ => 0) i := by
  unfold headN
  split_ifs with h1 h2
  · obtain ⟨e1, e2, e3⟩ := index_eq h1.1
    refine mem_repl_of_mem ?_ (fun a ha => ha) hu
    have := prefix_group ((i - 12) / 4).toNat _ e3 0
    rw [← e1, ← e2] at this
    exact this
  · exact mem_repl_of_mem (prefix_star hi) (starTab_ok i).2 hu
  · exact hu

/-- **Lemma `A1:Nsystems`, second part:** in every member of `𝔑_m` the arm `R₀` contains all vertices. -/
theorem Nset_R0 (hm : 10 ≤ m) {σ : Start ℤ → List ℤ} (hσ : σ ∈ Nset m) {u : ℤ} (hu : 0 ≤ u)
    (hu' : u ≤ m) : u ∈ σ (0, true) := by
  obtain ⟨β, -, β', -, ε, rfl⟩ := hσ
  rw [asmWord_right, sub_zero, rightWord, ite_eq_right (by omega)]
  refine List.mem_map.2 ⟨m - u, ?_, by ring⟩
  by_cases h : m - u = m / 2 - 1 ∨ m - u = m / 2 + 1
  · refine List.mem_append_right _ ?_
    unfold tl
    simp only [noQ, Bool.false_eq_true, ite_false]
    split_ifs <;> simp <;> omega
  · exact List.mem_append_left _ (mem_headN_zero hm ((mem_lam hm _).2 ⟨by omega, by omega, by omega⟩))

theorem table10_0_last : ∀ M ∈ prod table10_0.2.2, toFam M 0 = [0] ∧
    ((toFam M 1).getLast? = some 0 ∨ (toFam M 2).getLast? = some 0) := by decide

/-- **Lemma `A1:Nsystems`, third part:** in every member of `𝔑_m` the terminal matching pairs `0⁻` with
`1⁻` or `2⁻`; the common terminal vertex is `0`. -/
theorem Nset_terminal {σ : Start ℤ → List ℤ} (hσ : σ ∈ Nset m) :
    σ (0, false) = [0] ∧
      ((σ (1, false)).getLast? = some 0 ∨ (σ (2, false)).getLast? = some 0) := by
  obtain ⟨β, ⟨M, hM, rfl⟩, β', -, ε, rfl⟩ := hσ
  have := table10_0_last M hM
  simp only [asmWord_left, leftWord]
  norm_num
  exact this

/-! ### Transport to the ambient graph -/

universe u

/-- A flexible natural order on `{0, …, m}` gives a flexible order of an isomorphic graph, whose vertices are
listed by `L` in the order of `{0, …, m}`. -/
theorem flex_of_list {V : Type u} [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (L : List V)
    (hnd : L.Nodup) (hW : L.toFinset = W) (hm : 0 ≤ m) (hlen : (L.length : ℤ) = m + 1)
    (A : ℤ → ℤ → Prop)
    (hA : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → (G.Adj L[i] L[j] ↔ A i j))
    (h : IsFlexible (zG m A)) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r W), (∀ (i : ℕ) (hi : i < L.length), r L[i] = i) ∧
      IsFlexible (OGraph.induce G W r hr) := by
  have hpos : 0 < L.length := by omega
  let φ : ℤ → V := fun i => L.getD i.toNat L[0]
  have hφ : ∀ (i : ℕ) (hi : i < L.length), φ i = L[i] := fun i hi => by
    change L.getD (i : ℤ).toNat _ = _
    rw [Int.toNat_natCast]; simp [hi]
  have hint : ∀ u ∈ (zG m A).verts, ∃ (i : ℕ) (_ : i < L.length), u = i := fun u hu => by
    have := mem_Icc.1 hu
    exact ⟨u.toNat, by omega, by omega⟩
  let r : V → ℤ := fun v => (L.idxOf v : ℤ)
  have hrL : ∀ (i : ℕ) (hi : i < L.length), r L[i] = i := fun i hi => by
    change (L.idxOf L[i] : ℤ) = i
    rw [hnd.idxOf_getElem i hi]
  have hget : ∀ v ∈ W, ∃ (i : ℕ) (hi : i < L.length), L[i] = v := fun v hv => by
    rw [← hW, List.mem_toFinset] at hv
    exact List.getElem_of_mem hv
  have hr : Set.InjOn r W := by
    intro v hv w hw hvw
    obtain ⟨i, hi, rfl⟩ := hget v hv
    obtain ⟨j, hj, rfl⟩ := hget w hw
    rw [hrL, hrL] at hvw
    obtain rfl : i = j := by exact_mod_cast hvw
    rfl
  have hmem : ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ W := fun i hi => by
    rw [← hW, List.mem_toFinset]; exact List.getElem_mem hi
  refine ⟨r, hr, hrL, isFlexible_of_injOn (φ := φ) (D := zG m A) ?_ ?_ ?_ ?_ h⟩
  · intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := hint u hu
    obtain ⟨j, hj, rfl⟩ := hint v hv
    rw [hφ i hi, hφ j hj] at huv
    rw [(hnd.getElem_inj_iff).1 huv]
  · ext v
    rw [mem_image]
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := hget v hv
      exact ⟨i, mem_Icc.2 ⟨by omega, by omega⟩, hφ i hi⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨i, hi, rfl⟩ := hint u hu
      rw [hφ i hi]; exact hmem i hi
  · intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := hint u hu
    obtain ⟨j, hj, rfl⟩ := hint v hv
    rw [hφ i hi, hφ j hj]
    change (G.Adj L[i] L[j] ∧ L[i] ∈ W ∧ L[j] ∈ W) ↔ _
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [zG_adj (by omega) (by omega) (by omega), ← hA i j hi hj hij]
      exact ⟨fun h => h.1, fun h => ⟨h, hmem i hi, hmem j hj⟩⟩
    · exact ⟨fun h => absurd h.1 (G.irrefl), fun h => absurd h ((zG m A).graph.irrefl)⟩
    · rw [(zG m A).graph.adj_comm, zG_adj (by omega) (by omega) (by omega), ← hA j i hj hi hij,
        G.adj_comm]
      exact ⟨fun h => h.1, fun h => ⟨h, hmem i hi, hmem j hj⟩⟩
  · intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := hint u hu
    obtain ⟨j, hj, rfl⟩ := hint v hv
    rw [hφ i hi, hφ j hj]
    change r L[i] < r L[j] ↔ _
    rw [hrL, hrL]
    rfl

theorem FlexibleSet.isFlexible {V : Type u} [DecidableEq V] {D : OGraph V}
    {𝔖 : Set (Start V → List V)} (h : FlexibleSet D 𝔖) : IsFlexible D := fun M => by
  obtain ⟨σ, hσ, h2⟩ := h.2 M
  exact ⟨σ, h.1 σ hσ, h2⟩

/-- **Proposition `A1:near`:** `prop:dense` (i) for `m ≥ 10`, that is, for at least eleven vertices. -/
theorem denseOne_large {V : Type u} [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x z : V)
    (hcard : 11 ≤ W.card) (hx : x ∈ W) (hz : z ∈ W) (hxz : x ≠ z) (hnadj : ¬ G.Adj x z)
    (hadj : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ¬ (a = x ∧ b = z) → ¬ (a = z ∧ b = x) → G.Adj a b) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r W), (∀ w ∈ W, r x ≤ r w) ∧ (∀ w ∈ W, r w ≤ r z) ∧
      IsFlexible (OGraph.induce G W r hr) := by
  let l := ((W.erase x).erase z).toList
  let L := x :: (l ++ [z])
  have hl : ∀ v, v ∈ l ↔ v ≠ z ∧ v ≠ x ∧ v ∈ W := fun v => by
    rw [Finset.mem_toList, mem_erase, mem_erase]
  have hllen : l.length + 2 = W.card := by
    have h1 : z ∈ W.erase x := mem_erase.2 ⟨hxz.symm, hz⟩
    rw [Finset.length_toList, card_erase_of_mem h1, card_erase_of_mem hx]; omega
  have hLlen : L.length = W.card := by simp [L]; omega
  have hnd : L.Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨Finset.nodup_toList _, by simp, ?_⟩⟩
    · intro h
      rcases List.mem_append.1 h with h | h
      · exact ((hl x).1 h).2.1 rfl
      · exact hxz (List.mem_singleton.1 h)
    · intro a ha b hb
      rw [List.mem_singleton.1 hb]; exact ((hl a).1 ha).1
  have hLW : L.toFinset = W := by
    ext v
    simp only [L, List.mem_toFinset, List.mem_cons, List.mem_append, hl, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | h | rfl) <;> [exact hx; exact h.2.2; exact hz]
    · intro h
      by_cases h1 : v = x
      · exact Or.inl h1
      · by_cases h2 : v = z
        · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl ⟨h2, h1, h⟩)
  have h0 : L[0]'(by omega) = x := rfl
  have hlast : L[W.card - 1]'(by omega) = z := by
    have : L[L.length - 1]'(by omega) = z := by
      rw [← List.getLast_eq_getElem (by simp [L])]; simp [L]
    simpa only [hLlen] using this
  have hmem : ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ W := fun i hi => by
    rw [← hLW, List.mem_toFinset]; exact List.getElem_mem hi
  obtain ⟨r, hr, hrL, hflex⟩ := flex_of_list (m := (W.card : ℤ) - 1) G W L hnd hLW (by omega)
    (by rw [hLlen]; ring) (fun x y => ¬ (x = 0 ∧ y = (W.card : ℤ) - 1))
    (by
      intro i j hi hj hij
      constructor
      · rintro h ⟨h1, h2⟩
        obtain rfl : i = 0 := by exact_mod_cast h1
        obtain rfl : j = W.card - 1 := by omega
        rw [h0, hlast] at h
        exact hnadj h
      · intro h
        have hinj : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), L[a] = L[b] → a = b :=
          fun a b ha hb hab => (hnd.getElem_inj_iff).1 hab
        refine hadj _ (hmem i hi) _ (hmem j hj) (fun h1 => by have := hinj _ _ _ _ h1; omega) ?_ ?_
        · rintro ⟨h1, h2⟩
          have e1 := hinj i 0 hi (by omega) (h1.trans h0.symm)
          have e2 := hinj j (W.card - 1) hj (by omega) (h2.trans hlast.symm)
          exact h ⟨by omega, by omega⟩
        · rintro ⟨h1, h2⟩
          have e1 := hinj j 0 hj (by omega) (h2.trans h0.symm)
          omega)
    (FlexibleSet.isFlexible (Nset_flexible (by omega)))
  have hget : ∀ v ∈ W, ∃ (i : ℕ) (hi : i < L.length), L[i] = v := fun v hv => by
    rw [← hLW, List.mem_toFinset] at hv
    exact List.getElem_of_mem hv
  refine ⟨r, hr, fun w hw => ?_, fun w hw => ?_, hflex⟩
  · obtain ⟨i, hi, rfl⟩ := hget w hw
    rw [hrL, ← h0, hrL]; omega
  · obtain ⟨i, hi, rfl⟩ := hget w hw
    rw [hrL, ← hlast, hrL]; omega

end Eppdc.Large
