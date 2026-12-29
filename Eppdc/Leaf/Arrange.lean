module

public import Eppdc.Star.Cases
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Placing units around a cut vertex

* `Pack G v`: a set `D` of vertices, an order `v, D` with smallest vertex `v`, and a unit on it.
  `Pack.Full`: the unit is fully linked.
* `exists_arrangement`: the general construction.  Given packs `L 0, …, L (a - 1)` and
  `R 0, …, R (b - 1)` whose sets are pairwise disjoint and pairwise not joined by edges, there is an
  order `L 0, …, L (a - 1), v, R 0, …, R (b - 1)` of the union (the orders on the left are reversed)
  with an arrangement at `v` whose places are numbered in the order of the packs.
-/

@[expose] public section

namespace Eppdc.Leaf

open Eppdc SimpleGraph Joining Branch Eppdc.Star

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {v : V}

/-- A set `D` with an order `v, D` and a unit on `v, D`. -/
structure Pack (G : SimpleGraph V) (v : V) where
  /-- the set of vertices -/
  D : Finset V
  /-- `1` for a single unit and `2` for a double unit -/
  k : ℕ
  /-- the order of `v, D` -/
  rk : V → ℤ
  inj : Set.InjOn rk (insert v D : Finset V)
  nonempty : D.Nonempty
  first : ∀ d ∈ D, rk v < rk d
  width : k = 1 ∨ k = 2
  /-- the unit -/
  unit : Set (Start V ⊕ Fin k → List V)
  isUnit : UnitOn (OGraph.induce G (insert v D) rk inj) v k unit

/-- The unit of the pack is fully linked. -/
def Pack.Full (p : Pack G v) : Prop :=
  IsFullUnit (OGraph.induce G (insert v p.D) p.rk p.inj) v p.k p.unit

/-- The centre `v` does not belong to the set of a pack. -/
theorem Pack.center_notMem (p : Pack G v) : v ∉ p.D := fun h => (p.first v h).false

/-- The unit on the side of `v`: reversed on the left. -/
def sideUnit {a b : ℕ} (P : Fin a ⊕ Fin b → Pack G v) (j : Fin a ⊕ Fin b) :
    Set (Start V ⊕ Fin (P j).k → List V) :=
  match j with
  | Sum.inl i => reverseUnit (P (Sum.inl i)).unit
  | Sum.inr i => (P (Sum.inr i)).unit

/-- The number of the block of a pack. -/
def blockNo {a b : ℕ} : Fin a ⊕ Fin b → ℤ := Sum.elim (fun i => (i : ℤ) - a) fun i => (i : ℤ)

/-- Different blocks have different numbers. -/
theorem blockNo_injective {a b : ℕ} : Function.Injective (blockNo (a := a) (b := b)) := by
  rintro (i | i) (j | j) h <;> have := i.2 <;> have := j.2 <;>
    simp only [blockNo, Sum.elim_inl, Sum.elim_inr] at h
  · congr 1; exact Fin.ext (by omega)
  · omega
  · omega
  · congr 1; exact Fin.ext (by omega)

/-- The rank function of the union. -/
theorem exists_blockRank {a b : ℕ} (P : Fin a ⊕ Fin b → Pack G v)
    (hdis : ∀ j j' u, u ∈ (P j).D → u ∈ (P j').D → j = j') :
    ∃ r : V → ℤ, r v = 0 ∧
      (∀ i, ∀ u ∈ (P (Sum.inl i)).D, r u < 0) ∧ (∀ i, ∀ u ∈ (P (Sum.inr i)).D, 0 < r u) ∧
      (∀ j j', blockNo j < blockNo j' → ∀ u ∈ (P j).D, ∀ w ∈ (P j').D, r u < r w) ∧
      (∀ i, ∀ u ∈ (P (Sum.inl i)).D, ∀ w ∈ (P (Sum.inl i)).D,
        r u < r w ↔ (P (Sum.inl i)).rk w < (P (Sum.inl i)).rk u) ∧
      (∀ i, ∀ u ∈ (P (Sum.inr i)).D, ∀ w ∈ (P (Sum.inr i)).D,
        r u < r w ↔ (P (Sum.inr i)).rk u < (P (Sum.inr i)).rk w) := by
  classical
  obtain ⟨N, hN⟩ := (Finset.univ.biUnion fun j => (P j).D.image fun u =>
    (P j).rk u - (P j).rk v + 1).exists_le
  have hN' : ∀ j, ∀ u ∈ (P j).D, 0 < (P j).rk u - (P j).rk v ∧ (P j).rk u - (P j).rk v < N := by
    intro j u hu
    have h1 := hN _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hu⟩)
    have h2 := (P j).first u hu
    omega
  let loc : Fin a ⊕ Fin b → V → ℤ := fun j u => match j with
    | Sum.inl i => N - ((P (Sum.inl i)).rk u - (P (Sum.inl i)).rk v)
    | Sum.inr i => (P (Sum.inr i)).rk u - (P (Sum.inr i)).rk v
  have hloc : ∀ j, ∀ u ∈ (P j).D, 0 < loc j u ∧ loc j u < N := by
    rintro (i | i) u hu <;> have := hN' _ u hu <;> simp only [loc] <;> omega
  let r : V → ℤ := fun u => if h : ∃ j, u ∈ (P j).D then
    blockNo h.choose * N + loc h.choose u else 0
  have hr : ∀ j, ∀ u ∈ (P j).D, r u = blockNo j * N + loc j u := by
    intro j u hu
    have h : ∃ j, u ∈ (P j).D := ⟨j, hu⟩
    have h2 : h.choose = j := hdis _ _ u h.choose_spec hu
    have h3 : r u = blockNo h.choose * N + loc h.choose u := dite_eq_left h
    rw [h3, h2]
  have hlo : ∀ j, ∀ u ∈ (P j).D, blockNo j * N < r u ∧ r u < (blockNo j + 1) * N := by
    intro j u hu
    have := hloc j u hu
    rw [hr j u hu, add_mul]
    constructor <;> omega
  have hNpos : ∀ j, ∀ u ∈ (P j).D, 0 < N := fun j u hu => by have := hloc j u hu; omega
  refine ⟨r, dite_eq_right ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, hj⟩; exact (P j).center_notMem hj
  · intro i u hu
    have h1 := hlo _ u hu
    have h2 := hNpos _ u hu
    have h3 : blockNo (Sum.inl i : Fin a ⊕ Fin b) + 1 ≤ 0 := by
      have := i.2; simp only [blockNo, Sum.elim_inl]; omega
    have := mul_nonpos_of_nonpos_of_nonneg h3 h2.le
    omega
  · intro i u hu
    have h1 := hlo _ u hu
    have h2 := hNpos _ u hu
    have h3 : 0 ≤ blockNo (Sum.inr i : Fin a ⊕ Fin b) := by simp [blockNo]
    have := mul_nonneg h3 h2.le
    omega
  · intro j j' hjj u hu w hw
    have h1 := hlo _ u hu
    have h2 := hlo _ w hw
    have h3 := hNpos _ u hu
    have := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.2 hjj) h3.le
    omega
  · intro i u hu w hw
    rw [hr _ u hu, hr _ w hw]; simp only [loc]; constructor <;> intro h <;> omega
  · intro i u hu w hw
    rw [hr _ u hu, hr _ w hw]; simp only [loc]; constructor <;> intro h <;> omega

/-- The place in the list of widths. -/
def placeEquiv {a l : ℕ} (k : Fin a → ℕ) (h : ∑ i, k i = l) : Fin l ≃ Σ i, Fin (k i) :=
  (finCongr h.symm).trans finSigmaFinEquiv.symm

/-- The value of `placeEquiv`: the places before the block plus the position in the block. -/
theorem placeEquiv_val {a l : ℕ} (k : Fin a → ℕ) (h : ∑ i, k i = l) (X : Fin l) :
    (X : ℕ) = ∑ j : Fin (placeEquiv k h X).1.val,
      k (Fin.castLE (placeEquiv k h X).1.2.le j) + ((placeEquiv k h X).2 : ℕ) := by
  have h1 := finSigmaFinEquiv_apply (n := k) (placeEquiv k h X)
  have h2 : finSigmaFinEquiv (placeEquiv k h X) = finCongr h.symm X := by simp [placeEquiv]
  rw [h2] at h1
  exact h1

/-- The block and the position of a place with a given number. -/
theorem placeEquiv_eq {a l : ℕ} (k : Fin a → ℕ) (h : ∑ i, k i = l) (X : Fin l) (i : Fin a)
    (c : Fin (k i)) (hX : (X : ℕ) = ∑ j : Fin i.val, k (Fin.castLE i.2.le j) + (c : ℕ)) :
    placeEquiv k h X = ⟨i, c⟩ := by
  have h1 := finSigmaFinEquiv_apply (n := k) ⟨i, c⟩
  have h2 : X = (placeEquiv k h).symm ⟨i, c⟩ := by
    refine Fin.ext ?_
    change (X : ℕ) = ((finSigmaFinEquiv ⟨i, c⟩ : Fin _) : ℕ)
    rw [h1, hX]
  rw [h2, Equiv.apply_symm_apply]

/-- The numbering of the places is monotone in the units. -/
theorem placeEquiv_mono {a l : ℕ} (k : Fin a → ℕ) (h : ∑ i, k i = l) {X Y : Fin l} (hXY : X < Y) :
    (placeEquiv k h X).1 ≤ (placeEquiv k h Y).1 := by
  by_contra hlt
  push Not at hlt
  have hX := placeEquiv_val k h X
  have hY := placeEquiv_val k h Y
  generalize placeEquiv k h X = p at *
  generalize placeEquiv k h Y = q at *
  obtain ⟨p, c⟩ := p
  obtain ⟨q, d⟩ := q
  simp only at hX hY hlt
  have key : ∑ j : Fin q.val, k (Fin.castLE q.2.le j) + k q ≤
      ∑ j : Fin p.val, k (Fin.castLE p.2.le j) := by
    have e : ∀ m : Fin a, ∑ j : Fin m.val, k (Fin.castLE m.2.le j) = ∑ j ∈ Finset.Iio m, k j := by
      intro m
      refine Finset.sum_bij (fun j _ => Fin.castLE m.2.le j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j _; exact Finset.mem_Iio.2 (show (j : ℕ) < m from j.2)
      · intro j _ j' _ h; exact Fin.castLE_injective _ h
      · intro j hj
        exact ⟨⟨j, Fin.lt_def.1 (Finset.mem_Iio.1 hj)⟩, Finset.mem_univ _, rfl⟩
    rw [e, e, add_comm, ← Finset.sum_insert (fun h => (Finset.mem_Iio.1 h).false)]
    refine Finset.sum_le_sum_of_subset fun j hj => ?_
    simp only [Finset.mem_insert, Finset.mem_Iio] at hj ⊢
    rcases hj with rfl | hj
    · exact hlt
    · exact hj.trans hlt
  have := d.2
  rw [Fin.lt_def] at hXY
  omega

/-- **The general construction of an arrangement at `v`** from packs on the left and on the right. -/
theorem exists_arrangement {W : Finset V} {a b l r : ℕ} (P : Fin a ⊕ Fin b → Pack G v)
    (hl : ∑ i, (P (Sum.inl i)).k = l) (hr : ∑ i, (P (Sum.inr i)).k = r)
    (hcover : ∀ u, u ∈ W ↔ u = v ∨ ∃ j, u ∈ (P j).D)
    (hdis : ∀ j j' u, u ∈ (P j).D → u ∈ (P j').D → j = j')
    (hedge : ∀ j j' u w, u ∈ (P j).D → w ∈ (P j').D → G.Adj u w → j = j') :
    ∃ (rk : V → ℤ) (hrk : Set.InjOn rk W)
      (A : Arrangement (OGraph.induce G W rk hrk) v l r (Fin a ⊕ Fin b)),
      (∀ (h : 0 < a) (x : V), x ∈ (P (Sum.inl ⟨0, h⟩)).D →
        (∀ d ∈ (P (Sum.inl ⟨0, h⟩)).D, (P (Sum.inl ⟨0, h⟩)).rk d ≤ (P (Sum.inl ⟨0, h⟩)).rk x) →
        ∀ w ∈ W, rk x ≤ rk w) ∧
      (∀ X, A.width (A.unitAt X) = (P (A.unitAt X)).k) ∧
      (∀ X, (P (A.unitAt X)).Full → A.IsFull X) ∧
      (∀ (X : Fin l) (i : Fin a) (c : ℕ), c < (P (Sum.inl i)).k →
        (X : ℕ) = ∑ j : Fin i.val, (P (Sum.inl (Fin.castLE i.2.le j))).k + c →
        A.unitAt (Sum.inl X) = Sum.inl i) ∧
      (∀ (X : Fin r) (i : Fin b) (c : ℕ), c < (P (Sum.inr i)).k →
        (X : ℕ) = ∑ j : Fin i.val, (P (Sum.inr (Fin.castLE i.2.le j))).k + c →
        A.unitAt (Sum.inr X) = Sum.inr i) := by
  classical
  obtain ⟨rk, h0, hneg, hpos, hblock, hinl, hinr⟩ := exists_blockRank P hdis
  have hvW : v ∈ W := (hcover v).2 (Or.inl rfl)
  have hne0 : ∀ j, ∀ u ∈ (P j).D, rk u ≠ 0 := by
    rintro (i | i) u hu
    · exact (hneg i u hu).ne
    · exact (hpos i u hu).ne'
  have hrk : Set.InjOn rk W := by
    intro u hu w hw huw
    rcases (hcover u).1 hu with rfl | ⟨j, hj⟩ <;> rcases (hcover w).1 hw with rfl | ⟨j', hj'⟩
    · rfl
    · exact absurd (huw.symm.trans h0) (hne0 _ w hj')
    · exact absurd (huw.trans h0) (hne0 _ u hj)
    · have hjj : j = j' := by
        by_contra hne
        rcases lt_or_gt_of_ne (blockNo_injective.ne hne) with h | h
        · exact (hblock _ _ h u hj w hj').ne huw
        · exact (hblock _ _ h w hj' u hj).ne' huw
      subst hjj
      apply (P j).inj (by simp [hj]) (by simp [hj'])
      rcases j with i | i
      · have h1 := hinl i u hj w hj'
        have h2 := hinl i w hj' u hj
        omega
      · have h1 := hinr i u hj w hj'
        have h2 := hinr i w hj' u hj
        omega
  have hcov : ∀ u, u ∈ (OGraph.induce G W rk hrk).verts ↔ u = v ∨ ∃ j, u ∈ (P j).D := hcover
  have hso1 : ∀ i, (OGraph.induce G (insert v (P (Sum.inl i)).D) (P (Sum.inl i)).rk
      (P (Sum.inl i)).inj).reverse.SameOrder ((OGraph.induce G W rk hrk).sub
        (insert v (P (Sum.inl i)).D) (insert_subset_of_cover hvW hcov (Sum.inl i))) := by
    intro i
    have hs := insert_subset_of_cover hvW hcov (Sum.inl i)
    refine ⟨?_, rfl, fun u hu w hw => ?_⟩
    · ext x y
      exact ⟨fun h => ⟨⟨h.1, hs h.2.1, hs h.2.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    · change -(P (Sum.inl i)).rk u < -(P (Sum.inl i)).rk w ↔ rk u < rk w
      rw [neg_lt_neg_iff]
      rcases Finset.mem_insert.1 hu with rfl | hu <;> rcases Finset.mem_insert.1 hw with rfl | hw
      · simp
      · have h1 := hneg i w hw; have h2 := (P (Sum.inl i)).first w hw
        rw [h0]; constructor <;> intro h <;> omega
      · have h1 := hneg i u hu; have h2 := (P (Sum.inl i)).first u hu
        rw [h0]; constructor <;> intro h <;> omega
      · exact (hinl i u hu w hw).symm
  have hso2 : ∀ i, (OGraph.induce G (insert v (P (Sum.inr i)).D) (P (Sum.inr i)).rk
      (P (Sum.inr i)).inj).SameOrder ((OGraph.induce G W rk hrk).sub
        (insert v (P (Sum.inr i)).D) (insert_subset_of_cover hvW hcov (Sum.inr i))) := by
    intro i
    have hs := insert_subset_of_cover hvW hcov (Sum.inr i)
    refine ⟨?_, rfl, fun u hu w hw => ?_⟩
    · ext x y
      exact ⟨fun h => ⟨⟨h.1, hs h.2.1, hs h.2.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    · change (P (Sum.inr i)).rk u < (P (Sum.inr i)).rk w ↔ rk u < rk w
      rcases Finset.mem_insert.1 hu with rfl | hu <;> rcases Finset.mem_insert.1 hw with rfl | hw
      · simp
      · have h1 := hpos i w hw; have h2 := (P (Sum.inr i)).first w hw
        rw [h0]; constructor <;> intro h <;> omega
      · have h1 := hpos i u hu; have h2 := (P (Sum.inr i)).first u hu
        rw [h0]; constructor <;> intro h <;> omega
      · exact (hinr i u hu w hw).symm
  let pl : Place l r ≃ Σ j, Fin (P j).k :=
    (Equiv.sumCongr (placeEquiv (fun i => (P (Sum.inl i)).k) hl)
      (placeEquiv (fun i => (P (Sum.inr i)).k) hr)).trans
      (Equiv.sumSigmaDistrib fun j => Fin (P j).k).symm
  have pl1 : ∀ X, (pl (Sum.inl X)).1 = Sum.inl (placeEquiv (fun i => (P (Sum.inl i)).k) hl X).1 :=
    fun X => rfl
  have pl2 : ∀ X, (pl (Sum.inr X)).1 = Sum.inr (placeEquiv (fun i => (P (Sum.inr i)).k) hr X).1 :=
    fun X => rfl
  let A : Arrangement (OGraph.induce G W rk hrk) v l r (Fin a ⊕ Fin b) :=
    { center_mem := hvW
      part := fun j => (P j).D
      part_nonempty := fun j => (P j).nonempty
      center_notMem := fun j => (P j).center_notMem
      cover := hcov
      part_disjoint := hdis
      no_edge := fun j j' x y hx hy h => hedge j j' x y hx hy h.1
      width := fun j => (P j).k
      width_eq := fun j => (P j).width
      unit := sideUnit P
      isUnit := by
        rintro (i | i)
        · exact (P (Sum.inl i)).isUnit.reverse.sameOrder (hso1 i)
        · exact (P (Sum.inr i)).isUnit.sameOrder (hso2 i)
      place := pl
      left_lt := fun X x hx => by
        rw [pl1] at hx
        change rk x < rk v
        rw [h0]; exact hneg _ x hx
      right_lt := fun X x hx => by
        rw [pl2] at hx
        change rk v < rk x
        rw [h0]; exact hpos _ x hx
      left_order := fun X Y h hne x hx y hy => by
        rw [pl1] at hx hy hne
        rw [pl1] at hne
        refine hblock _ _ ?_ x hx y hy
        have h1 := lt_of_le_of_ne (placeEquiv_mono _ hl h) fun e => hne (congrArg Sum.inl e)
        rw [Fin.lt_def] at h1
        simp only [blockNo, Sum.elim_inl]; omega
      right_order := fun X Y h hne x hx y hy => by
        rw [pl2] at hx hy hne
        rw [pl2] at hne
        refine hblock _ _ ?_ x hx y hy
        have h1 := lt_of_le_of_ne (placeEquiv_mono _ hr h) fun e => hne (congrArg Sum.inr e)
        rw [Fin.lt_def] at h1
        simp only [blockNo, Sum.elim_inr]; omega }
  refine ⟨rk, hrk, A, ?_, fun X => rfl, ?_, ?_, ?_⟩
  · intro h x hx hmax w hw
    rcases (hcover w).1 hw with rfl | ⟨i | i, hi⟩
    · rw [h0]; exact (hneg _ x hx).le
    · by_cases hi0 : i = ⟨0, h⟩
      · subst hi0
        have h1 := hinl _ w hi x hx
        have h2 := hmax w hi
        by_contra h3
        exact absurd (h1.1 (not_le.1 h3)) (not_lt.2 h2)
      · refine (hblock _ _ ?_ x hx w hi).le
        have : (i : ℕ) ≠ 0 := fun e => hi0 (Fin.ext e)
        simp only [blockNo, Sum.elim_inl]; omega
    · exact ((hneg _ x hx).trans (hpos _ w hi)).le
  · intro X
    change (P (A.unitAt X)).Full → IsFullUnit (A.loc (A.unitAt X)) v (P (A.unitAt X)).k
      (sideUnit P (A.unitAt X))
    generalize A.unitAt X = j
    intro hf
    rcases j with i | i
    · exact IsFullUnit.sameOrder (IsFullUnit.reverse hf) (hso1 i)
    · exact IsFullUnit.sameOrder hf (hso2 i)
  · intro X i c hc hX
    have := placeEquiv_eq (fun i => (P (Sum.inl i)).k) hl X i ⟨c, hc⟩ hX
    change (pl (Sum.inl X)).1 = _
    rw [pl1, this]
  · intro X i c hc hX
    have := placeEquiv_eq (fun i => (P (Sum.inr i)).k) hr X i ⟨c, hc⟩ hX
    change (pl (Sum.inr X)).1 = _
    rw [pl2, this]

end Eppdc.Leaf
