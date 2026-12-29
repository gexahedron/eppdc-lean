module

public import Eppdc.Double.Groups
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Assembly of a left boundary, arms with centres and a right boundary

This is the form of Lemma `A1:assemble` that is needed for the products in which the left boundary or
some heads have been changed (Lemmas `double:delete` and `double:link`).

* `middleStarts ℓ m`, `rightStarts m`: the starts of the arms with centres and of the right boundary.
* `LeftSide ℓ bs`: the blocks `bs` form a left boundary that connects `0, …, ℓ - 2, ℓ`.
* `MiddlePart`: the heads, their centres and the right boundary.
* `flexible_assembly`: the product is flexible if its inventory is twice the sum of the edges.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Eppdc.Double

open Eppdc.Joining

/-- The starts of the arms with centres: `j⁻` for `2ℓ ≤ j ≤ m` and `j⁺` for `0 ≤ j ≤ m - 10`. -/
def middleStarts (ℓ m : ℕ) : Finset (Start ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.univ).filter fun s =>
    (s.2 = true ∧ s.1 + 10 ≤ m) ∨ (s.2 = false ∧ 2 * ℓ ≤ s.1)

/-- The starts of the reflected right boundary: `j⁺` for `m - 9 ≤ j ≤ m`. -/
def rightStarts (m : ℕ) : Finset (Start ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.univ).filter fun s => s.2 = true ∧ m < s.1 + 10

theorem mem_middleStarts {ℓ m : ℕ} {s : Start ℕ} : s ∈ middleStarts ℓ m ↔
    s.1 ≤ m ∧ ((s.2 = true ∧ s.1 + 10 ≤ m) ∨ (s.2 = false ∧ 2 * ℓ ≤ s.1)) := by
  rw [middleStarts, Finset.mem_filter, mem_prod_univ, Finset.mem_range, Nat.lt_succ_iff]

theorem mem_rightStarts {m : ℕ} {s : Start ℕ} : s ∈ rightStarts m ↔
    s.1 ≤ m ∧ s.2 = true ∧ m < s.1 + 10 := by
  rw [rightStarts, Finset.mem_filter, mem_prod_univ, Finset.mem_range, Nat.lt_succ_iff]

/-- The coefficient of `⟨u, v⟩` in the inventory of a product of blocks. -/
def blocksInv (bs : List Blk) (u v : ℕ) : ℕ :=
  (bs.flatMap fun b : Blk => pairsOf b.hd).count (min u v, max u v)

/-- The blocks `bs` form a left boundary at the starts `0⁻, …, (2ℓ - 1)⁻`: two words end at each of
`0, …, ℓ - 2`, one word ends at each of `ℓ - 1` and `ℓ`, and the sets that are connected by the
blocks link `0, …, ℓ - 2, ℓ`. -/
structure LeftSide (ℓ : ℕ) (bs : List Blk) : Prop where
  ok : ∀ b ∈ bs, b.ok = true
  starts : (bs.flatMap Blk.st).Perm ((List.range' 0 (2 * ℓ)).map fun i => (i, false))
  targets : ∀ v, (bs.flatMap fun b : Blk => lasts b.hd).count (some v) =
    if v + 2 ≤ ℓ then 2 else if v ≤ ℓ then 1 else 0
  link : ∀ x, x + 2 ≤ ℓ ∨ x = ℓ → x ∈ linkRound bs (linkRound bs (linkRound bs [0]))

/-- The heads with their centres and the right boundary: for every start `s` in `middleStarts ℓ m` a
head `head s` with the centre `centre s`, where every `k` with `ℓ ≤ k ≤ m - 5` is the centre of
exactly two of these heads, and a reflected `5`-boundary `𝔅R` at `m⁺, …, (m - 9)⁺` with the
inventory `IR`. -/
structure MiddlePart (ℓ m : ℕ) (head : Start ℕ → List ℕ) (centre : Start ℕ → ℕ)
    (𝔅R : Set (Start ℕ → List ℕ)) (IR : ℕ → ℕ → ℕ) : Prop where
  centre_mem : ∀ s ∈ middleStarts ℓ m, ℓ ≤ centre s ∧ centre s + 5 ≤ m
  centre_two : ∀ k, ℓ ≤ k → k + 5 ≤ m →
    ∃ s s', s ≠ s' ∧ (middleStarts ℓ m).filter (fun t => centre t = k) = {s, s'}
  isHead : ∀ s ∈ middleStarts ℓ m, IsHead s (centre s) (head s)
  right : IsBlock (mkGraph 0 (m + 1) fun _ _ => true) (rightStarts m) 𝔅R IR
    fun v => if v ≤ m ∧ m ≤ v + 3 then 2 else if v + 4 = m ∨ v + 5 = m then 1 else 0
  right_conn : Connects (rightStarts m) 𝔅R {u | m ≤ u + 5 ∧ u ≤ m}

/-- The coefficient of `⟨u, v⟩` in the inventory of the arms with centres and the right boundary. -/
def middleInv (ℓ m : ℕ) (head : Start ℕ → List ℕ) (IR : ℕ → ℕ → ℕ) (u v : ℕ) : ℕ :=
  ∑ s ∈ middleStarts ℓ m, ec (head s) u v + ∑ k ∈ Finset.Icc ℓ (m - 5), tailInv k u v + IR u v

variable {ℓ m : ℕ} {head : Start ℕ → List ℕ} {centre : Start ℕ → ℕ}
  {𝔅R : Set (Start ℕ → List ℕ)} {IR : ℕ → ℕ → ℕ}

theorem sum_centreTargets (hℓ : ℓ = 5 ∨ ℓ = 6) (hm : ℓ + 5 ≤ m) (v : ℕ) :
    ∑ k ∈ Finset.Icc ℓ (m - 5), ((if v = k - 1 then 1 else 0) + if v = k + 1 then 1 else 0) =
      (if ℓ ≤ v + 1 ∧ v + 6 ≤ m then 1 else 0) + if ℓ + 1 ≤ v ∧ v + 4 ≤ m then 1 else 0 := by
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_congr rfl (g := fun k => if v + 1 = k then 1 else 0) fun k hk => by
      have := Finset.mem_Icc.1 hk
      exact if_congr (by omega) rfl rfl, Finset.sum_ite_eq]
    exact if_congr (by rw [Finset.mem_Icc]; omega) rfl rfl
  · by_cases h : 1 ≤ v
    · rw [Finset.sum_congr rfl (g := fun k => if v - 1 = k then 1 else 0) fun k hk => by
        have := Finset.mem_Icc.1 hk
        exact if_congr (by omega) rfl rfl, Finset.sum_ite_eq]
      exact if_congr (by rw [Finset.mem_Icc]; omega) rfl rfl
    · rw [ite_eq_right (by omega)]
      exact Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)

/-- **Assembly**: the product of a left boundary, of the pairs of arms with centres and of the right
boundary is a flexible set of systems on `D` if the total inventory is twice the sum of the edges of
`D`.  In every member the arm at a middle start is its head followed by a tail, and the arms at the
starts of the left boundary are those of a member of the left boundary. -/
theorem flexible_assembly (hℓ : ℓ = 5 ∨ ℓ = 6) (hm : ℓ + 5 ≤ m) {bs : List Blk} {D : OGraph ℕ}
    (hverts : ∀ u, u ∈ D.verts ↔ u ≤ m) (hr : ∀ u, D.rank u = (u : ℤ)) (L : LeftSide ℓ bs)
    (H : MiddlePart ℓ m head centre 𝔅R IR)
    (hadj : ∀ u v, D.graph.Adj u v → blocksInv bs u v + middleInv ℓ m head IR u v = 2)
    (hnot : ∀ u v, ¬ D.graph.Adj u v → blocksInv bs u v + middleInv ℓ m head IR u v = 0) :
    ∃ 𝔖 : Set (Start ℕ → List ℕ), FlexibleSet D 𝔖 ∧ ∀ σ ∈ 𝔖, σ ∈ prodSet bs ∧
      ∀ s ∈ middleStarts ℓ m, σ s = head s ++ [centre s - 1, centre s + 1] ∨
        σ s = head s ++ [centre s + 1, centre s - 1] := by
  classical
  obtain ⟨L1, L2, L4, L5⟩ := L
  let ι := Fin bs.length ⊕ ({k // k ∈ Finset.Icc ℓ (m - 5)} ⊕ Unit)
  let T : ι → Finset (Start ℕ) := Sum.elim (fun i => (bs[i]).st.toFinset)
    (Sum.elim (fun k => (middleStarts ℓ m).filter fun s => centre s = k.1) fun _ => rightStarts m)
  let 𝔅 : ι → Set (Start ℕ → List ℕ) := Sum.elim (fun i => (bs[i]).fam)
    (Sum.elim (fun k => centreFam head
      ((middleStarts ℓ m).filter fun s => centre s = k.1) k.1) fun _ => 𝔅R)
  let I : ι → ℕ → ℕ → ℕ := Sum.elim
    (fun i u v => (pairsOf (bs[i]).hd).count (min u v, max u v))
    (Sum.elim (fun k u v => ∑ s ∈ (middleStarts ℓ m).filter (fun s => centre s = k.1),
      ec (head s) u v + tailInv k.1 u v) fun _ => IR)
  let τ : ι → ℕ → ℕ := Sum.elim (fun i v => (lasts (bs[i]).hd).count (some v))
    (Sum.elim (fun k v => (if v = k.1 - 1 then 1 else 0) + if v = k.1 + 1 then 1 else 0)
      fun _ v => if v ≤ m ∧ m ≤ v + 3 then 2 else if v + 4 = m ∨ v + 5 = m then 1 else 0)
  let 𝒰 : ι → Set ℕ := Sum.elim (fun i => {u | u ∈ (bs[i]).conn})
    (Sum.elim (fun k => {u | u = k.1 - 1 ∨ u = k.1 + 1}) fun _ => {u | m ≤ u + 5 ∧ u ≤ m})
  have hget : ∀ i : Fin bs.length, bs[i] ∈ bs := fun i => List.getElem_mem _
  have hB : ∀ i, IsBlock (D) (T i) (𝔅 i) (I i) (τ i) := by
    rintro (i | k | _)
    · exact Blk.isBlock (L1 _ (hget i)) hr
    · obtain ⟨k, hk⟩ := k
      have hk' := Finset.mem_Icc.1 hk
      obtain ⟨s, s', hss, hT⟩ := H.centre_two k hk'.1 (by omega)
      have hs : s ∈ (middleStarts ℓ m).filter fun t => centre t = k := by rw [hT]; simp
      have hs' : s' ∈ (middleStarts ℓ m).filter fun t => centre t = k := by rw [hT]; simp
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hs
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hs'
      have h1 := H.isHead _ a1
      have h2 := H.isHead _ b1
      rw [a2] at h1
      rw [b2] at h2
      simp only [T, 𝔅, I, τ, Sum.elim_inr, Sum.elim_inl]
      rw [hT]
      exact isBlock_centre hr (by omega) hss h1 h2
    · exact ⟨H.right.nonempty, H.right.head, H.right.nodup, fun β hβ s hs u hu => by
        have := H.right.sign β hβ s hs u hu
        unfold SignOK at this ⊢
        rwa [hr, hr], H.right.inv,
        H.right.tgt⟩
  have hleft : ∀ s : Start ℕ, (∃ i : Fin bs.length, s ∈ (bs[i]).st.toFinset) ↔
      s.2 = false ∧ s.1 < 2 * ℓ := by
    intro s
    have h1 := L2.mem_iff (a := s)
    rw [List.mem_flatMap, List.mem_map] at h1
    have h2 : (∃ a ∈ List.range' 0 (2 * ℓ), (a, false) = s) ↔ s.2 = false ∧ s.1 < 2 * ℓ := by
      obtain ⟨j, ε⟩ := s
      constructor
      · rintro ⟨a, ha, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        have := List.mem_range'_1.1 ha
        exact ⟨rfl, by dsimp only; omega⟩
      · rintro ⟨rfl, h⟩
        exact ⟨j, List.mem_range'_1.2 (by dsimp only at h; omega), rfl⟩
    rw [← h2, ← h1]
    constructor
    · rintro ⟨i, h⟩
      exact ⟨_, hget i, List.mem_toFinset.1 h⟩
    · rintro ⟨b, hb, h⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
      exact ⟨⟨i, hi⟩, List.mem_toFinset.2 h⟩
  have hTk : ∀ k s, s ∈ T (Sum.inr (Sum.inl k)) ↔ s ∈ middleStarts ℓ m ∧ centre s = k.1 :=
    fun k s => Finset.mem_filter
  have hdisj : Pairwise fun i j => Disjoint (T i) (T j) := by
    have hnod : (bs.flatMap Blk.st).Nodup := L2.nodup_iff.2
      (List.Nodup.map (fun a b e => (Prod.mk.inj e).1) List.nodup_range')
    have hp := (List.nodup_flatMap.1 hnod).2
    rw [List.pairwise_iff_getElem] at hp
    have c1 : ∀ i k, Disjoint (T (Sum.inl i)) (T (Sum.inr (Sum.inl k))) := by
      intro i k
      refine Finset.disjoint_left.2 fun s h1 h2 => ?_
      have h3 := (hleft s).1 ⟨i, h1⟩
      have h4 := mem_middleStarts.1 ((hTk k s).1 h2).1
      rw [h3.1] at h4
      simp only [Bool.false_eq_true, false_and, true_and, false_or] at h4
      omega
    have c2 : ∀ i x, Disjoint (T (Sum.inl i)) (T (Sum.inr (Sum.inr x))) := by
      intro i x
      refine Finset.disjoint_left.2 fun s h1 h2 => ?_
      have h3 := (hleft s).1 ⟨i, h1⟩
      have h4 := (mem_rightStarts.1 h2).2.1
      rw [h3.1] at h4
      cases h4
    have c3 : ∀ k x, Disjoint (T (Sum.inr (Sum.inl k))) (T (Sum.inr (Sum.inr x))) := by
      intro k x
      refine Finset.disjoint_left.2 fun s h1 h2 => ?_
      have h3 := mem_middleStarts.1 ((hTk k s).1 h1).1
      have h4 := mem_rightStarts.1 h2
      rw [h4.2.1] at h3
      simp only [Bool.true_eq_false, false_and, true_and, or_false] at h3
      omega
    rintro (i | k | x) (j | l | y) hij
    · change Disjoint (bs[i]).st.toFinset (bs[j]).st.toFinset
      rw [List.disjoint_toFinset_iff_disjoint]
      have hij' : i ≠ j := fun e => hij (by rw [e])
      rcases lt_or_gt_of_ne hij' with h | h
      · exact hp i j i.2 j.2 h
      · exact (hp j i j.2 i.2 h).symm
    · exact c1 i l
    · exact c2 i y
    · exact (c1 j k).symm
    · refine Finset.disjoint_left.2 fun s h1 h2 => hij ?_
      rw [show k = l from Subtype.ext (((hTk k s).1 h1).2.symm.trans ((hTk l s).1 h2).2)]
    · exact c3 k y
    · exact (c2 j x).symm
    · exact (c3 l x).symm
    · exact absurd rfl hij
  have hcov : ∀ s, s ∈ (D).starts ↔ ∃ i, s ∈ T i := by
    intro s
    rw [OGraph.mem_starts, hverts]
    constructor
    · intro hs
      by_cases h1 : s.2 = false ∧ s.1 < 2 * ℓ
      · obtain ⟨i, hi⟩ := (hleft s).2 h1
        exact ⟨Sum.inl i, hi⟩
      by_cases h2 : s ∈ middleStarts ℓ m
      · have := H.centre_mem s h2
        exact ⟨Sum.inr (Sum.inl ⟨centre s, Finset.mem_Icc.2 ⟨this.1, by omega⟩⟩),
          (hTk _ s).2 ⟨h2, rfl⟩⟩
      · refine ⟨Sum.inr (Sum.inr ()), mem_rightStarts.2 ?_⟩
        rw [mem_middleStarts] at h2
        obtain ⟨j, _ | _⟩ := s
        · simp only [Bool.false_eq_true, false_and, true_and, false_or] at h1 h2
          dsimp only at hs
          omega
        · simp only [Bool.true_eq_false, false_and, true_and, or_false] at h1 h2
          dsimp only at hs ⊢
          exact ⟨hs, rfl, by omega⟩
    · rintro ⟨i | k | x, h⟩
      · have := (hleft s).1 ⟨i, h⟩; omega
      · exact (mem_middleStarts.1 ((hTk k s).1 h).1).1
      · exact (mem_rightStarts.1 h).1
  -- the inventories
  have hsum : ∀ u v, ∑ i, I i u v = blocksInv bs u v + middleInv ℓ m head IR u v := by
    intro u v
    have e1 : ∑ i : Fin bs.length, I (Sum.inl i) u v = blocksInv bs u v :=
      sum_fin_flatMap (fun b => pairsOf b.hd) _ bs
    have e2 : ∑ k : {k // k ∈ Finset.Icc ℓ (m - 5)}, I (Sum.inr (Sum.inl k)) u v =
        ∑ s ∈ middleStarts ℓ m, ec (head s) u v +
          ∑ k ∈ Finset.Icc ℓ (m - 5), tailInv k u v := by
      have e3 : ∀ k : {k // k ∈ Finset.Icc ℓ (m - 5)}, I (Sum.inr (Sum.inl k)) u v =
          (fun k => ∑ s ∈ (middleStarts ℓ m).filter (fun s => centre s = k),
            ec (head s) u v + tailInv k u v) k.1 := fun k => rfl
      rw [Finset.sum_congr rfl fun k _ => e3 k, Finset.sum_coe_sort (Finset.Icc ℓ (m - 5))
        (fun k => ∑ s ∈ (middleStarts ℓ m).filter (fun s => centre s = k),
          ec (head s) u v + tailInv k u v), Finset.sum_add_distrib,
        Finset.sum_fiberwise_of_maps_to]
      intro s hs
      have := H.centre_mem s hs
      exact Finset.mem_Icc.2 ⟨this.1, by omega⟩
    have e4 : ∑ x : Unit, I (Sum.inr (Sum.inr x)) u v = IR u v := by simp [I]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, e1, e2, e4]
    rfl
  refine ⟨prodBlocks T 𝔅, flexibleSet_of_blocks hB hdisj hcov
    (fun u v h => by rw [hsum, hadj u v h]) (fun u v h => by rw [hsum, hnot u v h])
    (fun v hv => ?_) 𝒰 (fun i => ⟨i, ?_⟩) ?_, fun σ hσ => ⟨fun b hb => ?_, fun s hs => ?_⟩⟩
  · have hv' := (hverts v).1 hv
    have e1 : ∑ i : Fin bs.length, τ (Sum.inl i) v =
        if v + 2 ≤ ℓ then 2 else if v ≤ ℓ then 1 else 0 := by
      rw [← L4]
      exact sum_fin_flatMap (fun b => lasts b.hd) _ bs
    have e2 : ∑ k : {k // k ∈ Finset.Icc ℓ (m - 5)}, τ (Sum.inr (Sum.inl k)) v =
        (if ℓ ≤ v + 1 ∧ v + 6 ≤ m then 1 else 0) + if ℓ + 1 ≤ v ∧ v + 4 ≤ m then 1 else 0 := by
      rw [← sum_centreTargets hℓ hm]
      exact Finset.sum_coe_sort (Finset.Icc ℓ (m - 5))
        fun k => (if v = k - 1 then 1 else 0) + if v = k + 1 then 1 else 0
    have e4 : ∑ x : Unit, τ (Sum.inr (Sum.inr x)) v =
        if v ≤ m ∧ m ≤ v + 3 then 2 else if v + 4 = m ∨ v + 5 = m then 1 else 0 := by simp [τ]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, e1, e2, e4]
    split_ifs <;> omega
  · rcases i with i | k | x
    · exact Blk.connects (L1 _ (hget i))
    · obtain ⟨k, hk⟩ := k
      have hk' := Finset.mem_Icc.1 hk
      obtain ⟨s, s', hss, hT⟩ := H.centre_two k hk'.1 (by omega)
      simp only [T, 𝔅, 𝒰, Sum.elim_inr, Sum.elim_inl]
      rw [hT]
      exact connects_centre (by omega) hss
    · exact H.right_conn
  · -- the sets link all vertices
    set r : ℕ → ℕ → Prop := fun a b => ∃ i, a ∈ 𝒰 i ∧ b ∈ 𝒰 i with hrdef
    have hrs : ∀ a b, r a b → r b a := fun a b ⟨i, h, h'⟩ => ⟨i, h', h⟩
    have hrel : ∀ b ∈ bs, ∀ x ∈ b.conn, ∀ y ∈ b.conn, r x y := by
      intro b hb x hx y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
      exact ⟨Sum.inl ⟨i, hi⟩, hx, hy⟩
    have h0 : ∀ a, (a + 2 ≤ ℓ ∨ a = ℓ) → Relation.ReflTransGen r 0 a := by
      intro a ha
      refine linkRound_spec hrel _ (linkRound_spec hrel _ (linkRound_spec hrel [0] ?_)) a
        (L5 a ha)
      intro x hx
      obtain rfl : x = 0 := by simpa using hx
      exact Relation.ReflTransGen.refl
    have hlink := link_all (ℓ := ℓ) (m := m) (r := Relation.ReflTransGen r) hℓ
      hm (fun a b h => reflTransGen_symm hrs h)
      (fun a b ha hb => (reflTransGen_symm hrs (h0 a ha)).trans (h0 b hb))
      (fun k hk hk' => Relation.ReflTransGen.single
        ⟨Sum.inr (Sum.inl ⟨k, Finset.mem_Icc.2 ⟨hk, by omega⟩⟩), Or.inl rfl, Or.inr rfl⟩)
      (fun a b h1 h2 h3 h4 => Relation.ReflTransGen.single
        ⟨Sum.inr (Sum.inr ()), ⟨h1, h2⟩, ⟨h3, h4⟩⟩)
    intro u hu w hw
    have := hlink u ((hverts u).1 hu) w ((hverts w).1 hw)
    rwa [Relation.reflTransGen_eq_self] at this
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    obtain ⟨β, hβ, h⟩ := hσ (Sum.inl ⟨i, hi⟩)
    have e : (bs[i]).st.map σ = (bs[i]).st.map β :=
      List.map_congr_left fun s hs => h s (List.mem_toFinset.2 hs)
    rw [e]
    exact hβ
  · have hc := H.centre_mem s hs
    obtain ⟨β, ⟨s₀, -, hβ⟩, h⟩ := hσ (Sum.inr (Sum.inl ⟨centre s, Finset.mem_Icc.2
      ⟨hc.1, by omega⟩⟩))
    have hs' : s ∈ T (Sum.inr (Sum.inl ⟨centre s, Finset.mem_Icc.2 ⟨hc.1, by omega⟩⟩)) :=
      (hTk _ s).2 ⟨hs, rfl⟩
    rw [h s hs', hβ s hs']
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

end Eppdc.Double
