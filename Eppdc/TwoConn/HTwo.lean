module

public import Eppdc.TwoConn.Orders

/-!
# Deletion leaving a 2-connected graph (Lemma `ind:Htwo`)

* `orderTo_of_natOrder`: transport of an explicit flexible order with five vertices.
* `orderTo_star`: the graph `G₅` in the case `(2,2,2)` with non-adjacent `w, w'`.
* `hasFlexibleOrderFrom_seven`: the case `n = 7`.
* `hasFlexibleOrderFrom_Htwo`: Lemma `ind:Htwo`.
-/

@[expose] public section

namespace Eppdc.TwoConn

open SimpleGraph Joining

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W R : Finset V} {x : V}

/-- An explicit flexible order on `Fin 5`, transported to five vertices of `G`. -/
theorem orderTo_of_natOrder {K : SimpleGraph (Fin 5)} (h : IsFlexible (natOrder K)) {φ : Fin 5 → V}
    (hφ : Function.Injective φ) (hadj : ∀ i j, i < j → (G.Adj (φ i) (φ j) ↔ K.Adj i j))
    {S : Finset V} (hS : ∀ v, v ∈ S ↔ ∃ i, φ i = v) : OrderTo G S (φ 0) (φ 4) R := by
  obtain ⟨r, hr, h1, h2⟩ := exists_order_of_embedding (K := natOrder K) (fun v => Finset.mem_univ v)
    hφ hS (adj_iff_of_lt hadj) h
  have h3 : ∀ i, r (φ i) = (i.1 : ℤ) := h1
  refine orderTo_of_greatest (r := r) (hr := hr) (fun v hv => ?_) (fun v hv => ?_) h2
  · obtain ⟨i, rfl⟩ := (hS v).1 hv
    rw [h3, h3]; simp
  · obtain ⟨i, rfl⟩ := (hS v).1 hv
    rw [h3, h3]
    have := i.2
    have : ((4 : Fin 5) : ℕ) = 4 := rfl
    omega

omit [DecidableEq V] in
theorem injective_five {a b c d e : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e)
    (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    Function.Injective (![a, b, c, d, e] : Fin 5 → V) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm,
      h6.symm, h7.symm, h8.symm, h9.symm, h10.symm]

omit [DecidableEq V] in
/-- The adjacencies between five vertices, one pair at a time. -/
theorem adj_five {K : SimpleGraph (Fin 5)} {a b c d e : V} (h01 : G.Adj a b ↔ K.Adj 0 1)
    (h02 : G.Adj a c ↔ K.Adj 0 2) (h03 : G.Adj a d ↔ K.Adj 0 3) (h04 : G.Adj a e ↔ K.Adj 0 4)
    (h12 : G.Adj b c ↔ K.Adj 1 2) (h13 : G.Adj b d ↔ K.Adj 1 3) (h14 : G.Adj b e ↔ K.Adj 1 4)
    (h23 : G.Adj c d ↔ K.Adj 2 3) (h24 : G.Adj c e ↔ K.Adj 2 4) (h34 : G.Adj d e ↔ K.Adj 3 4) :
    ∀ i j : Fin 5, i < j →
      (G.Adj ((![a, b, c, d, e] : Fin 5 → V) i) ((![a, b, c, d, e] : Fin 5 → V) j) ↔ K.Adj i j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | assumption

omit [DecidableEq V] in
theorem adj_seven321 {a b c d e : V} (h01 : G.Adj a b) (h02 : G.Adj a c) (h03 : ¬ G.Adj a d)
    (h04 : ¬ G.Adj a e) (h12 : G.Adj b c) (h13 : G.Adj b d)
    (h14 : ¬ G.Adj b e) (h23 : G.Adj c d) (h24 : ¬ G.Adj c e) (h34 : G.Adj d e) :
    ∀ i j : Fin 5, i < j → (G.Adj ((![a, b, c, d, e] : Fin 5 → V) i)
      ((![a, b, c, d, e] : Fin 5 → V) j) ↔ seven321.Adj i j) :=
  adj_five (iff_of_true h01 (by simp [seven321])) (iff_of_true h02 (by simp [seven321]))
    (iff_of_false h03 (by simp [seven321])) (iff_of_false h04 (by simp [seven321]))
    (iff_of_true h12 (by simp [seven321])) (iff_of_true h13 (by simp [seven321]))
    (iff_of_false h14 (by simp [seven321])) (iff_of_true h23 (by simp [seven321]))
    (iff_of_false h24 (by simp [seven321])) (iff_of_true h34 (by simp [seven321]))

omit [DecidableEq V] in
theorem adj_seven231 {a b c d e : V} (h01 : G.Adj a b) (h02 : ¬ G.Adj a c) (h03 : ¬ G.Adj a d)
    (h04 : ¬ G.Adj a e) (h12 : G.Adj b c) (h13 : G.Adj b d)
    (h14 : ¬ G.Adj b e) (h23 : G.Adj c d) (h24 : G.Adj c e) (h34 : G.Adj d e) :
    ∀ i j : Fin 5, i < j → (G.Adj ((![a, b, c, d, e] : Fin 5 → V) i)
      ((![a, b, c, d, e] : Fin 5 → V) j) ↔ seven231.Adj i j) :=
  adj_five (iff_of_true h01 (by simp [seven231])) (iff_of_false h02 (by simp [seven231]))
    (iff_of_false h03 (by simp [seven231])) (iff_of_false h04 (by simp [seven231]))
    (iff_of_true h12 (by simp [seven231])) (iff_of_true h13 (by simp [seven231]))
    (iff_of_false h14 (by simp [seven231])) (iff_of_true h23 (by simp [seven231]))
    (iff_of_true h24 (by simp [seven231])) (iff_of_true h34 (by simp [seven231]))

omit [DecidableEq V] in
theorem adj_seven222 {a b c d e : V} (h01 : G.Adj a b) (h02 : ¬ G.Adj a c) (h03 : ¬ G.Adj a d)
    (h04 : ¬ G.Adj a e) (h12 : G.Adj b c) (h13 : ¬ G.Adj b d)
    (h14 : ¬ G.Adj b e) (h23 : G.Adj c d) (h24 : G.Adj c e) (h34 : G.Adj d e) :
    ∀ i j : Fin 5, i < j → (G.Adj ((![a, b, c, d, e] : Fin 5 → V) i)
      ((![a, b, c, d, e] : Fin 5 → V) j) ↔ seven222.Adj i j) :=
  adj_five (iff_of_true h01 (by simp [seven222])) (iff_of_false h02 (by simp [seven222]))
    (iff_of_false h03 (by simp [seven222])) (iff_of_false h04 (by simp [seven222]))
    (iff_of_true h12 (by simp [seven222])) (iff_of_false h13 (by simp [seven222]))
    (iff_of_false h14 (by simp [seven222])) (iff_of_true h23 (by simp [seven222]))
    (iff_of_true h24 (by simp [seven222])) (iff_of_true h34 (by simp [seven222]))

theorem mem_five {a b c d e : V} (v : V) :
    v ∈ ({a, b, c, d, e} : Finset V) ↔ ∃ i, (![a, b, c, d, e] : Fin 5 → V) i = v := by
  simp only [Fin.exists_fin_succ, Finset.mem_insert, Finset.mem_singleton, eq_comm (b := v)]
  simp

/-- The case `(2,2,2)` with non-adjacent `w, w'` in the proof of `ind:Htwo`: a star with centre `u`
and leaves `y, w, w'`, and the leaf `x` at `y`, inserted immediately before `y`. -/
theorem orderTo_star {y u w w' : V} (hxy : G.Adj x y) (hyu : G.Adj y u) (huw : G.Adj u w)
    (huw' : G.Adj u w') (hxu : ¬ G.Adj x u) (hxw : ¬ G.Adj x w) (hxw' : ¬ G.Adj x w')
    (hyw : ¬ G.Adj y w) (hyw' : ¬ G.Adj y w') (hww' : ¬ G.Adj w w') (nxu : x ≠ u) (nxw : x ≠ w)
    (nxw' : x ≠ w') (nyw : y ≠ w) (nyw' : y ≠ w') (nww' : w ≠ w') :
    OrderTo G {x, y, u, w', w} x w R := by
  obtain ⟨S, hS⟩ : ∃ S : Finset V, S = {y, u, w', w} := ⟨_, rfl⟩
  have hmem : ∀ v, v ∈ S ↔ v = y ∨ v = u ∨ v = w' ∨ v = w := fun v => by simp [hS]
  have hwy : ¬ G.Adj w y := fun h => hyw h.symm
  have hcard : S.card = 4 := by
    rw [hS, Finset.card_insert_of_notMem (by simp [hyu.ne, nyw, nyw']),
      Finset.card_insert_of_notMem (by simp [huw.ne, huw'.ne]),
      Finset.card_insert_of_notMem (by simp [nww'.symm]), Finset.card_singleton]
  obtain ⟨r, hr, h1, h2, h3⟩ := exists_flexible_order_small (G := G) (W := S) (l := y) (s := w)
    (conn_iff.1 (conn_of_hub (c := u) (by simp [hmem]) (by
      intro v hv hvu
      rcases (hmem v).1 hv with rfl | rfl | rfl | rfl
      · exact hyu.symm
      · exact absurd rfl hvu
      · exact huw'
      · exact huw))) (Or.inr hcard) (by simp [hmem]) (by simp [hmem]) nyw
    ⟨u, by simp [hmem], by simp [hmem, hyu, hyw, hyw', hyu.ne, huw.ne', huw'.ne']⟩
    ⟨u, by simp [hmem], by simp [hmem, huw.symm, hwy, hww', hyu.ne, huw.ne', huw'.ne']⟩
  have hyS : y ∈ S := by simp [hmem]
  have huS : u ∈ S := by simp [hmem]
  have hwS : w ∈ S := by simp [hmem]
  have hxS : x ∉ S := by simp [hmem, hxy.ne, nxu, nxw, nxw']
  have e1 : ∀ v ∈ S, Function.update r x (r y - 1) v = r v := fun v hv =>
    Function.update_of_ne (by rintro rfl; exact hxS hv) _ _
  have e2 : Function.update r x (r y - 1) x = r y - 1 := Function.update_self _ _ _
  obtain ⟨r', hr'⟩ : ∃ r', r' = Function.update r x (r y - 1) := ⟨_, rfl⟩
  rw [← hr'] at e1 e2
  have hinj : Set.InjOn r' (insert x S : Finset V) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha) with k1 | k1 <;>
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with k2 | k2
    · exact k1.trans k2.symm
    · rw [e1 b k2, k1, e2] at hab; have := h1 b k2; omega
    · rw [e1 a k1, k2, e2] at hab; have := h1 a k1; omega
    · rw [e1 a k1, e1 b k2] at hab; exact hr k1 k2 hab
  have hset : ({x, y, u, w', w} : Finset V) = insert x S := by rw [hS]
  have hST : ∀ {v}, v ∈ S → v ∈ insert x S := fun h => Finset.mem_insert_of_mem h
  rw [hset]
  refine ⟨r', hinj, fun v hv => ?_, fun v hv _ _ _ => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hv with rfl | hv
    · exact le_rfl
    · rw [e1 v hv, e2]; have := h1 v hv; omega
  · rw [e1 w hwS]
    rcases Finset.mem_insert.1 hv with rfl | hv
    · rw [e2]; have := h1 w hwS; omega
    · rw [e1 v hv]; exact h2 v hv
  · refine isFlexible_insertLeaf_before_of_leaf (E := OGraph.induce G (insert x S) r' hinj) (t := y)
      (r := x) (t' := u) ⟨fun v => ?_, ?_, fun v hv k1 k2 => Or.inr ?_⟩ (fun v => ?_) ?_
      (isFlexible_sub_of_agree h3 e1 (Finset.erase_insert hxS) _)
    · constructor
      · rintro ⟨k1, -, k2⟩
        rcases Finset.mem_insert.1 k2 with rfl | k2
        · exact absurd rfl k1.ne
        · rcases (hmem v).1 k2 with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd k1 hxu
          · exact absurd k1 hxw'
          · exact absurd k1 hxw
      · rintro rfl
        exact ⟨hxy, Finset.mem_insert_self _ _, hST hyS⟩
    · change r' x < r' y
      rw [e2, e1 y hyS]; omega
    · have hv : v ∈ S := (Finset.mem_insert.1 hv).resolve_left k2
      change r' y < r' v
      rw [e1 y hyS, e1 v hv]
      exact lt_of_le_of_ne (h1 v hv) fun e => k1 (hr hyS hv e).symm
    · constructor
      · rintro ⟨⟨k1, -, -⟩, -, k2⟩
        have k2 : v ∈ (insert x S).erase x := k2
        rw [Finset.erase_insert hxS] at k2
        rcases (hmem v).1 k2 with rfl | rfl | rfl | rfl
        · exact absurd rfl k1.ne
        · rfl
        · exact absurd k1 hyw'
        · exact absurd k1 hyw
      · rintro rfl
        exact ⟨⟨hyu, hST hyS, hST huS⟩, Finset.mem_erase.2 ⟨hxy.ne', hST hyS⟩,
          Finset.mem_erase.2 ⟨nxu.symm, hST huS⟩⟩
    · change r' y < r' u
      rw [e1 y hyS, e1 u huS]
      exact lt_of_le_of_ne (h1 u huS) fun e => hyu.ne (hr hyS huS e)

/-- The proof of Lemma `ind:Htwo` in the case `n = 7`: here `H = G - x`, the vertices `y, y'` belong
to `Y`, the vertices `u, u'` to `U`, and `w` to `W`. -/
theorem hasFlexibleOrderFrom_seven (hseven : SevenStatement) {H : Finset V} {y y' u u' w : V}
    (hx : x ∈ W) (hWH : ∀ v ∈ W, v = x ∨ v ∈ H) (hHW : ∀ v ∈ H, v ∈ W) (hxH : x ∉ H)
    (h6 : H.card = 6) (hy : y ∈ H) (hy' : y' ∈ H) (hu : u ∈ H) (hu' : u' ∈ H) (hw : w ∈ H)
    (hyxy : G.Adj x y) (hxy' : G.Adj x y') (hxu : ¬ G.Adj x u) (hxu' : ¬ G.Adj x u')
    (hxw : ¬ G.Adj x w) (hyy' : y' ≠ y) (huu' : u' ≠ u) (nuw : u ≠ w) (nu'w : u' ≠ w)
    (huu : ∀ v ∈ H, v ≠ u → G.Adj u v) (huu'' : ∀ v ∈ H, v ≠ u' → G.Adj u' v)
    (hwY : ∀ a ∈ H, G.Adj x a → ¬ G.Adj a w)
    (hYcl : ∀ a ∈ H, ∀ b ∈ H, G.Adj x a → G.Adj x b → a ≠ b → G.Adj a b)
    (hUniv : ∀ u ∈ H, ¬ G.Adj x u → (∃ y ∈ H, G.Adj x y ∧ G.Adj y u) →
      ∀ v ∈ H, v ≠ u → G.Adj u v) : HasFlexibleOrderFrom G W x := by
  have nuY : ∀ {a b}, G.Adj x a → ¬ G.Adj x b → a ≠ b := by
    rintro a b h3 h4 rfl; exact h4 h3
  have nx : ∀ {a}, a ∈ H → x ≠ a := fun h e => hxH (e ▸ h)
  have hyu : G.Adj y u := (huu y hy (nuY hyxy hxu)).symm
  have huw : G.Adj u w := huu w hw nuw.symm
  have hu'w : G.Adj u' w := huu'' w hw nu'w.symm
  have hu'y' : G.Adj u' y' := huu'' y' hy' (nuY hxy' hxu')
  have n1 := nuY hyxy hxu
  have n2 := nuY hyxy hxu'
  have n3 := nuY hyxy hxw
  have n4 := nuY hxy' hxu
  have n5 := nuY hxy' hxu'
  have n6 := nuY hxy' hxw
  have hF : ({y, y', u, u', w} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hyy'.symm, n1, n2, n3]),
      Finset.card_insert_of_notMem (by simp [n4, n5, n6]),
      Finset.card_insert_of_notMem (by simp [huu'.symm, nuw]),
      Finset.card_insert_of_notMem (by simp [nu'w]), Finset.card_singleton]
  obtain ⟨s, hs, hsF⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({y, y', u, u', w} : Finset V)) (t := H) (by omega)
  have hHe : insert s ({y, y', u, u', w} : Finset V) = H := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_insert_of_notMem hsF]; omega)
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hsF
  obtain ⟨s1, s2, s3, s4, s5⟩ := hsF
  have hus := huu s hs s3
  -- the order of `G₅` suffices
  have finish : ∀ F : Finset V, (∀ v, v ∈ F ↔ v = x ∨ v = y ∨ v = u ∨ v = s ∨ v = w) →
      OrderTo G F x w {u', y'} → HasFlexibleOrderFrom G W x := by
    intro F hF' hO
    obtain ⟨q1, q2, q3, q4⟩ := path_three hu'w.symm hu'y' (fun h => hwY y' hy' hxy' h.symm)
      n6.symm
    have h4 := hO.append (by
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl <;> rcases (hF' _).1 hv with e | e | e | e | e
      · exact nx hu' e.symm
      · exact n2 e.symm
      · exact huu' e
      · exact s4 e.symm
      · exact nu'w e
      · exact nx hy' e.symm
      · exact hyy' e
      · exact n4 e
      · exact s2 e.symm
      · exact n6 e) (by simp [hF']) (by simp [hF'])
      (hasFlexibleOrderFrom_small q1 (Or.inl q2) (by simp) (by simp) n6.symm q3 q4)
    have e : F ∪ {u', y'} = W := by
      ext v
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hF']
      constructor
      · rintro ((rfl | rfl | rfl | rfl | rfl) | rfl | rfl) <;> first
          | assumption
          | exact hHW _ (by assumption)
      · intro hv
        rcases hWH v hv with h | h
        · tauto
        · rw [← hHe] at h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          tauto
    rwa [e] at h4
  by_cases hxs : G.Adj x s
  · -- `(3,2,1)`
    have hsw := hwY s hs hxs
    have hsy := hYcl s hs y hy hxs hyxy s1
    have hyw := hwY y hy hyxy
    refine finish {x, s, y, u, w} (fun v => by simp; tauto)
      (orderTo_of_natOrder (φ := ![x, s, y, u, w]) hseven.2.1
        (injective_five (nx hs) (nx hy) (nx hu) (nx hw) s1 s3 s5 n1 n3 nuw) ?_ mem_five)
    exact adj_seven321 hxs hyxy hxu hxw hsy hus.symm hsw hyu hyw huw
  · have hyw := hwY y hy hyxy
    by_cases hsU : ∃ a ∈ H, G.Adj x a ∧ G.Adj a s
    · -- `(2,3,1)`
      have hsuniv := hUniv s hs hxs hsU
      have hsw := hsuniv w hw (Ne.symm s5)
      have hys := (hsuniv y hy (Ne.symm s1)).symm
      refine finish {x, y, u, s, w} (fun v => by simp)
        (orderTo_of_natOrder (φ := ![x, y, u, s, w]) hseven.1
          (injective_five (nx hy) (nx hu) (nx hs) (nx hw) n1 (Ne.symm s1) n3 (Ne.symm s3) nuw s5)
          ?_ mem_five)
      exact adj_seven231 hyxy hxu hxs hxw hyu hys hyw hus huw hsw
    · push Not at hsU
      have hys := hsU y hy hyxy
      by_cases hsw : G.Adj s w
      · -- `(2,2,2)` with an edge
        refine finish {x, y, u, s, w} (fun v => by simp)
          (orderTo_of_natOrder (φ := ![x, y, u, s, w]) hseven.2.2
            (injective_five (nx hy) (nx hu) (nx hs) (nx hw) n1 (Ne.symm s1) n3 (Ne.symm s3) nuw
              s5) ?_ mem_five)
        exact adj_seven222 hyxy hxu hxs hxw hyu hys hyw hus huw hsw
      · -- `(2,2,2)` without an edge
        exact finish {x, y, u, s, w} (fun v => by simp)
          (orderTo_star hyxy hyu huw hus hxu hxw hxs hyw hys (fun h => hsw h.symm) (nx hu) (nx hw)
            (nx hs) n3 (Ne.symm s1) (Ne.symm s5))

/-- **Lemma `ind:Htwo`.**  If `H = G - x` is `2`-connected, then `G` has a flexible order whose
smallest vertex is `x`. -/
theorem hasFlexibleOrderFrom_Htwo (hseven : SevenStatement) (hdense : DenseTwoStatement.{u})
    (ih : RootBelow.{u} W.card) (h7 : 7 ≤ W.card) (hx : x ∈ W)
    (hxn : ∃ v ∈ W, v ≠ x ∧ ¬ G.Adj x v) (h2 : ∀ v ∈ W, Conn G (W.erase v))
    (hH2 : ∀ v ∈ W.erase x, Conn G ((W.erase x).erase v)) : HasFlexibleOrderFrom G W x := by
  classical
  obtain ⟨H, hHdef⟩ : ∃ H, H = W.erase x := ⟨_, rfl⟩
  have hH : Conn G H := hHdef ▸ h2 x hx
  have hmem : ∀ v, v ∈ H ↔ v ≠ x ∧ v ∈ W := fun v => by rw [hHdef, Finset.mem_erase]
  have hcard : H.card = W.card - 1 := by rw [hHdef, Finset.card_erase_of_mem hx]
  rw [← hHdef] at hH2
  have hWH : ∀ v ∈ W, v = x ∨ v ∈ H := fun v hv => by
    by_cases e : v = x
    · exact Or.inl e
    · exact Or.inr ((hmem v).2 ⟨e, hv⟩)
  -- a neighbour and a non-neighbour of `x`; `x` has degree at least two
  obtain ⟨z₀, hz₀, hz₀x, hxz₀⟩ := hxn
  have hz₀H := (hmem z₀).2 ⟨hz₀x, hz₀⟩
  have hdeg : ∀ a ∈ H, ∃ y ∈ H, y ≠ a ∧ G.Adj x y := by
    intro a ha
    have ha' := (hmem a).1 ha
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ H, b ≠ a := by
      obtain ⟨b, hb, h'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a}) (t := H)
        (by rw [Finset.card_singleton]; omega)
      exact ⟨b, hb, by simpa using h'⟩
    have hb' := (hmem b).1 hb
    obtain ⟨p, hp, q, hq, h3, h4, h5⟩ := (h2 a ha'.2).exists_adj (· = x)
      (Finset.mem_erase.2 ⟨ha'.1.symm, hx⟩) rfl (Finset.mem_erase.2 ⟨hba, hb'.2⟩) hb'.1
    obtain ⟨h6, h7⟩ := Finset.mem_erase.1 hq
    exact ⟨q, (hmem q).2 ⟨h4, h7⟩, h6, h3 ▸ h5⟩
  obtain ⟨y₀, hy₀, -, hxy₀⟩ := hdeg z₀ hz₀H
  by_cases hU : ∃ z ∈ H, ¬ G.Adj x z ∧ (∃ y ∈ H, G.Adj x y ∧ G.Adj y z) ∧
      ∃ v ∈ H, v ≠ z ∧ ¬ G.Adj z v
  · -- some vertex of `U` is not universal
    obtain ⟨y, hy, z, hz, hxy, hxz, hyz, hR, v, hv, hvz, hzv⟩ : ∃ y ∈ H, ∃ z ∈ H, G.Adj x y ∧
        ¬ G.Adj x z ∧ G.Adj y z ∧ Conn G ((H.erase y).erase z) ∧ ∃ v ∈ H, v ≠ z ∧ ¬ G.Adj z v := by
      by_cases hU' : ∃ u ∈ H, ¬ G.Adj x u ∧ ∀ v ∈ H, v ≠ u → G.Adj u v
      · obtain ⟨u₀, hu₀, hxu₀, huniv⟩ := hU'
        obtain ⟨z, hz, hxz, ⟨y, hy, hxy, hyz⟩, v, hv, hvz, hzv⟩ := hU
        have hzu : u₀ ≠ z := by rintro rfl; exact hzv (huniv v hv hvz)
        have hyu : u₀ ≠ y := by rintro rfl; exact hxu₀ hxy
        refine ⟨y, hy, z, hz, hxy, hxz, hyz, conn_of_hub (c := u₀) (by simp [hzu, hyu, hu₀]) ?_,
          v, hv, hvz, hzv⟩
        intro v hv hvu
        simp only [Finset.mem_erase] at hv
        exact huniv v hv.2.2 hvu
      · push Not at hU'
        obtain ⟨y, hy, z, hz, hyz, hR⟩ := exists_nonseparating_edge (G := G) (H := H)
          (Y := H.filter fun v => G.Adj x v) (Z := H.filter fun v => ¬ G.Adj x v) (by omega) hH hH2
          (Finset.filter_union_filter_not_eq _ _) (Finset.disjoint_filter_filter_not _ _ _)
          ⟨y₀, Finset.mem_filter.2 ⟨hy₀, hxy₀⟩⟩ ⟨z₀, Finset.mem_filter.2 ⟨hz₀H, hxz₀⟩⟩
        obtain ⟨hy, hxy⟩ := Finset.mem_filter.1 hy
        obtain ⟨hz, hxz⟩ := Finset.mem_filter.1 hz
        exact ⟨y, hy, z, hz, hxy, hxz, hyz, hR, hU' z hz hxz⟩
    obtain ⟨R, hRdef⟩ : ∃ R, R = (H.erase y).erase z := ⟨_, rfl⟩
    rw [← hRdef] at hR
    have hRm : ∀ v, v ∈ R ↔ v ≠ z ∧ v ≠ y ∧ v ∈ H := fun v => by simp [hRdef]
    have hxH : x ∉ H := fun h => ((hmem x).1 h).1 rfl
    have hRc : R.card = W.card - 3 := by
      rw [hRdef, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hyz.ne', hz⟩),
        Finset.card_erase_of_mem hy]; omega
    have hzR : z ∉ R := fun h => ((hRm z).1 h).1 rfl
    have nxz : x ≠ z := fun e => hxH (e ▸ hz)
    obtain ⟨p1, p2, p3, p4⟩ := path_three hxy hyz hxz nxz
    -- `z` has a neighbour in `R`
    obtain ⟨q, hq, hzq⟩ : ∃ q ∈ R, G.Adj z q := by
      obtain ⟨b, hb⟩ := hR.1
      obtain ⟨h3, h4, h5⟩ := (hRm b).1 hb
      obtain ⟨p, hp, q, hq, k1, k2, k3⟩ := (hH2 y hy).exists_adj (· = z)
        (Finset.mem_erase.2 ⟨hyz.ne', hz⟩) rfl (Finset.mem_erase.2 ⟨h4, h5⟩) h3
      obtain ⟨h6, h7⟩ := Finset.mem_erase.1 hq
      exact ⟨q, (hRm q).2 ⟨k2, h6, h7⟩, k1 ▸ k3⟩
    have hvy : v ≠ y := by rintro rfl; exact hzv hyz.symm
    have h3 : HasFlexibleOrderFrom G (insert z R) z :=
      hasOrder_of_rootBelow ih (hR.insert hq hzq) (by rw [Finset.card_insert_of_notMem hzR]; omega)
        (by rw [Finset.card_insert_of_notMem hzR]; omega) (Finset.mem_insert_self _ _)
        (by rwa [Finset.erase_insert hzR])
        ⟨v, Finset.mem_insert_of_mem ((hRm v).2 ⟨hvz, hvy, hv⟩), hvz, hzv⟩
    have h4 := (orderTo_small (R := R) p1 (Or.inl p2) (by simp) (by simp) nxz p3 p4).append (by
      rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨k1, k2, k3⟩ := (hRm v).1 hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hxH k3
      · exact k2 rfl
      · exact k1 rfl) (by simp) (by simp) h3
    have e : ({x, y, z} : Finset V) ∪ R = W := by
      ext v
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hRm]
      constructor
      · rintro ((rfl | rfl | rfl) | h)
        · exact hx
        · exact ((hmem _).1 hy).2
        · exact ((hmem _).1 hz).2
        · exact ((hmem _).1 h.2.2).2
      · intro hv
        rcases hWH v hv with h | h <;> tauto
    rwa [e] at h4
  -- every vertex of `U` is universal
  have hUniv : ∀ u ∈ H, ¬ G.Adj x u → (∃ y ∈ H, G.Adj x y ∧ G.Adj y u) →
      ∀ v ∈ H, v ≠ u → G.Adj u v := by
    intro u hu h3 h4 v hv h5
    by_contra h6
    exact hU ⟨u, hu, h3, h4, v, hv, h5, h6⟩
  -- `U` is not empty
  obtain ⟨y₁, hy₁, u, hu, hxy₁, hxu, hy₁u⟩ := hH.exists_adj (G.Adj x) hy₀ hxy₀ hz₀H hxz₀
  have huu := hUniv u hu hxu ⟨y₁, hy₁, hxy₁, hy₁u⟩
  by_cases hY : ∃ z ∈ H, G.Adj x z ∧ ∃ a ∈ H, G.Adj x a ∧ a ≠ z ∧ ¬ G.Adj z a ∧
      ∃ v ∈ H, v ≠ z ∧ v ≠ a ∧ ¬ G.Adj z v
  · -- a vertex of `Y` with a non-neighbour in `Y` and a second non-neighbour
    obtain ⟨z, hz, hxz, a, ha, hxa, haz, hnza, v, hv, hvz, hva, hzv⟩ := hY
    have hua : u ≠ a := by rintro rfl; exact hxu hxa
    have huz : u ≠ z := by rintro rfl; exact hxu hxz
    subst hHdef
    refine hasFlexibleOrderFrom_append_pair ih h7 (y := a) (z := z) hx ((hmem a).1 ha).2
      ((hmem z).1 hz).2 hxa hxz haz (fun h => hnza h.symm) (hH2 a ha)
      (conn_of_hub (c := u) (by simp only [Finset.mem_erase] at hu ⊢; tauto) ?_)
      ⟨v, hv, hva, hvz, hzv⟩ ⟨u, hu, hxu, (huu a ha hua.symm).symm⟩
    intro v hv hvu
    exact huu v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)) hvu
  -- every vertex of `Y` with a non-neighbour in `Y` has no other non-neighbour
  have hYone : ∀ z ∈ H, G.Adj x z → ∀ a ∈ H, G.Adj x a → a ≠ z → ¬ G.Adj z a →
      ∀ v ∈ H, v ≠ z → ¬ G.Adj z v → v = a := by
    intro z hz h3 a ha h4 h5 h6 v hv h7 h8
    by_contra h9
    exact hY ⟨z, hz, h3, a, ha, h4, h5, h6, v, hv, h7, h9, h8⟩
  have hxH : x ∉ H := fun h => ((hmem x).1 h).1 rfl
  by_cases hWe : ∀ z ∈ H, ¬ G.Adj x z → ∃ y ∈ H, G.Adj x y ∧ G.Adj y z
  · -- `W = ∅`
    have hnY : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → ¬ G.Adj a b → G.Adj x a := by
      intro a ha b hb hab hnab
      by_contra h3
      exact hnab (hUniv a ha h3 (hWe a ha h3) b hb hab.symm)
    have h3 := hdense V G H x hxH (by omega) ⟨y₀, hy₀, hxy₀⟩ ⟨z₀, hz₀H, hxz₀⟩
      (fun a ha b hb hab hnab => ⟨by omega, hnY a ha b hb hab hnab,
        hnY b hb a ha hab.symm fun h => hnab h.symm⟩)
      (fun a ha b hb c hc hab hac hnab hnac =>
        (hYone a ha (hnY a ha b hb hab hnab) c hc (hnY c hc a ha hac.symm fun h => hnac h.symm)
          hac.symm hnac b hb hab.symm hnab))
    rwa [hHdef, Finset.insert_erase hx] at h3
  -- `W ≠ ∅`
  push Not at hWe
  obtain ⟨w, hw, hxw, hwY⟩ := hWe
  have hYcl : ∀ a ∈ H, ∀ b ∈ H, G.Adj x a → G.Adj x b → a ≠ b → G.Adj a b := by
    intro a ha b hb hxa hxb hab
    by_contra h3
    have hwa : w ≠ a := by rintro rfl; exact hxw hxa
    have := hYone a ha hxa b hb hxb hab.symm h3 w hw hwa (hwY a ha hxa)
    exact hxw (this ▸ hxb)
  obtain ⟨y, hy, hyxy⟩ : ∃ y ∈ H, G.Adj x y := ⟨y₀, hy₀, hxy₀⟩
  obtain ⟨y', hy', hyy', hxy'⟩ := hdeg y hy
  have nuw : u ≠ w := by rintro rfl; exact hwY y₁ hy₁ hxy₁ hy₁u
  have nuY : ∀ {a b}, G.Adj x a → ¬ G.Adj x b → a ≠ b := by
    rintro a b h3 h4 rfl; exact h4 h3
  obtain ⟨u', hu', huu', hxu', huu''⟩ : ∃ u' ∈ H, u' ≠ u ∧ ¬ G.Adj x u' ∧
      ∀ v ∈ H, v ≠ u' → G.Adj u' v := by
    obtain ⟨p, hp, q, hq, k1, k2, k3⟩ := (hH2 u hu).exists_adj (G.Adj x)
      (Finset.mem_erase.2 ⟨nuY hyxy hxu, hy⟩) hyxy (Finset.mem_erase.2 ⟨nuw.symm, hw⟩) hxw
    obtain ⟨k4, k5⟩ := Finset.mem_erase.1 hq
    exact ⟨q, k5, k4, k2, hUniv q k5 k2 ⟨p, Finset.mem_of_mem_erase hp, k1, k3⟩⟩
  have nu'w : u' ≠ w := by
    rintro rfl; exact hwY y hy hyxy (huu'' y hy (nuY hyxy hxw)).symm
  have hyu : G.Adj y u := (huu y hy (nuY hyxy hxu)).symm
  have huw : G.Adj u w := huu w hw nuw.symm
  have hu'w : G.Adj u' w := huu'' w hw nu'w.symm
  have nx : ∀ {a}, a ∈ H → x ≠ a := fun h e => hxH (e ▸ h)
  obtain ⟨p1, p2, p3, p4⟩ := path_four hyxy hyu huw hxu hxw (hwY y hy hyxy) (nx hu) (nx hw)
    (nuY hyxy hxw)
  by_cases h8 : 8 ≤ W.card
  · obtain ⟨R, hRdef⟩ : ∃ R, R = ((H.erase y).erase u).erase w := ⟨_, rfl⟩
    have hRm : ∀ v, v ∈ R ↔ v ≠ w ∧ v ≠ u ∧ v ≠ y ∧ v ∈ H := fun v => by simp [hRdef]
    have hRc : R.card = W.card - 4 := by
      rw [hRdef, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem hy]
      · omega
      · simp [hu, hyu.ne']
      · simp [hw, nuw.symm, (nuY hyxy hxw).symm]
    have hwR : w ∉ R := fun h => ((hRm w).1 h).1 rfl
    have hu'R : u' ∈ R := (hRm u').2 ⟨nu'w, huu', (nuY hyxy hxu').symm, hu'⟩
    have hy'R : y' ∈ R := (hRm y').2 ⟨nuY hxy' hxw, nuY hxy' hxu, hyy', hy'⟩
    have hR : Conn G R := conn_of_hub hu'R fun v hv hvu => huu'' v ((hRm v).1 hv).2.2.2 hvu
    have h3 : HasFlexibleOrderFrom G (insert w R) w :=
      hasOrder_of_rootBelow ih (hR.insert hu'R hu'w.symm)
        (by rw [Finset.card_insert_of_notMem hwR]; omega)
        (by rw [Finset.card_insert_of_notMem hwR]; omega) (Finset.mem_insert_self _ _)
        (by rwa [Finset.erase_insert hwR])
        ⟨y', Finset.mem_insert_of_mem hy'R, nuY hxy' hxw, fun h => hwY y' hy' hxy' h.symm⟩
    have h4 := (orderTo_small (R := R) p1 (Or.inr p2) (by simp) (by simp) (nx hw) p3 p4).append (by
      rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨k1, k2, k3, k4⟩ := (hRm v).1 hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hxH k4
      · exact k3 rfl
      · exact k2 rfl
      · exact k1 rfl) (by simp) (by simp) h3
    have e : ({x, y, u, w} : Finset V) ∪ R = W := by
      ext v
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hRm]
      constructor
      · rintro ((rfl | rfl | rfl | rfl) | h)
        · exact hx
        · exact ((hmem _).1 hy).2
        · exact ((hmem _).1 hu).2
        · exact ((hmem _).1 hw).2
        · exact ((hmem _).1 h.2.2.2).2
      · intro hv
        rcases hWH v hv with h | h <;> tauto
    rwa [e] at h4
  · -- `n = 7`
    exact hasFlexibleOrderFrom_seven hseven hx hWH (fun v hv => ((hmem v).1 hv).2) hxH (by omega) hy
      hy' hu hu' hw hyxy hxy' hxu hxu' hxw hyy' huu' nuw nu'w huu huu'' hwY hYcl hUniv

end Eppdc.TwoConn
