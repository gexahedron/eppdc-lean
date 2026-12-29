module

public import Eppdc.Long.Setup
public import Eppdc.Long.Universal

/-!
# Proposition `cutsb:long` when `vx` is not an edge

Throughout, `x` is adjacent to all vertices of `J`.

* `CutFacts.pairTest`: two non-adjacent vertices `y, z ∈ J` such that `y` is adjacent to `v` and the
  deletion of `y` and of `y, z` leaves connected graphs.
* `CutFacts.prefixAppend`: the first segment of Lemma `cutsb:prefix`, followed by `J - y`.
* `CutFacts.allCut`: the case in which every neighbour of `v` in `J` is a cut vertex of `J`.
-/

@[expose] public section

namespace Eppdc.Long

open SimpleGraph Joining TwoConn

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W J B Y K S : Finset V} {x v : V}

theorem clique_logic {px pJ pB pC py pa pb : Prop} (h1 : pJ ∧ ¬ pC ↔ py ∨ pa ∨ pb) (h2 : pC → pJ) :
    px ∨ pJ ∨ pB ↔ py ∨ pa ∨ pb ∨ px ∨ pB ∨ pC := by
  tauto

namespace CutFacts

variable (F : CutFacts G W x v J B)

include F

theorem conn_union {T : Finset V} (h : Conn G (insert v T)) : Conn G (B ∪ T) :=
  conn_of_parts (c := v) (Finset.mem_union_left _ F.hv) fun u hu => by
    rcases Finset.mem_union.1 hu with hu | hu
    · exact ⟨B, Finset.subset_union_left, F.connB, hu, F.hv⟩
    · exact ⟨insert v T, Finset.insert_subset (Finset.mem_union_left _ F.hv) Finset.subset_union_right,
        h, Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _⟩

theorem erase_erase {y : V} (hy : y ∈ J) : (W.erase x).erase y = B ∪ J.erase y := by
  ext u
  simp only [Finset.mem_erase, Finset.mem_union, F.mem]
  have h1 : u = y → u ∉ B := fun e => e ▸ F.disj y hy
  have h2 : u = x → u ∉ B ∧ u ∉ J := fun e => e ▸ ⟨F.hxB, F.hxJ⟩
  tauto

/-- The test in the proof of `cutsb:long`: `y, z ∈ J` are not adjacent, `y` is adjacent to `v`, and
`y, x` are appended to an order of `H - y` with greatest vertex `z`. -/
theorem pairTest (h4 : 4 ≤ J.card) (hxc : ∀ j ∈ J, G.Adj x j) (hnvx : ¬ G.Adj v x) {y z : V}
    (hy : y ∈ J) (hz : z ∈ J) (hyz : y ≠ z) (hn : ¬ G.Adj y z) (hvy : G.Adj v y)
    (h1 : Conn G (insert v (J.erase y))) (h2 : Conn G (insert v ((J.erase y).erase z))) :
    HasFlexibleOrderFrom G W x := by
  have hcard := F.card
  have hcB := F.cardB
  have e1 := F.erase_erase hy
  have e2 : ((W.erase x).erase y).erase z = B ∪ (J.erase y).erase z := by
    rw [e1]
    ext u
    simp only [Finset.mem_erase, Finset.mem_union]
    have h1 : u = z → u ∉ B := fun e => e ▸ F.disj z hz
    tauto
  obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) v
  refine hasFlexibleOrderFrom_append_pair F.ih (by omega) F.hxW (F.hJW hy) (F.hJW hz) (hxc y hy)
    (hxc z hz) hyz hn (by rw [e1]; exact F.conn_union h1) (by rw [e2]; exact F.conn_union h2)
    ⟨w, Finset.mem_erase.2 ⟨fun e => F.hxB (e ▸ hw), F.hBW hw⟩, (F.ne_of hy hw).symm,
      (F.ne_of hz hw).symm, fun h => F.cross w hw hwv z (Or.inr hz) h.symm⟩
    ⟨v, Finset.mem_erase.2 ⟨F.hvx, F.hBW F.hv⟩, fun h => hnvx h.symm, hvy.symm⟩

/-- The order that begins with `x, y` and `B` and continues with `J - y`. -/
theorem prefixAppend (hleaf : LeafOrderStatement.{u}) (htl : TriangleLeafStatement)
    (hnvx : ¬ G.Adj v x) {y : V} (hy : y ∈ J) (hyx : G.Adj y x) (hyv : G.Adj y v)
    (H : HasFlexibleOrderFrom G (insert v (J.erase y)) v) : HasFlexibleOrderFrom G W x := by
  obtain ⟨r, hr, h1, h2, h3⟩ := F.firstSegment hleaf htl hnvx hy hyx hyv
  have hyB := F.disj y hy
  have h4 := h3 v F.hv
  have h5 := OrderTo.append (W := insert x (insert y B)) (x := x) (h := v) (R := J.erase y)
    ⟨r, hr, fun w hw => by
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact le_rfl
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · exact h2.le
        · exact (h2.trans (h3 w hw)).le, fun w hw q hq hwq => by
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact (h2.trans h4).le
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · exact h4.le
        · rw [F.eq_v hw (Or.inr (Finset.mem_erase.1 hq).2) hwq], h1⟩ (by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨k1, k2⟩ := Finset.mem_erase.1 hu'
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact F.hxJ k2
      · rcases Finset.mem_insert.1 hu with rfl | hu
        · exact k1 rfl
        · exact F.disj u k2 hu) (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem F.hv)) H
  have e : insert x (insert y B) ∪ J.erase y = W := by
    ext u
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, F.mem]
    have h1 : u = y → u ∈ J := fun e => e ▸ hy
    tauto
  rwa [e] at h5

/-! ### All neighbours of `v` in `J` are cut vertices of `J` -/

set_option linter.unusedSectionVars false in
/-- There is a neighbour `t ≠ y₀` of `v` in `J` such that all other neighbours of `v` in `J` lie in one
component of `J - t`. -/
theorem exists_end (hJ : Conn G J) {y₀ : V} (hy₀ : y₀ ∈ J) (ho : ∃ o ∈ J, o ≠ y₀ ∧ G.Adj v o) :
    ∃ t ∈ J, G.Adj v t ∧ t ≠ y₀ ∧ ∃ D, IsComp G (J.erase t) D ∧
      ∀ u ∈ J, (G.Adj v u ∨ u = y₀) → u ≠ t → u ∈ D := by
  classical
  let Q : Finset (V × Finset V) := (J ×ˢ J.powerset).filter fun p =>
    (G.Adj v p.1 ∧ p.1 ≠ y₀) ∧ IsComp G (J.erase p.1) p.2 ∧ y₀ ∈ p.2
  have hQ : ∀ t D, t ∈ J → G.Adj v t → t ≠ y₀ → IsComp G (J.erase t) D → y₀ ∈ D → (t, D) ∈ Q :=
    fun t D h1 h2 h3 h4 h5 => Finset.mem_filter.2 ⟨Finset.mk_mem_product h1
      (Finset.mem_powerset.2 (h4.sub.trans (Finset.erase_subset _ _))), ⟨h2, h3⟩, h4, h5⟩
  obtain ⟨o, ho, hoy, hvo⟩ := ho
  obtain ⟨D₀, hD₀, hyD₀⟩ := exists_comp_mem (G := G) (Finset.mem_erase.2 ⟨hoy.symm, hy₀⟩)
  obtain ⟨⟨t, D⟩, hmem, hmax⟩ := Q.exists_max_image (fun p => p.2.card) ⟨_, hQ o D₀ ho hvo hoy hD₀ hyD₀⟩
  obtain ⟨h1, ⟨hvt, hty⟩, hD, hyD⟩ := Finset.mem_filter.1 hmem
  have ht : t ∈ J := (Finset.mem_product.1 h1).1
  refine ⟨t, ht, hvt, hty, D, hD, fun u hu hvu hut => ?_⟩
  by_contra huD
  have huy : u ≠ y₀ := by rintro rfl; exact huD hyD
  have hvu' := hvu.resolve_right huy
  obtain ⟨d, hd, htd⟩ := hD.exists_adj hJ ht
  have htD : t ∉ D := fun h => (Finset.mem_erase.1 (hD.sub h)).1 rfl
  obtain ⟨D', hD', hsub⟩ := exists_comp (S := J.erase u) (T := insert t D) (fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact Finset.mem_erase.2 ⟨hut.symm, ht⟩
    · exact Finset.mem_erase.2 ⟨fun e => huD (e ▸ hw), (Finset.mem_erase.1 (hD.sub hw)).2⟩)
    (hD.conn.insert hd htd)
  have h2 := hmax _ (hQ u D' hu hvu' huy hD' (hsub (Finset.mem_insert_of_mem hyD)))
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem htD] at h3
  simp only at h2
  omega

/-- The order `x + D_y, K_y`, where `K_y` is the part of `J` that is separated by `y` from the other
neighbours of `v`, unless `K_y` is a triangle. -/
theorem attachCut (hleaf : LeafOrderStatement.{u}) (hJ : Conn G J) (hxc : ∀ j ∈ J, G.Adj x j)
    (hnvx : ¬ G.Adj v x) {y t : V} {Cy Ct : Finset V} (hy : y ∈ J) (ht : t ∈ J) (hvy : G.Adj v y)
    (hvt : G.Adj v t) (hyt : y ≠ t) (hcy : ¬ Conn G (J.erase y)) (hct : ¬ Conn G (J.erase t))
    (hCy : IsComp G (J.erase y) Cy) (hCt : IsComp G (J.erase t) Ct)
    (hUy : ∀ u ∈ J, G.Adj v u → u ≠ y → u ∈ Cy) (hUt : ∀ u ∈ J, G.Adj v u → u ≠ t → u ∈ Ct) :
    (J \ Ct ⊆ Cy) ∧ (HasFlexibleOrderFrom G W x ∨ ∃ a b, IsTri G (J \ Cy) y a b) := by
  obtain ⟨hyK, hK, hK2, hKC, hedge⟩ := split_facts hJ hy hcy hCy
  obtain ⟨htK, hKt, hKt2, -, -⟩ := split_facts hJ ht hct hCt
  have htCy := hUy t ht hvt hyt.symm
  have hyCt := hUt y hy hvy hyt
  have hsub : J \ Ct ⊆ Cy := hCy.subset (fun u hu => Finset.mem_erase.2
    ⟨fun e => (Finset.mem_sdiff.1 hu).2 (e ▸ hyCt), (Finset.mem_sdiff.1 hu).1⟩) hKt htK htCy
  refine ⟨hsub, ?_⟩
  by_cases htri : (J \ Cy).card = 3 ∧ ∀ a ∈ J \ Cy, ∀ b ∈ J \ Cy, a ≠ b → G.Adj a b
  · exact Or.inr (exists_isTri hyK htri)
  refine Or.inl ?_
  have hcard := F.card
  have hcB := F.cardB
  have hCyJ : ∀ u ∈ Cy, u ∈ J := fun u hu => (Finset.mem_erase.1 (hCy.sub hu)).2
  have hconn : Conn G (B ∪ Cy) := F.conn_union (hCy.conn.insert htCy hvt)
  have hcD : (B ∪ Cy).card = B.card + Cy.card := Finset.card_union_of_disjoint
    (Finset.disjoint_left.2 fun u hu hu' => F.disj u (hCyJ u hu') hu)
  have hcC := Finset.card_le_card hsub
  have hxD : x ∉ B ∪ Cy := fun h => (Finset.mem_union.1 h).elim F.hxB fun h => F.hxJ (hCyJ x h)
  have hcxD : (insert x (B ∪ Cy)).card = (B ∪ Cy).card + 1 := Finset.card_insert_of_notMem hxD
  have hvD : v ∈ B ∪ Cy := Finset.mem_union_left _ F.hv
  have h1 : HasFlexibleOrderFrom G (insert x (B ∪ Cy)) x :=
    hasOrder_of_rootBelow F.ih (hconn.insert (Finset.mem_union_right _ htCy) (hxc t ht)) (by omega)
      (by omega) (Finset.mem_insert_self _ _) (by rw [Finset.erase_insert hxD]; exact hconn)
      ⟨v, Finset.mem_insert_of_mem hvD, F.hvx, fun h => hnvx h.symm⟩
  have h2 := append_of_forall (R := J \ Cy) h1 (by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨k1, k2⟩ := Finset.mem_sdiff.1 hu'
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact F.hxJ k1
      · exact (Finset.mem_union.1 hu).elim (F.disj u k1) k2) (Finset.mem_insert_self _ _)
    ⟨v, Finset.mem_insert_of_mem hvD, F.hvx, y, hyK, hvy⟩ (by
      rintro h hh hhx ⟨q, hq, hhq⟩
      have hhD := (Finset.mem_insert.1 hh).resolve_left hhx
      have hlf : ∀ k ∈ J \ Cy, G.Adj h k → k = y := by
        intro k hk hhk
        obtain ⟨k1, k2⟩ := Finset.mem_sdiff.1 hk
        rcases Finset.mem_union.1 hhD with hB | hC
        · have := F.eq_v hB (Or.inr k1) hhk
          subst this
          by_contra hne
          exact k2 (hUy k k1 hhk hne)
        · exact hedge k hk h hC hhk.symm
      have hhK : h ∉ J \ Cy := fun h' => by
        obtain ⟨k1, k2⟩ := Finset.mem_sdiff.1 h'
        exact (Finset.mem_union.1 hhD).elim (F.disj h k1) k2
      exact hleaf V G (J \ Cy) h y W.card F.ih (conn_iff.1 hK) hK2 (by omega) htri hhK hyK
        (hlf q hq hhq ▸ hhq) hlf)
  have e : insert x (B ∪ Cy) ∪ J \ Cy = W := by
    ext u
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, F.mem]
    have := hCyJ u
    tauto
  rwa [e] at h2

set_option maxHeartbeats 800000 in
/-- **The case of the proof of `cutsb:long` in which every neighbour of `v` in `J` is a cut vertex of
`J`.** -/
theorem allCut (hleaf : LeafOrderStatement.{u}) (hJ : Conn G J) (hxc : ∀ j ∈ J, G.Adj x j)
    (hnvx : ¬ G.Adj v x) (hall : ∀ y ∈ J, G.Adj v y → ¬ Conn G (J.erase y)) :
    HasFlexibleOrderFrom G W x := by
  obtain ⟨p, hp, q, hq, hpq, hvp, hvq⟩ := F.two hnvx
  obtain ⟨t, ht, hvt, -, Ct, hCt, hUt⟩ := F.exists_end hJ hp ⟨q, hq, hpq.symm, hvq⟩
  obtain ⟨y, hy, hvy, hyt, Cy, hCy, hUy⟩ := F.exists_end hJ ht (by
    by_cases e : p = t
    · exact ⟨q, hq, fun e' => hpq (e.trans e'.symm), hvq⟩
    · exact ⟨p, hp, e, hvp⟩)
  have hUt' : ∀ u ∈ J, G.Adj v u → u ≠ t → u ∈ Ct := fun u h1 h2 h3 => hUt u h1 (Or.inl h2) h3
  have hUy' : ∀ u ∈ J, G.Adj v u → u ≠ y → u ∈ Cy := fun u h1 h2 h3 => hUy u h1 (Or.inl h2) h3
  obtain ⟨hsub, h | ⟨a, b, hTy⟩⟩ := F.attachCut hleaf hJ hxc hnvx hy ht hvy hvt hyt (hall y hy hvy)
    (hall t ht hvt) hCy hCt hUy' hUt'
  · exact h
  obtain ⟨-, h | ⟨z, z', hTt⟩⟩ := F.attachCut hleaf hJ hxc hnvx ht hy hvt hvy hyt.symm (hall t ht hvt)
    (hall y hy hvy) hCt hCy hUt' hUy'
  · exact h
  -- both parts are triangles
  obtain ⟨hyK, -, -, hKC, hedge⟩ := split_facts hJ hy (hall y hy hvy) hCy
  obtain ⟨htK, -, -, -, hedge'⟩ := split_facts hJ ht (hall t ht hvt) hCt
  have hCyJ : ∀ u ∈ Cy, u ∈ J := fun u hu => (Finset.mem_erase.1 (hCy.sub hu)).2
  have htCy := hUy' t ht hvt hyt.symm
  have hyCt := hUt' y hy hvy hyt
  have hz : z ∈ J \ Ct := by rw [hTt.eq]; simp
  have hzJ := (Finset.mem_sdiff.1 hz).1
  have hzCy := hsub hz
  have hnvz : ¬ G.Adj v z := fun h => (Finset.mem_sdiff.1 hz).2 (hUt' z hzJ h hTt.ya.ne')
  have ha : a ∈ J \ Cy := by rw [hTy.eq]; simp
  have hb : b ∈ J \ Cy := by rw [hTy.eq]; simp
  have hcard := F.card
  have hcB := F.cardB
  have hcy3 := hTy.card
  have hct3 := hTt.card
  have hcC := Finset.card_le_card hsub
  have hcD : (B ∪ Cy).card = B.card + Cy.card := Finset.card_union_of_disjoint
    (Finset.disjoint_left.2 fun u hu hu' => F.disj u (hCyJ u hu') hu)
  have hconn : Conn G (B ∪ Cy) := F.conn_union (hCy.conn.insert htCy hvt)
  have hzD : z ∈ B ∪ Cy := Finset.mem_union_right _ hzCy
  have hvD : v ∈ B ∪ Cy := Finset.mem_union_left _ F.hv
  have hmid : ∀ c ∈ J \ Cy, c ≠ y → ∀ w ∈ B ∪ Cy, ¬ G.Adj w c := by
    intro c hc hcy w hw h
    obtain ⟨k1, k2⟩ := Finset.mem_sdiff.1 hc
    rcases Finset.mem_union.1 hw with hw | hw
    · have := F.eq_v hw (Or.inr k1) h
      subst this
      exact k2 (hUy' c k1 h hcy)
    · exact hcy (hedge c hc w hw h.symm)
  have hD : HasFlexibleOrderFrom G (B ∪ Cy) z := by
    refine hasOrder_of_rootBelow F.ih hconn (by omega) (by omega) hzD
      (hconn.erase (Finset.mem_union_right _ htCy) hTt.ya.ne fun w hw hzw => ?_)
      ⟨v, hvD, fun e => F.hvJ (e ▸ hzJ), fun h => hnvz h.symm⟩
    rcases Finset.mem_union.1 hw with hw | hw
    · have := F.eq_v hw (Or.inr hzJ) hzw.symm
      subst this
      exact absurd hzw.symm hnvz
    · by_cases hwC : w ∈ Ct
      · exact absurd (hedge' z hz w hwC hzw) hTt.ya.ne'
      · have h1 : w ∈ J \ Ct := Finset.mem_sdiff.2 ⟨hCyJ w hw, hwC⟩
        rw [hTt.eq] at h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h1 | h1 | h1
        · exact Or.inl h1
        · exact absurd h1 hzw.ne'
        · exact Or.inr (h1 ▸ hTt.yb.symm)
  have hnotD : ∀ c ∈ J \ Cy, c ∉ B ∪ Cy := fun c hc h => by
    obtain ⟨k1, k2⟩ := Finset.mem_sdiff.1 hc
    exact (Finset.mem_union.1 h).elim (F.disj c k1) k2
  have haJ := (Finset.mem_sdiff.1 ha).1
  have hbJ := (Finset.mem_sdiff.1 hb).1
  refine appendClique (D := B ∪ Cy) (y := y) (a := a) (b := b) (z := z)
    { mem_iff := fun u => ?_
      hy := hnotD y hyK
      ha := hnotD a ha
      hb := hnotD b hb
      hx := fun h => (Finset.mem_union.1 h).elim F.hxB fun h => F.hxJ (hCyJ x h)
      ya := hTy.ya
      yb := hTy.yb
      yx := (hxc y hy).symm
      ab := hTy.ab
      ax := (hxc a haJ).symm
      bx := (hxc b hbJ).symm
      mid := fun w hw => ⟨hmid a ha hTy.ya.ne' w hw, hmid b hb hTy.yb.ne' w hw⟩
      excl := ⟨v, hvD, hvy, hnvx⟩
      hz := hzD
      zx := (hxc z hzJ).symm
      zy := fun h => hTt.ya.ne' (hedge' z hz y hyCt h) } hD
  have h1 : u ∈ J \ Cy ↔ u = y ∨ u = a ∨ u = b := by rw [hTy.eq]; simp
  rw [Finset.mem_sdiff] at h1
  have h2 := hCyJ u
  rw [F.mem, Finset.mem_union]
  exact clique_logic h1 h2

end CutFacts

end Eppdc.Long
