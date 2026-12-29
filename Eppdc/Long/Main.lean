module

public import Eppdc.Long.FourCase
public import Eppdc.Long.FourGraphs

/-!
# A connected graph `J` with at least four vertices (Proposition `cutsb:long`)

* `GlueUse`: the three forms of Lemma `cuts:glue`, for an order of the component of `x` whose greatest
  vertex is `x`.
* `exists_order_J`: the orders of `J` to which Lemma `cuts:sweep` is applied.
* `CutFacts.edgeCase`, `CutFacts.nonEdgeCase`: the cases of the proof of `cutsb:long` in which `x` is
  adjacent to all vertices of `J`.
* `cutLong`: Proposition `cutsb:long`.
-/

@[expose] public section

namespace Eppdc.Long

open SimpleGraph Joining TwoConn

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W J B Y K S : Finset V} {x v : V}

/-! ### Lemma `cuts:glue` -/

/-- An order of `Y` with greatest vertex `x` that is a final part of a flexible order. -/
theorem hasFlexibleOrderFrom_of_glue {g : V → ℤ} (h : GlueOrder G W Y g) (hx : x ∈ Y)
    (hg : ∀ y ∈ Y, g y ≤ g x) : HasFlexibleOrderFrom G W x := by
  obtain ⟨r, hr, h1, h2, h3⟩ := h
  refine hasFlexibleOrderFrom_of_greatest (r := r) (hr := hr) (fun w hw => ?_) h1
  by_cases hwY : w ∈ Y
  · exact not_lt.1 fun h' => absurd ((h3 x hx w hwY).1 h') (not_lt.2 (hg w hwY))
  · exact (h2 w hw hwY x hx).le

/-- The three forms of Lemma `cuts:glue` for the component `Y` of `x`, where `x` is the greatest vertex
of the order of `Y`. -/
structure GlueUse (G : SimpleGraph V) (W : Finset V) (x v : V) (Y : Finset V) : Prop where
  one : ∀ (r : V → ℤ) (hr : Set.InjOn r Y), (∀ y ∈ Y, r y ≤ r x) →
    IsFlexible (OGraph.induce G Y r hr) → HasFlexibleOrderFrom G W x
  two : ∀ (r : V → ℤ) (hr : Set.InjOn r (insert v Y : Finset V)), (∀ d ∈ Y, r v < r d) →
    (∀ y ∈ Y, r y ≤ r x) → FlexibleSet (OGraph.induce G (insert v Y) r hr)
      {σ | IsSystem (OGraph.induce G (insert v Y) r hr) σ ∧ σ (v, true) ≠ [v]} →
    HasFlexibleOrderFrom G W x
  three : ∀ (r : V → ℤ) (hr : Set.InjOn r (insert v Y : Finset V)), (∀ y ∈ Y, r y ≤ r x) →
    (∃ 𝔖, StrongDouble (OGraph.induce G (insert v Y) r hr) v 𝔖) → HasFlexibleOrderFrom G W x

theorem GlueUse.of (hglue : CutGlueStatement.{u}) (hs : CutSetup G W) (hv : v ∈ W)
    (hY : IsComponentAt G W v Y) (hx : x ∈ Y) (hw : ∃ w ∈ W, w ≠ v ∧ w ∉ Y) (h2 : 2 ≤ Y.card) :
    GlueUse G W x v Y := by
  obtain ⟨g1, g2, g3⟩ := hglue V G W v Y hs hv hY hw h2
  exact ⟨fun r hr h h' => hasFlexibleOrderFrom_of_glue (g1 r hr h') hx h,
    fun r hr h h' h'' => hasFlexibleOrderFrom_of_glue (g2 r hr h h'') hx h',
    fun r hr h h' => hasFlexibleOrderFrom_of_glue (g3 r hr h') hx h⟩

/-! ### Orders of `J` -/

/-- A new smallest and a new greatest vertex. -/
theorem exists_rank_both {r : V → ℤ} (hr : Set.InjOn r J) (hv : v ∉ J) (hx : x ∉ J) (hvx : v ≠ x) :
    ∃ r' : V → ℤ, Set.InjOn r' (insert v (insert x J) : Finset V) ∧ (∀ u ∈ J, r' u = r u) ∧
      (∀ u ∈ J, r' v < r' u ∧ r' u < r' x) ∧ r' v < r' x := by
  obtain ⟨r₁, hr₁, e1, l1⟩ := exists_rank_insert hr hx
  have hv' : v ∉ insert x J := by simp [hvx, hv]
  have hn : Set.InjOn (fun u => - r₁ u) (insert x J : Finset V) := fun a ha b hb e =>
    hr₁ ha hb (neg_injective e)
  obtain ⟨r₂, hr₂, e2, l2⟩ := exists_rank_insert hn hv'
  have hJ : ∀ {u}, u ∈ J → u ∈ insert x J := fun h => Finset.mem_insert_of_mem h
  have hxx : x ∈ insert x J := Finset.mem_insert_self _ _
  have k1 := e2 x hxx
  have k2 := l2 x hxx
  refine ⟨fun u => - r₂ u, fun a ha b hb e => hr₂ ha hb (neg_injective e), fun u hu => ?_,
    fun u hu => ⟨neg_lt_neg (l2 u (hJ hu)), ?_⟩, neg_lt_neg k2⟩
  · change - r₂ u = r u
    rw [e2 u (hJ hu), neg_neg, e1 u hu]
  · change - r₂ u < - r₂ x
    rw [e2 u (hJ hu), k1, neg_neg, neg_neg]; exact l1 u hu

/-- If `J` is connected, has at least four vertices and is not complete, then it has a flexible order,
or it is a square, a paw or a diamond ordered as in `lem:four`. -/
theorem exists_order_J {n : ℕ} (ih : RootBelow.{u} n) (hn : J.card < n) (hJ : Conn G J) (h4 : 4 ≤ J.card)
    (hnc : ∃ p ∈ J, ∃ q ∈ J, p ≠ q ∧ ¬ G.Adj p q) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r J), IsFlexible (OGraph.induce G J r hr) ∨
      ∃ (k : Fin 3) (e : Fin 4 → V), (∀ a b, a < b → r (e a) < r (e b)) ∧
        (∀ y, y ∈ J ↔ ∃ a, e a = y) ∧ ∀ a b, G.Adj (e a) (e b) ↔ (shapeG k).Adj a b := by
  rcases h4.eq_or_lt with h4 | h5
  · rcases four_classify hJ h4.symm hnc with ⟨l, hl, s, hs, hls, h1, h2⟩ | ⟨k, e, h1, h2, h3⟩
    · obtain ⟨r, hr, -, h⟩ := hasFlexibleOrderFrom_small hJ (Or.inr h4.symm) hl hs hls h1 h2
      exact ⟨r, hr, Or.inl h⟩
    · obtain ⟨r, hr, hr'⟩ := exists_rank_fin h1 fun u hu => (h2 u).1 hu
      exact ⟨r, hr, Or.inr ⟨k, e, fun a b hab => by rw [hr', hr']; exact_mod_cast hab, h2, h3⟩⟩
  · obtain ⟨z, hz, hz', hy⟩ := exists_noncut hJ hnc
    obtain ⟨r, hr, -, h⟩ := hasOrder_of_rootBelow ih hJ h5 hn hz hz' hy
    exact ⟨r, hr, Or.inl h⟩

/-- A clique and a vertex that is adjacent to all its vertices form a clique. -/
theorem complete_insert (hxc : ∀ j ∈ J, G.Adj x j) (hc : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → G.Adj a b) :
    ∀ a ∈ insert x J, ∀ b ∈ insert x J, a ≠ b → G.Adj a b := by
  intro a ha b hb hab
  by_cases hax : a = x
  · subst hax
    exact hxc b ((Finset.mem_insert.1 hb).resolve_left hab.symm)
  · have haJ := (Finset.mem_insert.1 ha).resolve_left hax
    by_cases hbx : b = x
    · subst hbx; exact (hxc a haJ).symm
    · exact hc a haJ b ((Finset.mem_insert.1 hb).resolve_left hbx) hab

namespace CutFacts

variable (F : CutFacts G W x v J B)

include F

/-! ### The case in which `vx` is an edge -/

/-- The cases of the proof of `cutsb:long` in which `vx` is an edge. -/
theorem edgeCase (hleaf : LeafOrderStatement.{u}) (hsweep : SweepStatement.{u})
    (hthree : DenseThreeStatement.{u}) (U : GlueUse G W x v (insert x J)) (hJ : Conn G J)
    (h4 : 4 ≤ J.card) (hxc : ∀ j ∈ J, G.Adj x j) (hvx : G.Adj v x) : HasFlexibleOrderFrom G W x := by
  have hcard := F.card
  have hcB := F.cardB
  have hvJ := F.hvJ
  have hvY : v ∉ insert x J := by simp [F.hvx, hvJ]
  have hcY : (insert x J).card = J.card + 1 := Finset.card_insert_of_notMem F.hxJ
  by_cases hU : ∃ j ∈ J, ¬ G.Adj v j
  · obtain ⟨j, hj, hvj⟩ := hU
    obtain ⟨p, hp, hvp⟩ := F.contact
    have hcv : (insert v J).card = J.card + 1 := Finset.card_insert_of_notMem hvJ
    exact F.append hleaf hvx (hasOrder_of_rootBelow F.ih (hJ.insert hp hvp) (by omega) (by omega)
      (Finset.mem_insert_self _ _) (by rwa [Finset.erase_insert hvJ])
      ⟨j, Finset.mem_insert_of_mem hj, fun e => hvJ (e ▸ hj), hvj⟩)
  push Not at hU
  by_cases hnc : ∃ p ∈ J, ∃ q ∈ J, p ≠ q ∧ ¬ G.Adj p q
  · obtain ⟨r, hr, hor⟩ := exists_order_J F.ih (by omega) hJ h4 hnc
    obtain ⟨r', hr', e1, l1, l2⟩ := exists_rank_both hr hvJ F.hxJ F.hvx
    obtain ⟨j, hj, hmax⟩ := J.exists_max_image r' (Finset.card_pos.1 (by omega))
    obtain ⟨j', hj', hne⟩ := Finset.exists_mem_ne (by omega : 1 < J.card) j
    have mv : v ∈ insert v (insert x J) := by simp
    have mx : x ∈ insert v (insert x J) := by simp
    have mJ : ∀ {u}, u ∈ J → u ∈ insert v (insert x J) := fun h => by simp [h]
    obtain ⟨𝔖, h𝔖, -⟩ := hsweep V (OGraph.induce G (insert v (insert x J)) r' hr') v x j J
      (fun u hu => mJ hu) (fun y => by change y ∈ insert v (insert x J) ↔ _; simp) hvJ F.hxJ F.hvx
      l1 hj hmax ⟨hvx, mv, mx⟩ ⟨hU j hj, mv, mJ hj⟩ ⟨hxc j hj, mx, mJ hj⟩
      ⟨j', hj', hne, hU j' hj', mv, mJ hj'⟩ ⟨j', hj', hne, hxc j' hj', mx, mJ hj'⟩ (by
        rcases hor with h | ⟨k, e, k1, k2, k3⟩
        · exact Or.inl (isFlexible_sub_of_agree h e1 rfl _)
        · have me : ∀ a, e a ∈ J := fun a => (k2 _).2 ⟨a, rfl⟩
          refine Or.inr ⟨⟨shapeG k, e, shapeG_or k, fun a b hab => ?_, k2, fun a b => ?_⟩,
            fun y hy => ⟨⟨hU y hy, mv, mJ hy⟩, hxc y hy, mx, mJ hy⟩⟩
          · change r' _ < r' _
            rw [e1 _ (me a), e1 _ (me b)]; exact k1 a b hab
          · rw [← k3]
            exact and_iff_left ⟨mJ (me a), mJ (me b)⟩)
    refine U.three r' hr' (fun y hy => ?_) ⟨𝔖, h𝔖⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact le_rfl
    · exact (l1 y hy).2.le
  · push Not at hnc
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < J.card)
    obtain ⟨r, hr, 𝔖, -, h2, h3, -⟩ := hthree V G (insert x J) v x hvY (by omega) (complete_insert hxc hnc)
      (Finset.mem_insert_self _ _) hvx
      ⟨p, Finset.mem_insert_of_mem hp, F.ne_x hp, hU p hp⟩
    exact U.three r hr h2 ⟨𝔖, h3⟩

/-! ### The case in which `vx` is not an edge -/

set_option maxHeartbeats 1600000 in
/-- The cases of the proof of `cutsb:long` in which `vx` is not an edge. -/
theorem nonEdgeCase (hleaf : LeafOrderStatement.{u}) (hone : DenseOneStatement.{u})
    (htwo : DenseTwoGreatestStatement.{u}) (hfour : FourStatement) (htl : TriangleLeafStatement)
    (hbar : BarbellStatement) (U : GlueUse G W x v (insert x J)) (hJ : Conn G J) (h4 : 4 ≤ J.card)
    (hxc : ∀ j ∈ J, G.Adj x j) (hnvx : ¬ G.Adj v x) : HasFlexibleOrderFrom G W x := by
  classical
  have hcard := F.card
  have hcB := F.cardB
  have hvJ := F.hvJ
  have hvY : v ∉ insert x J := by simp [F.hvx, hvJ]
  have hcY : (insert x J).card = J.card + 1 := Finset.card_insert_of_notMem F.hxJ
  have hcY' : (insert v (insert x J)).card = (insert x J).card + 1 := Finset.card_insert_of_notMem hvY
  have hxY : x ∈ insert x J := Finset.mem_insert_self _ _
  -- a complete graph `J` and a suitable order of `v + Y`
  have full : (∀ a ∈ J, ∀ b ∈ J, a ≠ b → G.Adj a b) →
      (∃ (r : V → ℤ) (hr : Set.InjOn r (insert v (insert x J) : Finset V)),
        (∀ w ∈ insert v (insert x J), r v ≤ r w) ∧ (∀ w ∈ insert v (insert x J), r w ≤ r x) ∧
        IsFlexible (OGraph.induce G (insert v (insert x J)) r hr)) → HasFlexibleOrderFrom G W x := by
    rintro hc ⟨r, hr, h1, h2, h3⟩
    have hlt : ∀ d ∈ insert x J, r v < r d := fun d hd =>
      lt_of_le_of_ne (h1 d (Finset.mem_insert_of_mem hd)) fun e => hvY
        (hr (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hd) e ▸ hd)
    obtain ⟨u, hu, hvu⟩ := F.contact
    have huY := Finset.mem_insert_of_mem (b := x) hu
    refine U.two r hr hlt (fun y hy => h2 y (Finset.mem_insert_of_mem hy))
      (flexibleSet_of_universal (E := OGraph.induce G (insert v (insert x J)) r hr) (u := u) h3
        (Finset.mem_insert_of_mem huY) (Finset.mem_insert_self _ _) (hlt u huY) fun y hy hyu =>
        ⟨?_, Finset.mem_insert_of_mem huY, hy⟩)
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hvu.symm
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact (hxc u hu).symm
      · exact hc u hu y hy hyu.symm
  by_cases hU : ∃ j ∈ J, ¬ G.Adj v j
  swap
  · -- all vertices of `J` are adjacent to `v`
    push Not at hU
    by_cases hnc : ∃ p ∈ J, ∃ q ∈ J, p ≠ q ∧ ¬ G.Adj p q
    · obtain ⟨y, hy, z, hz, hyz, hn⟩ := hnc
      have hub : ∀ T ⊆ J, Conn G (insert v T) := fun T hT => conn_of_hub (Finset.mem_insert_self _ _)
        fun u hu huv => hU u (hT ((Finset.mem_insert.1 hu).resolve_left huv))
      exact F.pairTest h4 hxc hnvx hy hz hyz hn (hU y hy) (hub _ (Finset.erase_subset _ _))
        (hub _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
    · push Not at hnc
      refine full hnc (hone V G (insert v (insert x J)) v x (by omega) (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hxY) F.hvx hnvx fun a ha b hb hab h1 h2 => ?_)
      have hY := complete_insert hxc hnc
      have hv : ∀ c ∈ insert x J, c ≠ x → G.Adj v c := fun c hc hcx =>
        hU c ((Finset.mem_insert.1 hc).resolve_left hcx)
      by_cases hav : a = v
      · have hbY := (Finset.mem_insert.1 hb).resolve_left fun e => hab (hav.trans e.symm)
        exact hav ▸ hv b hbY fun e => h1 ⟨hav, e⟩
      · have haY := (Finset.mem_insert.1 ha).resolve_left hav
        by_cases hbv : b = v
        · exact hbv ▸ (hv a haY fun e => h2 ⟨e, hbv⟩).symm
        · exact hY a haY b ((Finset.mem_insert.1 hb).resolve_left hbv) hab
  obtain ⟨j₀, hj₀, hvj₀⟩ := hU
  by_cases hall : ∀ y ∈ J, G.Adj v y → ¬ Conn G (J.erase y)
  · exact F.allCut hleaf hJ hxc hnvx hall
  push Not at hall
  rcases h4.eq_or_lt with h4' | h5
  swap
  · -- `|J| ≥ 5`, and the neighbour `y` of `v` is not a cut vertex of `J`
    obtain ⟨y, hy, hvy, hcon⟩ := hall
    refine F.prefixAppend hleaf htl hnvx hy (hxc y hy).symm hvy.symm ?_
    obtain ⟨p, hp, hpy, hvp⟩ : ∃ p ∈ J, p ≠ y ∧ G.Adj v p := by
      obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := F.two hnvx
      by_cases e : p = y
      · exact ⟨q, hq, fun e' => hpq (e.trans e'.symm), h2⟩
      · exact ⟨p, hp, e, h1⟩
    have hvT : v ∉ J.erase y := fun h => hvJ (Finset.mem_erase.1 h).2
    have hcT : (insert v (J.erase y)).card = (J.card - 1) + 1 := by
      rw [Finset.card_insert_of_notMem hvT, Finset.card_erase_of_mem hy]
    exact hasOrder_of_rootBelow F.ih (hcon.insert (Finset.mem_erase.2 ⟨hpy, hp⟩) hvp) (by omega)
      (by omega) (Finset.mem_insert_self _ _) (by rwa [Finset.erase_insert hvT])
      ⟨j₀, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun e => hvj₀ (e ▸ hvy), hj₀⟩),
        fun e => hvJ (e ▸ hj₀), hvj₀⟩
  -- `|J| = 4`
  by_cases hnc : ∃ p ∈ J, ∃ q ∈ J, p ≠ q ∧ ¬ G.Adj p q
  swap
  · push Not at hnc
    obtain ⟨u, hu, hvu⟩ := F.contact
    refine full hnc (htwo V G (insert x J) v x hvY (Or.inr (by omega)) (complete_insert hxc hnc)
      ⟨u, Finset.mem_insert_of_mem hu, hvu⟩ hxY hnvx)
  obtain ⟨p, hp, q, hq, hpq, hvp, hvq⟩ := F.two hnvx
  have hc1 := Finset.card_filter_add_card_filter_not (s := J) (fun u => G.Adj v u)
  have hc2 : 2 ≤ (J.filter fun u => G.Adj v u).card := Finset.one_lt_card.2
    ⟨p, Finset.mem_filter.2 ⟨hp, hvp⟩, q, Finset.mem_filter.2 ⟨hq, hvq⟩, hpq⟩
  have hc3 : 1 ≤ (J.filter fun u => ¬ G.Adj v u).card := Finset.card_pos.2
    ⟨j₀, Finset.mem_filter.2 ⟨hj₀, hvj₀⟩⟩
  rcases (by omega : (J.filter fun u => G.Adj v u).card = 2 ∨ (J.filter fun u => G.Adj v u).card = 3)
    with hU2 | hU3
  · obtain ⟨a, b, hab, e1⟩ := Finset.card_eq_two.1 hU2
    obtain ⟨c, d, hcd, e2⟩ := Finset.card_eq_two.1
      (by omega : (J.filter fun u => ¬ G.Adj v u).card = 2)
    have m1 : ∀ u, (u ∈ J ∧ G.Adj v u) ↔ u = a ∨ u = b := fun u => by
      rw [← Finset.mem_filter (s := J) (p := fun u => G.Adj v u), e1]; simp
    have m2 : ∀ u, (u ∈ J ∧ ¬ G.Adj v u) ↔ u = c ∨ u = d := fun u => by
      rw [← Finset.mem_filter (s := J) (p := fun u => ¬ G.Adj v u), e2]; simp
    have ha := (m1 a).2 (Or.inl rfl)
    have hb := (m1 b).2 (Or.inr rfl)
    have hc := (m2 c).2 (Or.inl rfl)
    have hd := (m2 d).2 (Or.inr rfl)
    exact F.fourTwo hleaf htl hfour hbar h4'.symm hJ hxc hnvx hnc (a := a) (b := b) (c := c) (d := d)
      (fun u => by have := m1 u; have := m2 u; tauto) hab (fun e => hc.2 (e ▸ ha.2))
      (fun e => hd.2 (e ▸ ha.2)) (fun e => hc.2 (e ▸ hb.2)) (fun e => hd.2 (e ▸ hb.2)) hcd ha.2 hb.2
      hc.2 hd.2
  · obtain ⟨a, b, c, hab, hac, hbc, e1⟩ := Finset.card_eq_three.1 hU3
    obtain ⟨q, e2⟩ := Finset.card_eq_one.1
      (by omega : (J.filter fun u => ¬ G.Adj v u).card = 1)
    have m1 : ∀ u, (u ∈ J ∧ G.Adj v u) ↔ u = a ∨ u = b ∨ u = c := fun u => by
      rw [← Finset.mem_filter (s := J) (p := fun u => G.Adj v u), e1]; simp
    have m2 : ∀ u, (u ∈ J ∧ ¬ G.Adj v u) ↔ u = q := fun u => by
      rw [← Finset.mem_filter (s := J) (p := fun u => ¬ G.Adj v u), e2]; simp
    have ha := (m1 a).2 (Or.inl rfl)
    have hb := (m1 b).2 (Or.inr (Or.inl rfl))
    have hc := (m1 c).2 (Or.inr (Or.inr rfl))
    have hq := (m2 q).2 rfl
    exact F.fourThree h4'.symm hJ hxc hnvx hnc (a := a) (b := b) (c := c) (q := q)
      (fun u => by have := m1 u; have := m2 u; tauto) hab hac (fun e => hq.2 (e ▸ ha.2)) hbc
      (fun e => hq.2 (e ▸ hb.2)) (fun e => hq.2 (e ▸ hc.2)) ha.2 hb.2 hc.2

end CutFacts

/-- **Proposition `cutsb:long`** of the paper.  The hypothesis `DenseTwoGreatestStatement` is the second
assertion of `prop:dense` (ii), in which the greatest vertex is prescribed; the proof uses it for
`|J| = 4`. -/
theorem cutLong (hleaf : LeafOrderStatement.{u}) (hglue : CutGlueStatement.{u})
    (hsweep : SweepStatement.{u}) (hone : DenseOneStatement.{u}) (htwo : DenseTwoGreatestStatement.{u})
    (hthree : DenseThreeStatement.{u}) (hfour : FourStatement) (htl : TriangleLeafStatement)
    (hbar : BarbellStatement) : CutLongStatement.{u} := by
  intro V _ G W x v Y hs he hd hcut hY hx hJ h4
  have F := CutFacts.of hs he hd hcut hY hx
  have hJ' : Conn G (Y.erase x) := conn_iff.2 hJ
  have hcard := F.card
  have hcB := F.cardB
  have hYc : Y.card = (Y.erase x).card + 1 := by
    rw [Finset.card_erase_of_mem hx]
    have := Finset.card_pos.2 ⟨x, hx⟩
    omega
  obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < (W \ Y).card) v
  have U : GlueUse G W x v Y := GlueUse.of hglue hs hcut.1 hY hx
    ⟨w, (Finset.mem_sdiff.1 hw).1, hwv, (Finset.mem_sdiff.1 hw).2⟩ (by omega)
  by_cases hxc : ∀ j ∈ Y.erase x, G.Adj x j
  · rw [← Finset.insert_erase hx] at U
    by_cases hvx : G.Adj v x
    · exact F.edgeCase hleaf hsweep hthree U hJ' h4 hxc hvx
    · exact F.nonEdgeCase hleaf hone htwo hfour htl hbar U hJ' h4 hxc hvx
  · push Not at hxc
    obtain ⟨j, hj, hxj⟩ := hxc
    obtain ⟨hjx, hjY⟩ := Finset.mem_erase.1 hj
    obtain ⟨r, hr, h1, h2⟩ := HasFlexibleOrderFrom.exists_greatest (hasOrder_of_rootBelow hs.ih
      (conn_iff.2 hY.2.2.1) (by omega) (by omega) hx hJ' ⟨j, hjY, hjx, hxj⟩)
    exact U.one r hr h1 h2

end Eppdc.Long
