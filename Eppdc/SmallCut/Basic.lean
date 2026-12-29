module

public import Eppdc.CutsStatements
public import Eppdc.TwoConn
public import Eppdc.Pair
public import Eppdc.Double.Transport

/-!
# Small branches at a cut vertex: common tools

* `conn_compl`, `two_contacts`: the consequences (C1) and (C3) of the standing assumptions.
* `glue_flexible`, `glue_single`, `glue_double`: Lemma `cuts:glue` (the hypothesis
  `CutGlueStatement`) in the form in which it is used in Section 12.
* `StrongTo`: the order `c, D` is strongly double for an order of `D` with a prescribed greatest
  vertex; `strongTo_of_fin` transports a strong double system from a graph on `Fin n`.
* `append_pair_ranked`, `append_pair`: Lemma `lem:pair` (i) for induced subgraphs.
* `order_insert_two`: the induction hypothesis for `B` together with two further vertices.
-/

@[expose] public section

namespace Eppdc.SmallCut

open SimpleGraph Eppdc.TwoConn Eppdc.Joining Eppdc.Pair

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W Y B D : Finset V} {x v c p q : V}

/-! ### The standing assumptions -/

/-- (C1): the graph on `B = W \ Y` is connected. -/
theorem conn_compl (hW : Conn G W) (hv : v ∈ W) (hY : IsComponentAt G W v Y) :
    Conn G (W \ Y) := by
  obtain ⟨-, hvY, -, hcl⟩ := hY
  refine conn_of_comps (c := v) (Finset.mem_sdiff.2 ⟨hv, hvY⟩) fun C hC => ?_
  by_contra hvC
  have hC' : IsComp G W C := ⟨hC.sub.trans Finset.sdiff_subset, hC.conn, fun u hu w hw huw =>
    hC.closed u hu w (Finset.mem_sdiff.2 ⟨hw, fun hwY => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 (hC.sub hu)
      exact h2 (hcl w hwY u h1 (by rintro rfl; exact hvC hu) huw.symm)⟩) huw⟩
  exact hvC (hC'.eq_of_conn hW ▸ hv)

/-- (C3): a cut vertex has at least two neighbours in every component with at least two
vertices. -/
theorem two_contacts (S : CutSetup G W) (hc : c ∈ W) (hD : IsComponentAt G W c D)
    (hout : ∃ w ∈ W, w ≠ c ∧ w ∉ D) (h2 : 2 ≤ D.card) :
    ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧ G.Adj c p ∧ G.Adj c q := by
  obtain ⟨hDW, hcD, hconn, hcl⟩ := hD
  obtain ⟨d, hd⟩ : D.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨u, hu, w, hw, h1, h3, h4⟩ := (conn_iff.2 S.connected).exists_adj (· ∈ D) (hDW hd) hd hc hcD
  have key : ∀ w ∈ W, w ∉ D → ∀ u ∈ D, G.Adj u w → w = c := fun w hw hwD u hu h => by
    by_contra e
    exact hwD (hcl u hu w hw e h)
  obtain rfl := key w hw h3 u h1 h4
  by_contra hcon
  push Not at hcon
  refine S.bridges ⟨D, u, w, hDW, h1, hw, h3, h4, h2, ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨z, hz, hzw, hzD⟩ := hout
    exact Finset.one_lt_card.2 ⟨z, Finset.mem_sdiff.2 ⟨hz, hzD⟩, w, Finset.mem_sdiff.2 ⟨hw, h3⟩, hzw⟩
  · obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.1 hb
    obtain rfl := key b hb1 hb2 a ha hab
    refine ⟨?_, rfl⟩
    by_contra e
    exact hcon a ha u h1 e hab.symm h4.symm

/-! ### Gluing -/

theorem from_glueOrder {g : V → ℤ} (hx : x ∈ D) (hmax : ∀ d ∈ D, g d ≤ g x)
    (H : GlueOrder G W D g) : HasFlexibleOrderFrom G W x := by
  obtain ⟨r, hr, h1, h2, h3⟩ := H
  refine hasFlexibleOrderFrom_of_greatest (r := r) (hr := hr) (fun w hw => ?_) h1
  by_cases hwD : w ∈ D
  · by_contra h
    exact absurd ((h3 x hx w hwD).1 (not_le.1 h)) (not_lt.2 (hmax w hwD))
  · exact (h2 w hw hwD x hx).le

/-- Lemma `cuts:glue` (i) for a component with a prescribed greatest vertex `x`. -/
theorem glue_flexible (hglue : CutGlueStatement.{u}) (S : CutSetup G W) (hc : c ∈ W)
    (hD : IsComponentAt G W c D) (hout : ∃ w ∈ W, w ≠ c ∧ w ∉ D) (h2 : 2 ≤ D.card) (hx : x ∈ D)
    (h : HasFlexibleOrderFrom G D x) : HasFlexibleOrderFrom G W x := by
  obtain ⟨r, hr, h1, h3⟩ := HasFlexibleOrderFrom.exists_greatest h
  exact from_glueOrder hx h1 ((hglue V G W c D S hc hD hout h2).1 r hr h3)

/-- Lemma `cuts:glue` (ii) for a component with a prescribed greatest vertex `x`. -/
theorem glue_single (hglue : CutGlueStatement.{u}) (S : CutSetup G W) (hc : c ∈ W)
    (hD : IsComponentAt G W c D) (hout : ∃ w ∈ W, w ≠ c ∧ w ∉ D) (h2 : 2 ≤ D.card) (hx : x ∈ D)
    {g : V → ℤ} (hg : Set.InjOn g (insert c D : Finset V)) (hmin : ∀ d ∈ D, g c < g d)
    (hmax : ∀ d ∈ D, g d ≤ g x)
    (h : FlexibleSet (OGraph.induce G (insert c D) g hg)
      {σ | IsSystem (OGraph.induce G (insert c D) g hg) σ ∧ σ (c, true) ≠ [c]}) :
    HasFlexibleOrderFrom G W x :=
  from_glueOrder hx hmax ((hglue V G W c D S hc hD hout h2).2.1 g hg hmin h)

/-- The order `c, D` is strongly double for some order of `D` with greatest vertex `x`. -/
def StrongTo (G : SimpleGraph V) (c : V) (D : Finset V) (x : V) : Prop :=
  ∃ (g : V → ℤ) (hg : Set.InjOn g (insert c D : Finset V)), (∀ d ∈ D, g d ≤ g x) ∧
    ∃ 𝔖, StrongDouble (OGraph.induce G (insert c D) g hg) c 𝔖

/-- Lemma `cuts:glue` (iii) for a component with a prescribed greatest vertex `x`. -/
theorem glue_double (hglue : CutGlueStatement.{u}) (S : CutSetup G W) (hc : c ∈ W)
    (hD : IsComponentAt G W c D) (hout : ∃ w ∈ W, w ≠ c ∧ w ∉ D) (h2 : 2 ≤ D.card) (hx : x ∈ D)
    (h : StrongTo G c D x) : HasFlexibleOrderFrom G W x := by
  obtain ⟨g, hg, hmax, h⟩ := h
  exact from_glueOrder hx hmax ((hglue V G W c D S hc hD hout h2).2.2 g hg h)

/-- `prop:dense` (iii) for a clique `D` whose vertex `x` is adjacent to `c`. -/
theorem strongTo_of_dense (hdense : DenseThreeStatement.{u}) (hc : c ∉ D) (h3 : 3 ≤ D.card)
    (hK : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → G.Adj a b) (hx : x ∈ D) (hcx : G.Adj c x)
    (hc2 : ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧ G.Adj c p ∧ G.Adj c q) : StrongTo G c D x := by
  obtain ⟨g, hg, 𝔖, -, h1, h2, -⟩ := hdense V G D c x hc h3 hK hx hcx (by
    obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := hc2
    by_cases e : p = x
    · exact ⟨q, hq, fun e' => hpq (e.trans e'.symm), h2⟩
    · exact ⟨p, hp, e, h1⟩)
  exact ⟨g, hg, h1, 𝔖, h2⟩

/-! ### Explicit graphs -/

section Fin

variable {n : ℕ} {H : SimpleGraph (Fin n)} {e : Fin n → V}

/-- A flexible natural order of a graph on `Fin n`, transported to an induced subgraph. -/
theorem hasOrder_of_fin (he : Function.Injective e) (hW : ∀ w, w ∈ W ↔ ∃ i, e i = w)
    (hadj : ∀ i j, i < j → (G.Adj (e i) (e j) ↔ H.Adj i j)) (h : IsFlexible (natOrder H))
    {i₀ : Fin n} (hi : ∀ i, i₀ ≤ i) : HasFlexibleOrderFrom G W (e i₀) := by
  obtain ⟨r, hr, h1, h2⟩ := exists_order_of_embedding (K := natOrder H)
    (fun _ => Finset.mem_univ _) he hW (adj_iff_of_lt hadj) h
  refine ⟨r, hr, fun w hw => ?_, h2⟩
  obtain ⟨i, rfl⟩ := (hW w).1 hw
  rw [h1, h1]
  exact Int.ofNat_le.2 (hi i)

omit [DecidableEq V] in
/-- The rank function of an enumeration. -/
theorem exists_rank_of_fin (he : Function.Injective e) (hW : ∀ w, w ∈ W ↔ ∃ i, e i = w) :
    ∃ r : V → ℤ, Set.InjOn r W ∧ ∀ i, r (e i) = (i.1 : ℤ) := by
  have h0 : ∀ i, Function.extend e (fun i => (i.1 : ℤ)) 0 (e i) = (i.1 : ℤ) := fun i =>
    he.extend_apply _ _ i
  refine ⟨_, ?_, h0⟩
  intro u hu w hw h
  obtain ⟨i, rfl⟩ := (hW u).1 hu
  obtain ⟨j, rfl⟩ := (hW w).1 hw
  rw [h0, h0] at h
  rw [Fin.ext (Int.ofNat_inj.1 h)]

/-- A strong double system of a graph on `Fin n` in the natural order, transported to an induced
subgraph. -/
theorem strongTo_of_fin (he : Function.Injective e) {i₀ i₁ : Fin n} (hi : ∀ i, i ≤ i₁)
    (hW : ∀ w, w ∈ insert (e i₀) D ↔ ∃ i, e i = w)
    (hadj : ∀ i j, i < j → (G.Adj (e i) (e j) ↔ H.Adj i j))
    (h : ∃ 𝔖, StrongDouble (natOrder H) i₀ 𝔖) : StrongTo G (e i₀) D (e i₁) := by
  obtain ⟨r, hr, h1⟩ := exists_rank_of_fin he hW
  obtain ⟨𝔖, h⟩ := h
  refine ⟨r, hr, fun d hd => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (hW d).1 (Finset.mem_insert_of_mem hd)
    rw [h1, h1]
    exact Int.ofNat_le.2 (hi i)
  · have hm : ∀ i, e i ∈ insert (e i₀) D := fun i => (hW _).2 ⟨i, rfl⟩
    obtain ⟨𝔖', h', -⟩ := Double.strongDouble_transport (φ := e) (D := natOrder H)
      (D' := OGraph.induce G (insert (e i₀) D) r hr) he.injOn (by
        ext w
        rw [Finset.mem_image]
        exact (hW w).trans ⟨fun ⟨i, h⟩ => ⟨i, Finset.mem_univ _, h⟩, fun ⟨i, _, h⟩ => ⟨i, h⟩⟩)
      (fun i _ j _ => ⟨fun h => (adj_iff_of_lt hadj i j).1 h.1,
        fun h => ⟨(adj_iff_of_lt hadj i j).2 h, hm i, hm j⟩⟩)
      (fun i _ j _ => by
        change r (e i) < r (e j) ↔ (i.1 : ℤ) < (j.1 : ℤ)
        rw [h1, h1]) h
    exact ⟨𝔖', h'⟩

end Fin

/-! ### Appending a pair -/

/-- **Lemma `lem:pair` (i)** for induced subgraphs: the adjacent vertices `a, b` are appended, in
this order, to a flexible order `r` of `D` whose last contact `i` is exclusive. -/
theorem append_pair_ranked {a b i : V} {r : V → ℤ} {hr : Set.InjOn r D}
    (hf : IsFlexible (OGraph.induce G D r hr)) (hW : ∀ w, w ∈ W ↔ w = b ∨ w = a ∨ w ∈ D)
    (ha : a ∉ D) (hb : b ∉ D) (hab : G.Adj a b) (h1 : ∃ c ∈ D, G.Adj c a ∧ ¬ G.Adj c b)
    (hi : i ∈ D) (hie : (G.Adj i a ∧ ¬ G.Adj i b) ∨ (G.Adj i b ∧ ¬ G.Adj i a))
    (hlast : ∀ c ∈ D, (G.Adj c a ∨ G.Adj c b) → r c ≤ r i) :
    ∃ (r' : V → ℤ) (hr' : Set.InjOn r' W), (∀ u ∈ D, r' u = r u) ∧ (∀ u ∈ D, r' u < r' a) ∧
      r' a < r' b ∧ IsFlexible (OGraph.induce G W r' hr') := by
  obtain ⟨r₁, hr₁, e1, l1⟩ := exists_rank_insert hr ha
  have hb' : b ∉ insert a D := by simp [hb, hab.ne']
  obtain ⟨r₂, hr₂, e2, l2⟩ := exists_rank_insert hr₁ hb'
  have hW' : insert b (insert a D) = W := by ext w; simp [hW]
  rw [hW'] at hr₂
  have haa : a ∈ insert a D := Finset.mem_insert_self _ _
  have e3 : ∀ u ∈ D, r₂ u = r u := fun u hu => by
    rw [e2 u (Finset.mem_insert_of_mem hu), e1 u hu]
  have l3 : r₂ a < r₂ b := l2 a haa
  have l4 : ∀ u ∈ D, r₂ u < r₂ a := fun u hu => by
    rw [e3 u hu, e2 a haa, ← e1 u hu]; exact l1 u hu
  have hT : W \ {a, b} = D := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, hW]
    constructor
    · tauto
    · intro h
      refine ⟨by tauto, ?_⟩
      rintro (rfl | rfl)
      · exact ha h
      · exact hb h
  have haW : a ∈ W := (hW a).2 (by simp)
  have hbW : b ∈ W := (hW b).2 (by simp)
  have hDW : ∀ u ∈ D, u ∈ W := fun u hu => (hW u).2 (by simp [hu])
  have hT' : ∀ u ∈ D, u ∈ W \ {a, b} := fun u hu => by rwa [hT]
  refine ⟨r₂, hr₂, e3, l4, l3, ?_⟩
  have ex : ∀ {u s t}, u ∈ D → s ∈ W → t ∈ W → G.Adj u s ∧ ¬ G.Adj u t →
      ExclusiveTo (OGraph.induce G W r₂ hr₂) (W \ {a, b}) s t u := fun {u s t} hu hs _ h =>
    ⟨hT' u hu, ⟨h.1, hDW u hu, hs⟩, fun h' => h.2 h'.1⟩
  obtain ⟨c, hc, hc'⟩ := h1
  refine isFlexible_upper_pair_one (E := OGraph.induce G W r₂ hr₂) (a := a) (b := b) (i := i)
    haW hbW ⟨hab, haW, hbW⟩ l3 (fun w hw h1 h2 => l4 w ?_)
    (isFlexible_sub_of_agree hf e3 hT _) ⟨c, ex hc haW hbW hc'⟩ ⟨⟨hT' i hi, ?_⟩, ?_⟩
    (hie.imp (ex hi haW hbW) (ex hi hbW haW))
  · have := (hW w).1 hw; tauto
  · exact hie.imp (fun h => ⟨h.1, hDW i hi, haW⟩) fun h => ⟨h.1, hDW i hi, hbW⟩
  · rintro w ⟨hw, hw'⟩ hwi
    change w ∈ W \ {a, b} at hw
    rw [hT] at hw
    change r₂ w < r₂ i
    rw [e3 w hw, e3 i hi]
    exact lt_of_le_of_ne (hlast w hw (hw'.imp (fun h => h.1) fun h => h.1)) fun e =>
      hwi (hr hw hi e)

/-- Lemma `lem:pair` (i), where the last contact is the greatest vertex `i` of `D`. -/
theorem append_pair {a b i : V} (hf : HasFlexibleOrderFrom G D i)
    (hW : ∀ w, w ∈ W ↔ w = b ∨ w = a ∨ w ∈ D)
    (ha : a ∉ D) (hb : b ∉ D) (hab : G.Adj a b) (h1 : ∃ c ∈ D, G.Adj c a ∧ ¬ G.Adj c b)
    (hi : i ∈ D) (hie : (G.Adj i a ∧ ¬ G.Adj i b) ∨ (G.Adj i b ∧ ¬ G.Adj i a)) :
    HasFlexibleOrderFrom G W b := by
  obtain ⟨r, hr, hmax, hf⟩ := HasFlexibleOrderFrom.exists_greatest hf
  obtain ⟨r', hr', -, h2, h3, h4⟩ := append_pair_ranked hf hW ha hb hab h1 hi hie
    fun c hc _ => hmax c hc
  refine hasFlexibleOrderFrom_of_greatest (hr := hr') (fun w hw => ?_) h4
  rcases (hW w).1 hw with rfl | rfl | hw
  · exact le_rfl
  · exact h3.le
  · exact ((h2 w hw).trans h3).le

/-! ### Use of the induction hypothesis -/

/-- The graph on `B + p + q` has a flexible order with smallest vertex `q`, if it is connected
without `q` and `q` has a non-neighbour in `B`. -/
theorem order_insert_two {n : ℕ} (ih : RootBelow.{u} n) (hB : Conn G B) (h3 : 3 ≤ B.card)
    (hn : B.card + 2 < n) (hp : p ∉ B) (hq : q ∉ B) (hpq : p ≠ q) (hp' : ∃ s ∈ B, G.Adj p s)
    (hq' : ∃ s ∈ insert p B, G.Adj q s) (hw : ∃ w ∈ B, ¬ G.Adj q w) :
    HasFlexibleOrderFrom G (insert q (insert p B)) q := by
  obtain ⟨s, hs, hps⟩ := hp'
  obtain ⟨t, ht, hqt⟩ := hq'
  obtain ⟨w, hw, hqw⟩ := hw
  have h1 : Conn G (insert p B) := hB.insert hs hps
  have hq2 : q ∉ insert p B := by simp [hq, hpq.symm]
  have hcard : (insert q (insert p B)).card = B.card + 2 := by
    rw [Finset.card_insert_of_notMem hq2, Finset.card_insert_of_notMem hp]
  refine hasOrder_of_rootBelow ih (h1.insert ht hqt) (by omega) (by omega)
    (Finset.mem_insert_self _ _) (by rwa [Finset.erase_insert hq2])
    ⟨w, by simp [hw], by rintro rfl; exact hq hw, hqw⟩

end Eppdc.SmallCut
