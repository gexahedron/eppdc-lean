module

public import Eppdc.Long.Paw

/-!
# First segments of an order (Lemmas `cutsb:append-J` and `cutsb:prefix`)

* `CutFacts G W x v J B`: the notation of Section `s:cuts` and the consequences (C1), (C2), (C3) of
  the standing assumptions.
* `CutFacts.append`, `cutAppend`: Lemma `cutsb:append-J`.
* `CutFacts.firstSegment`, `cutPrefix`: Lemma `cutsb:prefix`.
-/

@[expose] public section

namespace Eppdc.Long

open SimpleGraph Joining TwoConn

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W J B Y K S : Finset V} {x v : V}

/-! ### Orders given by an enumeration -/

omit [DecidableEq V] in
/-- A finite set that is listed by `φ` can be ordered as in the list. -/
theorem exists_rank_fin {n : ℕ} [NeZero n] {φ : Fin n → V} (hφ : Function.Injective φ)
    (hS : ∀ u ∈ S, ∃ i, φ i = u) : ∃ r : V → ℤ, Set.InjOn r S ∧ ∀ i, r (φ i) = (i.1 : ℤ) := by
  have h : ∀ i, Function.invFun φ (φ i) = i := Function.leftInverse_invFun hφ
  refine ⟨fun u => ((Function.invFun φ u).1 : ℤ), fun a ha b hb e => ?_, fun i => by simp only [h]⟩
  obtain ⟨i, rfl⟩ := hS a ha
  obtain ⟨j, rfl⟩ := hS b hb
  simp only [h] at e
  rw [Fin.ext (Int.ofNat_inj.1 e)]

/-- Flexibility up to a pair is transported along an enumeration of the vertices. -/
theorem orderUpTo_of_inj {n : ℕ} [NeZero n] {H : SimpleGraph (Fin n)} {D : OGraph V} {φ : Fin n → V}
    (hφ : Function.Injective φ) (hv : ∀ u, u ∈ D.verts ↔ ∃ i, φ i = u)
    (hadj : ∀ i j, D.graph.Adj (φ i) (φ j) ↔ H.Adj i j)
    (hlt : ∀ i j, i < j → D.rank (φ i) < D.rank (φ j)) {i j : Fin n} {b c : Bool}
    (h : OrderFlexibleUpTo (natOrder H) (natPort H (i, b)) (natPort H (j, c))) :
    Branch.OrderUpTo D ⟨(φ i, b), (hv _).2 ⟨i, rfl⟩⟩ ⟨(φ j, c), (hv _).2 ⟨j, rfl⟩⟩ :=
  (isoOfInj hφ hv hadj hlt).flexibleUpTo_mp h

/-- The flexibility of an induced order does not depend on the name of the set. -/
theorem isFlexible_congr {S' : Finset V} {r : V → ℤ} {hr : Set.InjOn r S} (e : S = S')
    (h : IsFlexible (OGraph.induce G S r hr)) :
    ∃ hr' : Set.InjOn r S', IsFlexible (OGraph.induce G S' r hr') := by
  subst e; exact ⟨hr, h⟩

/-- A complete set with three vertices is a triangle. -/
theorem exists_isTri {c : V} (hc : c ∈ K)
    (h : K.card = 3 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) : ∃ a b, IsTri G K c a b := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1
    (by rw [Finset.card_erase_of_mem hc, h.1] : (K.erase c).card = 2)
  have ha : a ∈ K.erase c := by rw [he]; simp
  have hb : b ∈ K.erase c := by rw [he]; simp
  obtain ⟨ha1, ha2⟩ := Finset.mem_erase.1 ha
  obtain ⟨hb1, hb2⟩ := Finset.mem_erase.1 hb
  exact ⟨a, b, by rw [← he, Finset.insert_erase hc], h.2 c hc a ha2 ha1.symm, h.2 c hc b hb2 hb1.symm,
    h.2 a ha2 b hb2 hab⟩

/-! ### The notation of the section -/

/-- The notation of Section `s:cuts`: `W` is the vertex set of `G`, `v` is a cut vertex, `x + J` is
the component of `x` after deleting `v`, and `B` consists of the other vertices.  The fields are the
consequences (C1), (C2), (C3) of the standing assumptions in the form in which they are used. -/
structure CutFacts (G : SimpleGraph V) (W : Finset V) (x v : V) (J B : Finset V) : Prop where
  ih : RootBelow.{u} W.card
  mem : ∀ u, u ∈ W ↔ u = x ∨ u ∈ J ∨ u ∈ B
  hxJ : x ∉ J
  hxB : x ∉ B
  hv : v ∈ B
  disj : ∀ u ∈ J, u ∉ B
  card : W.card = 1 + J.card + B.card
  connB : Conn G B
  cardB : 2 ≤ B.card
  connH : Conn G (W.erase x)
  cross : ∀ b ∈ B, b ≠ v → ∀ y, y = x ∨ y ∈ J → ¬ G.Adj b y
  contact : ∃ j ∈ J, G.Adj v j
  two : ¬ G.Adj v x → ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ G.Adj v a ∧ G.Adj v b

theorem CutFacts.of (h : CutSetup G W) (he : Eligible G W x)
    (hd : ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj x a ∧ G.Adj x b) (hcut : IsCutVertexOn G W v)
    (hY : IsComponentAt G W v Y) (hxY : x ∈ Y) : CutFacts G W x v (Y.erase x) (W \ Y) := by
  obtain ⟨hYW, hvY, hYc, hcl⟩ := hY
  obtain ⟨hvW, hvc⟩ := hcut
  have hW : Conn G W := conn_iff.2 h.connected
  have hxW := hYW hxY
  have hvx : v ≠ x := fun e => hvY (e ▸ hxY)
  have hmem : ∀ u, u ∈ W ↔ u = x ∨ u ∈ Y.erase x ∨ u ∈ W \ Y := by
    intro u
    simp only [Finset.mem_erase, Finset.mem_sdiff]
    by_cases h1 : u = x
    · subst h1; simp [hxW]
    · by_cases h2 : u ∈ Y
      · simp [h1, h2, hYW h2]
      · simp [h1, h2]
  have hvB : v ∈ W \ Y := Finset.mem_sdiff.2 ⟨hvW, hvY⟩
  have hcross : ∀ b ∈ W \ Y, b ≠ v → ∀ y ∈ Y, ¬ G.Adj b y := fun b hb hbv y hy hby =>
    (Finset.mem_sdiff.1 hb).2 (hcl y hy b (Finset.mem_sdiff.1 hb).1 hbv hby.symm)
  have hcard : 2 ≤ (W \ Y).card := by
    by_contra hlt
    have h1 : W \ Y = {v} := by
      refine (Finset.eq_singleton_iff_unique_mem).2 ⟨hvB, fun u hu => ?_⟩
      exact Finset.card_le_one.1 (by omega) u hu v hvB
    refine hvc ((conn_iff.2 hYc).connected ?_)
    ext u
    constructor
    · rintro ⟨h2, h3⟩
      by_contra h4
      exact h3 (Finset.mem_singleton.1 (h1 ▸ Finset.mem_sdiff.2 ⟨h2, h4⟩))
    · exact fun h2 => ⟨hYW h2, fun e => hvY (e ▸ h2)⟩
  have hH : Conn G (W.erase x) := conn_of_connected he.2.1 (by ext u; simp [and_comm])
  have hcontact : ∃ j ∈ Y.erase x, G.Adj v j := by
    obtain ⟨j, hj, hjx⟩ : ∃ j ∈ Y.erase x, True := by
      obtain ⟨a, ha, b, hb, hab, hxa, hxb⟩ := hd
      by_cases hav : a = v
      · exact ⟨b, Finset.mem_erase.2 ⟨hxb.ne', hcl x hxY b hb (fun e => hab (hav.trans e.symm)) hxb⟩,
          trivial⟩
      · exact ⟨a, Finset.mem_erase.2 ⟨hxa.ne', hcl x hxY a ha hav hxa⟩, trivial⟩
    have hj' := Finset.mem_erase.1 hj
    obtain ⟨p, hp, q, hq, k1, k2, k3⟩ := hH.exists_adj (· ∈ Y)
      (Finset.mem_erase.2 ⟨hj'.1, hYW hj'.2⟩) hj'.2 (Finset.mem_erase.2 ⟨hvx, hvW⟩) hvY
    have hqv : q = v := by
      by_contra hne
      exact k2 (hcl p k1 q (Finset.mem_erase.1 hq).2 hne k3)
    exact ⟨p, Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hp).1, k1⟩, hqv ▸ k3.symm⟩
  refine ⟨h.ih, hmem, Finset.notMem_erase _ _, fun hx => (Finset.mem_sdiff.1 hx).2 hxY, hvB,
    fun u hu hu' => (Finset.mem_sdiff.1 hu').2 (Finset.mem_erase.1 hu).2, ?_, ?_, hcard, hH,
    fun b hb hbv y hy => hcross b hb hbv y ?_, hcontact, fun hnvx => ?_⟩
  · have h1 := Finset.card_erase_of_mem hxY
    have h2 := Finset.card_sdiff_add_card_eq_card hYW
    have h3 := Finset.card_pos.2 ⟨x, hxY⟩
    omega
  · refine conn_of_comps hvB fun C hC => ?_
    by_contra hvC
    obtain ⟨c, hc⟩ := hC.conn.1
    have hCW : IsComp G W C := ⟨fun u hu => (Finset.mem_sdiff.1 (hC.sub hu)).1, hC.conn,
      fun a ha b hb hab => by
        have ha' := hC.sub ha
        have hav : a ≠ v := fun e => hvC (e ▸ ha)
        by_cases hbY : b ∈ Y
        · exact absurd hab (hcross a ha' hav b hbY)
        · exact hC.closed a ha b (Finset.mem_sdiff.2 ⟨hb, hbY⟩) hab⟩
    have : x ∈ C := by rw [hCW.eq_of_conn hW]; exact hxW
    exact (Finset.mem_sdiff.1 (hC.sub this)).2 hxY
  · rcases hy with rfl | hy
    · exact hxY
    · exact (Finset.mem_erase.1 hy).2
  · by_contra hno
    obtain ⟨j, hj, hvj⟩ := hcontact
    obtain ⟨hjx, hjY⟩ := Finset.mem_erase.1 hj
    refine h.bridges ⟨Y, j, v, hYW, hjY, hvW, hvY, hvj.symm,
      Finset.one_lt_card.2 ⟨j, hjY, x, hxY, hjx⟩, hcard, fun a ha b hb hab => ?_⟩
    have hbv : b = v := by
      by_contra hne
      exact hcross b hb hne a ha hab.symm
    subst hbv
    refine ⟨?_, rfl⟩
    by_contra hne
    have hax : a ≠ x := by rintro rfl; exact hnvx hab.symm
    exact hno ⟨a, Finset.mem_erase.2 ⟨hax, ha⟩, j, hj, hne, hab.symm, hvj⟩

namespace CutFacts

variable (F : CutFacts G W x v J B)

include F

theorem hvJ : v ∉ J := fun h => F.disj v h F.hv

theorem hvx : v ≠ x := fun e => F.hxB (e ▸ F.hv)

theorem hxW : x ∈ W := (F.mem x).2 (Or.inl rfl)

theorem hJW {u : V} (h : u ∈ J) : u ∈ W := (F.mem u).2 (Or.inr (Or.inl h))

theorem hBW {u : V} (h : u ∈ B) : u ∈ W := (F.mem u).2 (Or.inr (Or.inr h))

theorem cardJ : 1 ≤ J.card := Finset.card_pos.2 ⟨_, F.contact.choose_spec.1⟩

theorem ne_of {a b : V} (ha : a ∈ J) (hb : b ∈ B) : a ≠ b := fun e => F.disj a ha (e ▸ hb)

theorem ne_x {a : V} (ha : a ∈ J) : a ≠ x := fun e => F.hxJ (e ▸ ha)

/-- The only vertex of `B` with a neighbour in `x + J` is `v`. -/
theorem eq_v {b y : V} (hb : b ∈ B) (hy : y = x ∨ y ∈ J) (h : G.Adj b y) : b = v := by
  by_contra hne; exact F.cross b hb hne y hy h

/-- **Lemma `cutsb:append-J`** in terms of `CutFacts`. -/
theorem append (hleaf : LeafOrderStatement.{u}) (hvx : G.Adj v x)
    (H : HasFlexibleOrderFrom G (insert v J) v) : HasFlexibleOrderFrom G W x := by
  have hcJ := F.cardJ
  have hcard := F.card
  by_cases ht : B.card = 3 ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b
  · obtain ⟨s, t, hT⟩ := exists_isTri F.hv ht
    obtain ⟨r, hr, h1, h2⟩ := H
    have hs : s ∈ B := by rw [hT.eq]; simp
    have ht' : t ∈ B := by rw [hT.eq]; simp
    have hBm : ∀ u, u ∈ B ↔ u = v ∨ u = s ∨ u = t := fun u => by rw [hT.eq]; simp
    have hsv := hT.ya.ne'
    have htv := hT.yb.ne'
    have hst := hT.ab.ne
    have hsx : s ≠ x := fun e => F.hxB (e ▸ hs)
    have htx : t ≠ x := fun e => F.hxB (e ▸ ht')
    have hvx' := F.hvx
    obtain ⟨r', hr'd⟩ : ∃ r' : V → ℤ, r' = fun u => if u = x then 2 * r v - 2 else
        if u = s then 2 * r v - 1 else if u = t then 2 * r v + 1 else 2 * r u := ⟨_, rfl⟩
    have ex : r' x = 2 * r v - 2 := by rw [hr'd]; simp
    have es : r' s = 2 * r v - 1 := by rw [hr'd]; simp [hsx]
    have et : r' t = 2 * r v + 1 := by rw [hr'd]; simp [htx, hst.symm]
    have eT : ∀ u ∈ insert v J, r' u = 2 * r u := fun u hu => by
      have h3 : u ≠ x ∧ u ≠ s ∧ u ≠ t := by
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact ⟨hvx', hsv.symm, htv.symm⟩
        · exact ⟨F.ne_x hu, F.ne_of hu hs, F.ne_of hu ht'⟩
      rw [hr'd]; simp [h3.1, h3.2.1, h3.2.2]
    have val : ∀ u ∈ W, (u = x ∧ r' u = 2 * r v - 2) ∨ (u = s ∧ r' u = 2 * r v - 1) ∨
        (u = t ∧ r' u = 2 * r v + 1) ∨ (u ∈ insert v J ∧ r' u = 2 * r u ∧ r v ≤ r u) := by
      intro u hu
      have key : u ∈ insert v J → r' u = 2 * r u ∧ r v ≤ r u := fun h => ⟨eT u h, h1 u h⟩
      rcases (F.mem u).1 hu with rfl | hu | hu
      · exact Or.inl ⟨rfl, ex⟩
      · exact Or.inr (Or.inr (Or.inr ⟨Finset.mem_insert_of_mem hu, key (Finset.mem_insert_of_mem hu)⟩))
      · rcases (hBm u).1 hu with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨Finset.mem_insert_self _ _, key (Finset.mem_insert_self _ _)⟩))
        · exact Or.inr (Or.inl ⟨rfl, es⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, et⟩))
    have hr' : Set.InjOn r' W := by
      intro a ha b hb e
      rcases val a ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;>
        rcases val b hb with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ <;>
        first
          | exact a1.trans b1.symm
          | (exfalso; omega)
          | exact hr a1 b1 (by omega)
    have hvm : v ∈ insert v J := Finset.mem_insert_self _ _
    have ev := eT v hvm
    let E := OGraph.induce G W r' hr'
    have hsW := F.hBW hs
    have htW := F.hBW ht'
    have hvW := F.hBW F.hv
    have P : PawSetup E x s v t J :=
      { verts := fun y => by
          change y ∈ W ↔ _
          rw [F.mem, hBm]; tauto
        xs := by change r' x < r' s; omega
        sv := by change r' s < r' v; omega
        vt := by change r' v < r' t; omega
        tJ := fun j hj => by
          have h3 := Finset.mem_insert_of_mem (b := v) hj
          have h4 := eT j h3
          have h5 := h1 j h3
          have h6 : r v ≠ r j := fun e => F.hvJ (hr hvm h3 e ▸ hj)
          change r' t < r' j; omega
        axv := ⟨hvx.symm, F.hxW, hvW⟩
        asv := ⟨hT.ya.symm, hsW, hvW⟩
        avt := ⟨hT.yb, hvW, htW⟩
        ast := ⟨hT.ab, hsW, htW⟩
        nxs := fun h => F.cross s hs hsv x (Or.inl rfl) h.1.symm
        nxt := fun h => F.cross t ht' htv x (Or.inl rfl) h.1.symm
        nJ := fun j hj => ⟨fun h => F.cross s hs hsv j (Or.inr hj) h.1,
          fun h => F.cross t ht' htv j (Or.inr hj) h.1⟩ }
    refine ⟨r', hr', fun u hu => ?_, P.isFlexible_paw ?_ ?_⟩
    · rcases val u hu with ⟨-, a2⟩ | ⟨-, a2⟩ | ⟨-, a2⟩ | ⟨-, a2, a3⟩ <;> omega
    · have e := sub_induce (G := G) (r := r') (hr := hr') P.greatest.upper
      rw [e]
      exact (sameOrder_induce fun a ha b hb => by rw [eT a ha, eT b hb]; omega).isFlexible_iff.1 h2
    · obtain ⟨j, hj, hvj⟩ := F.contact
      exact ⟨j, hj, hvj, hvW, F.hJW hj⟩
  · obtain ⟨r, hr, h1, h2⟩ := hleaf V G B x v W.card F.ih (conn_iff.1 F.connB) F.cardB (by omega) ht
      F.hxB F.hv hvx.symm fun a ha h => F.eq_v ha (Or.inl rfl) h.symm
    have h3 := OrderTo.append (h := v) (R := J) ⟨r, hr, h1, fun w hw q hq hwq => by
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact h1 v (Finset.mem_insert_of_mem F.hv)
        · rw [F.eq_v hw (Or.inr hq) hwq], h2⟩ (by
          rw [Finset.disjoint_left]
          intro u hu hu'
          rcases Finset.mem_insert.1 hu with rfl | hu
          · exact F.hxJ hu'
          · exact F.disj u hu' hu) (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem F.hv) H
    have e : insert x B ∪ J = W := by
      ext u; rw [F.mem]; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rwa [e] at h3

/-- **Lemma `cutsb:prefix`** in terms of `CutFacts`. -/
theorem firstSegment (hleaf : LeafOrderStatement.{u}) (htl : TriangleLeafStatement)
    (hnvx : ¬ G.Adj v x) {y : V} (hy : y ∈ J) (hyx : G.Adj y x) (hyv : G.Adj y v) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r (insert x (insert y B) : Finset V)),
      IsFlexible (OGraph.induce G (insert x (insert y B)) r hr) ∧ r x < r y ∧
        ∀ b ∈ B, r y < r b := by
  have hcJ := F.cardJ
  have hcard := F.card
  have hyB := F.disj y hy
  -- the side `x, y` with the leaf `v`
  obtain ⟨p1, p2, p3, p4⟩ := path_three hyx.symm hyv (fun h => hnvx h.symm) F.hvx.symm
  obtain ⟨g, hg, g1, g2, g3⟩ := exists_flexible_order_small (conn_iff.1 p1) (Or.inl p2)
    (by simp) (by simp) F.hvx.symm p3 p4
  have e3 : ({x, y, v} : Finset V) = insert v {x, y} := by
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨hg', g3'⟩ := isFlexible_congr e3 g3
  have g4 : ∀ d ∈ ({x, y} : Finset V), g d < g v := fun d hd => by
    refine lt_of_le_of_ne (g2 d (by rw [e3]; exact Finset.mem_insert_of_mem hd)) fun e => ?_
    have h1 := hg' (Finset.mem_insert_of_mem hd) (Finset.mem_insert_self _ _) e
    subst h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    exact hd.elim F.hvx hyv.ne'
  have g5 : g x < g y := lt_of_le_of_ne (g1 y (by simp)) fun e => hyx.ne'
    (hg (by simp) (by simp) e)
  -- the side `B` with the leaf `y`
  have hf : ∃ (f : V → ℤ) (hf : Set.InjOn f (insert y B : Finset V)),
      (∀ b ∈ insert y B, f y ≤ f b) ∧
        Branch.LeafFlexible (OGraph.induce G (insert y B) f hf) y := by
    by_cases ht : B.card = 3 ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b
    · obtain ⟨s, t, hT⟩ := exists_isTri F.hv ht
      have hs : s ∈ B := by rw [hT.eq]; simp
      have ht' : t ∈ B := by rw [hT.eq]; simp
      have hys : y ≠ s := F.ne_of hy hs
      have hyt : y ≠ t := F.ne_of hy ht'
      have hφ : Function.Injective (![y, v, s, t] : Fin 4 → V) :=
        injective_four hyv.ne hys hyt hT.ya.ne hT.yb.ne hT.ab.ne
      have hS : ∀ u, u ∈ insert y B ↔ ∃ i, (![y, v, s, t] : Fin 4 → V) i = u := fun u => by
        rw [hT.eq]; simp [Fin.exists_fin_succ, eq_comm (a := u)]
      obtain ⟨f, hf, hf'⟩ := exists_rank_fin hφ fun u hu => (hS u).1 hu
      have hyn : ¬ G.Adj y s := fun h => hT.ya.ne' (F.eq_v hs (Or.inr hy) h.symm)
      have hyn' : ¬ G.Adj y t := fun h => hT.yb.ne' (F.eq_v ht' (Or.inr hy) h.symm)
      have hyns : ¬ G.Adj s y := fun h => hyn h.symm
      have hynt : ¬ G.Adj t y := fun h => hyn' h.symm
      refine ⟨f, hf, fun b hb => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := (hS b).1 hb
        have h0 := hf' 0
        rw [hf' i]
        change f y = _ at h0
        rw [h0]; simp
      · refine (Branch.leafFlexible_of_triangleLeaf (K := OGraph.induce G (insert y B) f hf)
          (z := y) (c := v) (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem F.hv) hyv.ne'
          (orderUpTo_of_inj (D := OGraph.induce G (insert y B) f hf) hφ hS (fun i j => ?_)
            (fun i j hij => ?_) htl)).1
        · have hm : ∀ i, (![y, v, s, t] : Fin 4 → V) i ∈ insert y B := fun i => (hS _).2 ⟨i, rfl⟩
          refine (and_iff_left ⟨hm i, hm j⟩ : _ ↔ G.Adj _ _).trans ?_
          unfold triangleLeafFour
          fin_cases i <;> fin_cases j <;>
            simp [hyv, hyv.symm, hT.ya, hT.ya.symm, hT.yb, hT.yb.symm, hT.ab, hT.ab.symm, hyn, hyn',
              hyns, hynt]
        · change f _ < f _
          rw [hf' i, hf' j]; exact_mod_cast hij
    · obtain ⟨f, hf, f1, f2⟩ := hleaf V G B y v W.card F.ih (conn_iff.1 F.connB) F.cardB (by omega) ht
        hyB F.hv hyv fun a ha h => F.eq_v ha (Or.inr hy) h.symm
      exact ⟨f, hf, f1, Or.inl f2⟩
  obtain ⟨f, hf, f1, f2⟩ := hf
  have f3 : ∀ b ∈ B, f y < f b := fun b hb =>
    lt_of_le_of_ne (f1 b (Finset.mem_insert_of_mem hb)) fun e => hyB
      (hf (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hb) e ▸ hb)
  obtain ⟨r, hr, r1, -, r2, -, r3⟩ := Branch.exists_order_bridge (Γ := G) (B := B) (D := {x, y})
    (u := y) (v := v) (fun b hb hb' => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
      rcases hb' with rfl | rfl
      · exact F.hxB hb
      · exact hyB hb) (by simp) F.hv (fun b hb d hd => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      constructor
      · intro h
        have hbv := F.eq_v hb (hd.imp_right fun e => e ▸ hy) h
        subst hbv
        refine ⟨rfl, hd.resolve_left ?_⟩
        rintro rfl; exact hnvx h
      · rintro ⟨rfl, rfl⟩; exact hyv.symm) hf hg' (Or.inl g4) (Or.inr ⟨f2, g3'⟩)
  have e : B ∪ {x, y} = insert x (insert y B) := by
    ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨hr', r1'⟩ := isFlexible_congr e r1
  refine ⟨r, hr', r1', (r3 (Or.inl ⟨f3 v F.hv, g4⟩) x (by simp) y (by simp)).2 g5, fun b hb => ?_⟩
  have h1 := (r2 b hb y (by simp)).not.2 (f3 b hb).not_gt
  refine lt_of_le_of_ne (not_lt.1 h1) fun e' => hyB ?_
  have := hr' (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb)) e'
  exact this ▸ hb

end CutFacts

/-- **Lemma `cutsb:append-J`** of the paper. -/
theorem cutAppend (hleaf : LeafOrderStatement.{u}) : CutAppendStatement.{u} :=
  fun _ _ _ _ _ _ _ hs he hd hc hY hx hvx H => (CutFacts.of hs he hd hc hY hx).append hleaf hvx H

/-- **Lemma `cutsb:prefix`** of the paper. -/
theorem cutPrefix (hleaf : LeafOrderStatement.{u}) (htl : TriangleLeafStatement) :
    CutPrefixStatement.{u} :=
  fun _ _ _ _ _ _ _ _ hs he hd hc hY hx hvx hy hyx h1 h2 =>
    (CutFacts.of hs he hd hc hY hx).firstSegment hleaf htl hvx (Finset.mem_erase.2 ⟨hyx, hy⟩) h1 h2

end Eppdc.Long
