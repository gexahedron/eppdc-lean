module

public import Eppdc.Relay.Setting

/-!
# Proposition `cuts:disconnected`: the steps before the last one

* `Setting.large_x`, `Setting.large_v`: large pieces with a non-neighbour of `x` or of `v`.
* `Setting.small_cut`: a cut vertex of `H` in a small piece.
* `Setting.outside`: a neighbour of `x` with a neighbour outside `N(x)`.
* `Setting.absent`: the edge `vx` is absent.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Eppdc.Relay

open Eppdc SimpleGraph PerfMatching Joining Branch TwoConn Pair

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {v x y z a : V} {W J Z C C' D K S : Finset V}

/-- The alternatives (I) and (II) of the paper for a piece. -/
def PieceType (G : SimpleGraph V) (W : Finset V) (x v : V) (C : Finset V) : Prop :=
  (∀ y ∈ C, Conn G ((W.erase x).erase y)) ∨
    ∃ a b c, IsTri G C a b c ∧ G.Adj v a ∧ ¬ G.Adj v b ∧ ¬ G.Adj v c ∧ G.Adj x b ∧ G.Adj x c

namespace Setting

variable (H : Setting G W J Z x v)
include H

theorem card_sdiff (hC : C ⊆ W.erase x) : (W.erase x \ C).card + C.card + 1 = W.card := by
  have h1 := Finset.card_sdiff_add_card_eq_card hC
  have h2 := Finset.card_erase_add_one H.hx
  omega

theorem pieceH (hC : IsComp G J C) : C ⊆ W.erase x := fun _ hu => H.JH (hC.sub hu)

/-- **Large pieces with a non-neighbour of `x`.** -/
theorem large_x (hD : IsComp G J D) (h4 : 4 ≤ D.card) (hn : ∃ w ∈ D, ¬ G.Adj x w) :
    HasFlexibleOrderFrom G W x := by
  obtain ⟨w, hw, hxw⟩ := hn
  obtain ⟨d, hd, hxd⟩ := H.contact_x hD
  obtain ⟨c, hc, hvc⟩ := H.contact_v hD
  obtain ⟨z, hz⟩ := H.hZ
  obtain ⟨C', hC', hdis⟩ := H.other hD
  obtain ⟨j, hj⟩ := hC'.conn.1
  have hcD : (insert x D).card = D.card + 1 := Finset.card_insert_of_notMem (H.xC hD)
  have hcK := H.card_sdiff (H.pieceH hD)
  have hvK : v ∈ W.erase x \ D := Finset.mem_sdiff.2 ⟨H.vH, H.vC hD⟩
  have hzK : z ∈ W.erase x \ D := Finset.mem_sdiff.2 ⟨H.ZH hz, fun h => H.JZ z (hD.sub h) hz⟩
  have hjK : j ∈ W.erase x \ D := Finset.mem_sdiff.2 ⟨H.JH (hC'.sub hj), hdis j hj⟩
  have hK2 : 1 < (W.erase x \ D).card :=
    Finset.one_lt_card.2 ⟨v, hvK, z, hzK, fun e => H.vZ (e ▸ hz)⟩
  have h1 : HasFlexibleOrderFrom G (insert x D) x :=
    hasOrder_of_rootBelow H.ih (hD.conn.insert hd hxd) (by omega) (by omega)
      (Finset.mem_insert_self _ _) (by rw [Finset.erase_insert (H.xC hD)]; exact hD.conn)
      ⟨w, Finset.mem_insert_of_mem hw, fun e => H.xC hD (e ▸ hw), hxw⟩
  have h2 := append_of_forall (R := W.erase x \ D) h1 (by
      rw [Finset.disjoint_left]
      intro u hu hu'
      rcases Finset.mem_insert.1 hu with e | hu
      · exact (Finset.mem_erase.1 (Finset.mem_sdiff.1 hu').1).1 e
      · exact (Finset.mem_sdiff.1 hu').2 hu) (Finset.mem_insert_self _ _)
    ⟨c, Finset.mem_insert_of_mem hc, fun e => H.xC hD (e ▸ hc), v, hvK, hvc.symm⟩ (by
      rintro h hh hhx ⟨q, hq, hhq⟩
      have hhD := (Finset.mem_insert.1 hh).resolve_left hhx
      have hleaf : ∀ u ∈ W.erase x \ D, G.Adj h u → u = v := fun u hu hu' =>
        (H.closedH hD hhD (Finset.mem_sdiff.1 hu).1 hu').resolve_right (Finset.mem_sdiff.1 hu).2
      exact leaf_order H.ih (H.conn_sdiff hD) hK2 (by omega) (not_isTri hjK hzK
        (fun e => H.JZ j (hC'.sub hj) (e ▸ hz)) (H.nJZ j (hC'.sub hj) z hz))
        (fun h' => (Finset.mem_sdiff.1 h').2 hhD) hvK (hleaf q hq hhq ▸ hhq) hleaf)
  have e : insert x D ∪ (W.erase x \ D) = W := by
    ext u
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ((e | h) | h)
      · exact e ▸ H.hx
      · exact Finset.mem_of_mem_erase (H.pieceH hD h)
      · exact h.1.2
    · intro hu; tauto
  rwa [e] at h2

/-- The path `x, j, v, z`. -/
theorem path_order (hvx : ¬ G.Adj v x) {j : V} (hj : j ∈ J) (hxj : G.Adj x j) (hvj : G.Adj v j)
    (hz : z ∈ Z) (hvz : G.Adj v z) (hS : S = {x, j, v, z}) : HasFlexibleOrderFrom G S x := by
  have hxz : x ≠ z := fun e => H.xZ (e ▸ hz)
  obtain ⟨h1, h2, h3, h4⟩ := path_four hxj hvj.symm hvz (fun h => hvx h.symm) (H.nxZ z hz)
    (H.nJZ j hj z hz) H.xv hxz fun e => H.JZ j hj (e ▸ hz)
  rw [hS]
  exact hasFlexibleOrderFrom_small h1 (Or.inr h2) (by simp) (by simp) hxz h3 h4

/-- **Large pieces with a non-neighbour of `v`.** -/
theorem large_v (hglue : CutGlueStatement.{u}) (hD : IsComp G J D) (h4 : 4 ≤ D.card)
    (hn : ∃ w ∈ D, ¬ G.Adj v w) : HasFlexibleOrderFrom G W x := by
  obtain ⟨w, hw, hvw⟩ := hn
  obtain ⟨c, hc, hvc⟩ := H.contact_v hD
  obtain ⟨z, hz, hvz⟩ := H.contact_Z
  obtain ⟨C', hC', hdis⟩ := H.other hD
  obtain ⟨j, hj, hxj⟩ := H.contact_x hC'
  have hcD : (insert v D).card = D.card + 1 := Finset.card_insert_of_notMem (H.vC hD)
  have hcK := H.card_sdiff (H.pieceH hD)
  have hvK : v ∈ W.erase x \ D := Finset.mem_sdiff.2 ⟨H.vH, H.vC hD⟩
  have hzK : z ∈ W.erase x \ D := Finset.mem_sdiff.2 ⟨H.ZH hz, fun h => H.JZ z (hD.sub h) hz⟩
  have hjK : j ∈ W.erase x \ D := Finset.mem_sdiff.2 ⟨H.JH (hC'.sub hj), hdis j hj⟩
  have nvz : v ≠ z := fun e => H.vZ (e ▸ hz)
  have nvj : v ≠ j := fun e => H.vJ (e ▸ hC'.sub hj)
  have njz : j ≠ z := fun e => H.JZ j (hC'.sub hj) (e ▸ hz)
  have hsub3 : ({v, j, z} : Finset V) ⊆ W.erase x \ D := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with e | e | e <;> rw [e] <;> assumption
  have hc3 : ({v, j, z} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨v, j, z, nvj, nvz, njz, rfl⟩
  have hK3 := Finset.card_le_card hsub3
  have h1 : HasFlexibleOrderFrom G (insert v D) v :=
    hasOrder_of_rootBelow H.ih (hD.conn.insert hc hvc) (by omega) (by omega)
      (Finset.mem_insert_self _ _) (by rw [Finset.erase_insert (H.vC hD)]; exact hD.conn)
      ⟨w, Finset.mem_insert_of_mem hw, fun e => H.vC hD (e ▸ hw), hvw⟩
  have hxK : x ∉ W.erase x \ D := fun h => (Finset.mem_erase.1 (Finset.mem_sdiff.1 h).1).1 rfl
  -- it is enough to have an order of `G - D`
  suffices h2 : HasFlexibleOrderFrom G (insert x (W.erase x \ D)) x ∨ HasDbl G v x (insert x J) by
    rcases h2 with h2 | h2
    swap
    · exact H.glue hglue h2
    have h3 := append_of_forall (R := D) h2 (by
        rw [Finset.disjoint_left]
        intro u hu hu'
        rcases Finset.mem_insert.1 hu with e | hu
        · exact H.xC hD (e ▸ hu')
        · exact (Finset.mem_sdiff.1 hu).2 hu') (Finset.mem_insert_self _ _)
      ⟨v, Finset.mem_insert_of_mem hvK, H.xv.symm, c, hc, hvc⟩ (by
        rintro h hh hhx ⟨q, hq, hhq⟩
        obtain ⟨hh1, hh2⟩ := Finset.mem_sdiff.1 ((Finset.mem_insert.1 hh).resolve_left hhx)
        have e : h = v := (H.closedH hD hq hh1 hhq.symm).resolve_right hh2
        rw [e]; exact h1)
    have e : insert x (W.erase x \ D) ∪ D = W := by
      ext u
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ((e | h) | h)
        · exact e ▸ H.hx
        · exact h.1.2
        · exact Finset.mem_of_mem_erase (H.pieceH hD h)
      · intro hu; tauto
    rwa [e] at h3
  have hcK' : (insert x (W.erase x \ D)).card = (W.erase x \ D).card + 1 :=
    Finset.card_insert_of_notMem hxK
  by_cases h5 : 4 ≤ (W.erase x \ D).card
  · left
    exact hasOrder_of_rootBelow H.ih ((H.conn_sdiff hD).insert hjK hxj) (by omega) (by omega)
      (Finset.mem_insert_self _ _) (by rw [Finset.erase_insert hxK]; exact H.conn_sdiff hD)
      ⟨z, Finset.mem_insert_of_mem hzK, fun e => H.xZ (e ▸ hz), H.nxZ z hz⟩
  have hKe : ({v, j, z} : Finset V) = W.erase x \ D := Finset.eq_of_subset_of_card_le hsub3 (by omega)
  have hC'e : ∀ u ∈ C', u = j := by
    intro u hu
    have : u ∈ ({v, j, z} : Finset V) := by
      rw [hKe]; exact Finset.mem_sdiff.2 ⟨H.JH (hC'.sub hu), hdis u hu⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e | e
    · exact absurd (hC'.sub hu) (e ▸ H.vJ)
    · exact e
    · exact absurd hz (e ▸ H.JZ u (hC'.sub hu))
  have hvj : G.Adj v j := by
    obtain ⟨u, hu, h⟩ := H.contact_v hC'
    rwa [hC'e u hu] at h
  by_cases hvx : G.Adj v x
  · right
    have hrel : HasRelay G v x D := hasRelay_of_from h1 (H.vC hD) (by
      rw [Finset.mem_insert]; exact fun h => h.elim H.xv (H.xC hD)) (H.contact_x hD)
    have h6 := hrel.dbl_top hvj hvx hxj.symm (H.vC hD) (hdis j hj) (H.xC hD)
      fun y hy h => H.disj hD hC' hdis hy hj h.symm
    have e : insert j (insert x D) = insert x J := by
      ext u
      simp only [Finset.mem_insert]
      constructor
      · rintro (e | e | h)
        · exact Or.inr (e ▸ hC'.sub hj)
        · exact Or.inl e
        · exact Or.inr (hD.sub h)
      · rintro (e | h)
        · exact Or.inr (Or.inl e)
        · by_cases huD : u ∈ D
          · exact Or.inr (Or.inr huD)
          · have : u ∈ ({v, j, z} : Finset V) := by rw [hKe]; exact Finset.mem_sdiff.2 ⟨H.JH h, huD⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with e | e | e
            · exact absurd h (e ▸ H.vJ)
            · exact Or.inl e
            · exact absurd hz (e ▸ H.JZ u h)
    rwa [e] at h6
  · left
    refine H.path_order hvx (hC'.sub hj) hxj hvj hz hvz ?_
    rw [← hKe]
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

omit H in
/-- The triangle clause of `lem:glue`, applied to a triangle `a, b, c` in which only `a` has further
neighbours. -/
theorem glue_triangle (hstar : TwoPartStar.{u}) {b c : V} (hK : IsTri G K a b c)
    (hD : HasFlexibleOrderFrom G D x) (hd : ∀ u ∈ K, u ∉ D) (hxD : x ∈ D)
    (hadj : ∀ u ∈ K, ∀ w ∈ D, G.Adj u w → u = a) {d d' : V} (h1 : d ∈ D) (h2 : d' ∈ D) (h3 : d ≠ d')
    (h4 : G.Adj a d) (h5 : G.Adj a d') : HasFlexibleOrderFrom G (K ∪ D) x := by
  obtain ⟨r₂, i₂, m₂, hf⟩ := HasFlexibleOrderFrom.exists_greatest hD
  have ya := hK.ya
  have yb := hK.yb
  have ab := hK.ab
  obtain ⟨r₁, k1, k2, k3⟩ : ∃ r : V → ℤ, r b = 0 ∧ r c = 1 ∧ r a = 2 :=
    ⟨fun y => if y = b then 0 else if y = c then 1 else 2, by simp, by simp [ab.ne'],
      by simp [ya.ne, yb.ne]⟩
  have hKe : K = {b, c, a} := by
    rw [hK.eq]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have i₁ : Set.InjOn r₁ K := by
    intro y hy z hz e
    rw [hKe] at hy hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hz
    rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> first | rfl | omega
  obtain ⟨r, hr, e1, e2, hlt⟩ := exists_rank_union i₁ i₂ hd
  have ma : a ∈ K := by rw [hKe]; simp
  have mb : b ∈ K := by rw [hKe]; simp
  have mc : c ∈ K := by rw [hKe]; simp
  have u1 : ∀ {u}, u ∈ K → u ∈ K ∪ D := fun h => Finset.mem_union_left _ h
  have u2 : ∀ {u}, u ∈ D → u ∈ K ∪ D := fun h => Finset.mem_union_right _ h
  refine hasFlexibleOrderFrom_of_greatest (hr := hr) (fun u hu => ?_) ?_
  · rcases Finset.mem_union.1 hu with hu | hu
    · exact (hlt u hu x hxD).le
    · exact not_lt.1 fun h => absurd (m₂ u hu) (not_le.2 ((e2 x hxD u hu).2 h))
  · have HG : IsGlueOrder (OGraph.induce G (K ∪ D) r hr) a {b, c, a} D := by
      rw [← hKe]
      exact ⟨⟨fun u => Finset.mem_union, hd, ma, fun u hu w hw h => hadj u hu w hw h.1⟩, hlt⟩
    exact isFlexible_glue_triangle hstar HG ⟨ya, u1 ma, u1 mb⟩ ⟨yb, u1 ma, u1 mc⟩ ⟨ab, u1 mb, u1 mc⟩
      ((e1 b mb c mc).1 (by omega)) ((e1 c mc a ma).1 (by omega))
      (Or.inl ⟨isFlexible_sub_of_lt hf e2 _, d, h1, d', h2, h3, ⟨h4, u1 ma, u2 h1⟩, h5, u1 ma, u2 h2⟩)

/-- The case of the third step in which `x` is adjacent to exactly one of the two vertices `b, c`. -/
theorem triangle_one {b c : V} (hC : IsComp G J C) (hT : IsTri G C a b c) (hvb : ¬ G.Adj v b)
    (hvc : ¬ G.Adj v c) (hxb : G.Adj x b) (hxc : ¬ G.Adj x c) : HasFlexibleOrderFrom G W x := by
  have ma : a ∈ C := by rw [hT.eq]; simp
  have mb : b ∈ C := by rw [hT.eq]; simp
  have mc : c ∈ C := by rw [hT.eq]; simp
  have ya := hT.ya
  have yb := hT.yb
  have ab := hT.ab
  have hb : ∀ w ∈ W.erase x, w = v ∨ w = a ∨ w = b ∨ w = c ∨ w ∉ C := by
    intro w _
    by_cases h : w ∈ C
    · rw [hT.eq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; tauto
    · tauto
  have nb : ∀ {u : V}, u ∈ C → ¬ G.Adj v u → ∀ w ∈ W.erase x, G.Adj u w → w = a ∨ w = b ∨ w = c := by
    intro u hu hvu w hw h
    rcases H.closedH hC hu hw h with e | e
    · exact absurd (e ▸ h.symm) hvu
    · rcases hb w hw with e' | e' | e' | e' | e'
      · exact absurd e (e' ▸ H.vC hC)
      · exact Or.inl e'
      · exact Or.inr (Or.inl e')
      · exact Or.inr (Or.inr e')
      · exact absurd e e'
  have cxe : c ≠ x := fun e => H.xC hC (e ▸ mc)
  have h1 : Conn G ((W.erase x).erase b) := H.hH.erase (c := a) (H.JH (hC.sub ma)) ya.ne
    fun w hw h => by
      rcases nb mb hvb w hw h with e | e | e
      · exact Or.inl e
      · exact absurd e h.ne'
      · exact Or.inr (e ▸ yb.symm)
  have h2 : Conn G (((W.erase x).erase b).erase c) :=
    h1.erase (c := a) (Finset.mem_erase.2 ⟨ya.ne, H.JH (hC.sub ma)⟩) yb.ne fun w hw h => by
      rcases nb mc hvc w (Finset.mem_of_mem_erase hw) h with e | e | e
      · exact Or.inl e
      · exact absurd e (Finset.mem_erase.1 hw).1
      · exact absurd e h.ne'
  exact append_pair_low H.ih H.h7 H.hx (Finset.mem_of_mem_erase (H.JH (hC.sub mb)))
    (Finset.mem_of_mem_erase (H.JH (hC.sub mc))) cxe hxb ab hxc h1 h2
    ⟨v, H.vH, fun e => H.vC hC (e ▸ mb), fun e => H.vC hC (e ▸ mc), fun h => hvc h.symm⟩

/-- **A cut vertex of `H` in a small piece.** -/
theorem small_cut (hglue : CutGlueStatement.{u}) (htl : TriangleLeafStatement)
    (hstar : TwoPartStar.{u}) (hC : IsComp G J C) (h3 : C.card ≤ 3) (haC : a ∈ C)
    (hcut : ¬ Conn G ((W.erase x).erase a)) :
    HasFlexibleOrderFrom G W x ∨ PieceType G W x v C := by
  have haH := H.JH (hC.sub haC)
  have hva : v ≠ a := fun e => H.vC hC (e ▸ haC)
  have hvHa : v ∈ (W.erase x).erase a := Finset.mem_erase.2 ⟨hva, H.vH⟩
  obtain ⟨X, hX, hvX⟩ := exists_comp_mem (G := G) hvHa
  obtain ⟨haK, hK, hK2, hKX, hedge⟩ := split_facts H.hH haH hcut hX
  have hXH : X ⊆ W.erase x := fun u hu => Finset.mem_of_mem_erase (hX.sub hu)
  obtain ⟨z, hz, hvz⟩ := H.contact_Z
  obtain ⟨C', hC', hdis⟩ := H.other hC
  obtain ⟨j, hj, hxj⟩ := H.contact_x hC'
  have hJa : ∀ u ∈ Z, u ≠ a := fun u hu e => H.JZ a (hC.sub haC) (e ▸ hu)
  have hZX : ∀ u ∈ Z, u ∈ X := fun u hu => hX.subset (Finset.insert_subset hvHa fun w hw =>
    Finset.mem_erase.2 ⟨hJa w hw, H.ZH hw⟩) H.conn_Z (Finset.mem_insert_self _ _) hvX
    (Finset.mem_insert_of_mem hu)
  have hBX : ∀ B, IsComp G J B → (∀ u ∈ B, u ∉ C) → ∀ u ∈ B, u ∈ X := fun B hB hd u hu =>
    hX.subset (Finset.insert_subset hvHa fun w hw =>
      Finset.mem_erase.2 ⟨fun e => hd w hw (e ▸ haC), H.JH (hB.sub hw)⟩) (H.conn_piece hB)
      (Finset.mem_insert_self _ _) hvX (Finset.mem_insert_of_mem hu)
  have hKC : W.erase x \ X ⊆ C := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.1 hu
    rcases H.memH.1 hu1 with e | e | e
    · exact absurd hvX (e ▸ hu2)
    · obtain ⟨B, hB, huB⟩ := exists_comp_mem (G := G) e
      by_contra huC
      exact hu2 (hBX B hB (fun w hw hw' => huC (hC.eq_of_mem hB hw' hw ▸ huB)) u huB)
    · exact absurd (hZX u e) hu2
  have hKC' := Finset.card_le_card hKC
  have hzX := hZX z hz
  have hjX := hBX C' hC' hdis j hj
  have nvz : v ≠ z := fun e => H.vZ (e ▸ hz)
  have nvj : v ≠ j := fun e => H.vJ (e ▸ hC'.sub hj)
  have njz : j ≠ z := fun e => H.JZ j (hC'.sub hj) (e ▸ hz)
  have hsub3 : ({v, j, z} : Finset V) ⊆ X := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with e | e | e <;> rw [e] <;> assumption
  have hc3 : ({v, j, z} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨v, j, z, nvj, nvz, njz, rfl⟩
  have hX3 := Finset.card_le_card hsub3
  have hcH := Finset.card_erase_add_one H.hx
  have h7 := H.h7
  have hxX : x ∉ X := fun h => (Finset.mem_erase.1 (hXH h)).1 rfl
  have hcX : (insert x X).card = X.card + 1 := Finset.card_insert_of_notMem hxX
  -- the contacts of `v` in `C`
  have hcon : ∀ u ∈ C, u ∈ W.erase x \ X → G.Adj v u → u = a := fun u _ hu h =>
    hedge u hu v hvX h.symm
  -- either the proof is complete, or the graph on `x + X` has an order
  have hbase : HasFlexibleOrderFrom G W x ∨ HasFlexibleOrderFrom G (insert x X) x := by
    by_cases h4 : 4 ≤ X.card
    · right
      exact hasOrder_of_rootBelow H.ih (hX.conn.insert hjX hxj) (by omega) (by omega)
        (Finset.mem_insert_self _ _) (by rw [Finset.erase_insert hxX]; exact hX.conn)
        ⟨z, Finset.mem_insert_of_mem hzX, fun e => H.xZ (e ▸ hz), H.nxZ z hz⟩
    have hXe : ({v, j, z} : Finset V) = X := Finset.eq_of_subset_of_card_le hsub3 (by omega)
    have hKe : W.erase x \ X = C := Finset.eq_of_subset_of_card_le hKC (by omega)
    have hC3 : C.card = 3 := by rw [← hKe]; omega
    have hC'e : ∀ u ∈ C', u = j := by
      intro u hu
      have : u ∈ ({v, j, z} : Finset V) := by rw [hXe]; exact hBX C' hC' hdis u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e | e
      · exact absurd (hC'.sub hu) (e ▸ H.vJ)
      · exact e
      · exact absurd hz (e ▸ H.JZ u (hC'.sub hu))
    have hvj : G.Adj v j := by
      obtain ⟨u, hu, h⟩ := H.contact_v hC'
      rwa [hC'e u hu] at h
    by_cases hvx : G.Adj v x
    swap
    · right
      refine H.path_order hvx (hC'.sub hj) hxj hvj hz hvz ?_
      rw [← hXe]
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    left
    have hxvC : x ∉ insert v C := by
      rw [Finset.mem_insert]; exact fun h => h.elim H.xv (H.xC hC)
    obtain ⟨t, ht, hvt⟩ := H.contact_v hC
    have hta : t = a := hcon t ht (hKe ▸ ht) hvt
    have hrel : HasRelay G v x C := by
      by_cases hT : ∃ b c, IsTri G C a b c
      · obtain ⟨b, c, hT⟩ := hT
        have mb : b ∈ C := by rw [hT.eq]; simp
        have mc : c ∈ C := by rw [hT.eq]; simp
        have hxc := H.contact_x hC
        have hvC := H.vC hC
        rw [hT.eq] at hxvC hxc ⊢
        exact hasRelay_triangle htl hT.ya hT.yb hT.ab (hta ▸ hvt)
          (fun h => hT.ya.ne' (hcon b mb (hKe ▸ mb) h)) (fun h => hT.yb.ne' (hcon c mc (hKe ▸ mc) h))
          (fun e => hvC (e ▸ mb)) (fun e => hvC (e ▸ mc)) hxvC hxc
      · obtain ⟨p, hp, q, hq, hpq, hn⟩ : ∃ p ∈ C, ∃ q ∈ C, p ≠ q ∧ ¬ G.Adj p q := by
          by_contra hall
          push Not at hall
          obtain ⟨b, hb, c, hc, hbc, hab, hac⟩ : ∃ b ∈ C, ∃ c ∈ C, b ≠ c ∧ a ≠ b ∧ a ≠ c := by
            have h2 : (C.erase a).card = 2 := by rw [Finset.card_erase_of_mem haC, hC3]
            obtain ⟨b, c, hbc, he⟩ := Finset.card_eq_two.1 h2
            have hb : b ∈ C.erase a := by rw [he]; simp
            have hc : c ∈ C.erase a := by rw [he]; simp
            exact ⟨b, Finset.mem_of_mem_erase hb, c, Finset.mem_of_mem_erase hc, hbc,
              (Finset.mem_erase.1 hb).1.symm, (Finset.mem_erase.1 hc).1.symm⟩
          refine hT ⟨b, c, (Finset.eq_of_subset_of_card_le ?_ ?_).symm, hall a haC b hb hab,
            hall a haC c hc hac, hall b hb c hc hbc⟩
          · intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with e | e | e <;> rw [e] <;> assumption
          · rw [hC3, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
        obtain ⟨m, -, -, -, -, -, -, l1, l2⟩ := conn_three hC.conn hC3 hp hq hpq hn
        obtain ⟨r, hr, -, -, hf⟩ := exists_flexible_order_small (conn_iff.1 hC.conn) (Or.inl hC3)
          hp hq hpq l1 l2
        exact hasRelay_of_flexible hf (H.vC hC) hxvC (H.contact_v hC) (H.contact_x hC)
    have h6 := hrel.dbl_top hvj hvx hxj.symm (H.vC hC) (hdis j hj) (H.xC hC)
      fun y hy h => H.disj hC hC' hdis hy hj h.symm
    have e : insert j (insert x C) = insert x J := by
      ext u
      simp only [Finset.mem_insert]
      constructor
      · rintro (e | e | h)
        · exact Or.inr (e ▸ hC'.sub hj)
        · exact Or.inl e
        · exact Or.inr (hC.sub h)
      · rintro (e | h)
        · exact Or.inr (Or.inl e)
        · by_cases huC : u ∈ C
          · exact Or.inr (Or.inr huC)
          · have : u ∈ ({v, j, z} : Finset V) := by
              rw [hXe]
              by_contra h'
              exact huC (hKe ▸ Finset.mem_sdiff.2 ⟨H.JH h, h'⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with e | e | e
            · exact absurd h (e ▸ H.vJ)
            · exact Or.inl e
            · exact absurd hz (e ▸ H.JZ u h)
    rw [e] at h6
    exact H.glue hglue h6
  rcases hbase with h | hbase
  · exact Or.inl h
  have hKdis : ∀ u ∈ W.erase x \ X, u ∉ insert x X := by
    intro u hu h
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hu
    rcases Finset.mem_insert.1 h with e | h
    · exact (Finset.mem_erase.1 h1).1 e
    · exact h2 h
  have hun : (W.erase x \ X) ∪ insert x X = W := by
    ext u
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro (h | e | h)
      · exact h.1.2
      · exact e ▸ H.hx
      · exact Finset.mem_of_mem_erase (hXH h)
    · intro hu; tauto
  by_cases hT : ∃ b c, IsTri G (W.erase x \ X) a b c
  swap
  · left
    obtain ⟨d, hd, had⟩ := hX.exists_adj H.hH haH
    have h2 := append_of_forall (R := W.erase x \ X) hbase
      (Finset.disjoint_right.2 fun u hu h => hKdis u hu h) (Finset.mem_insert_self _ _)
      ⟨d, Finset.mem_insert_of_mem hd, fun e => hxX (e ▸ hd), a, haK, had.symm⟩ (by
        rintro h hh hhx ⟨q, hq, hhq⟩
        have hhX := (Finset.mem_insert.1 hh).resolve_left hhx
        have hleaf : ∀ u ∈ W.erase x \ X, G.Adj h u → u = a := fun u hu hu' =>
          hedge u hu h hhX hu'.symm
        exact leaf_order H.ih hK hK2 (by omega) hT (fun h' => (Finset.mem_sdiff.1 h').2 hhX) haK
          (hleaf q hq hhq ▸ hhq) hleaf)
    rwa [Finset.union_comm, hun] at h2
  obtain ⟨b, c, hT⟩ := hT
  have hKe : W.erase x \ X = C := Finset.eq_of_subset_of_card_le hKC (by rw [hT.card]; exact h3)
  rw [hKe] at hT hKdis hun hedge haK hcon
  have mb : b ∈ C := by rw [hT.eq]; simp
  have mc : c ∈ C := by rw [hT.eq]; simp
  obtain ⟨t, ht, hvt⟩ := H.contact_v hC
  have hta : t = a := hcon t ht ht hvt
  rw [hta] at hvt
  have hvb : ¬ G.Adj v b := fun h => hT.ya.ne' (hcon b mb mb h)
  have hvc : ¬ G.Adj v c := fun h => hT.yb.ne' (hcon c mc mc h)
  by_cases hxb : G.Adj x b <;> by_cases hxc : G.Adj x c
  · exact Or.inr (Or.inr ⟨a, b, c, hT, hvt, hvb, hvc, hxb, hxc⟩)
  · exact Or.inl (H.triangle_one hC hT hvb hvc hxb hxc)
  · exact Or.inl (H.triangle_one hC (b := c) (c := b) hT.symm hvc hvb hxc hxb)
  · left
    have hxa : G.Adj x a := by
      obtain ⟨s, hs, hxs⟩ := H.contact_x hC
      rw [hT.eq] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with e | e | e
      · exact e ▸ hxs
      · exact absurd (e ▸ hxs) hxb
      · exact absurd (e ▸ hxs) hxc
    have h2 := glue_triangle hstar hT hbase hKdis (Finset.mem_insert_self _ _) (fun u hu w hw h => by
      rcases Finset.mem_insert.1 hw with e | hw
      · rw [e] at h
        rw [hT.eq] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with e' | e' | e'
        · exact e'
        · exact absurd (e' ▸ h.symm) hxb
        · exact absurd (e' ▸ h.symm) hxc
      · exact hedge u hu w hw h) (Finset.mem_insert_of_mem hvX) (Finset.mem_insert_self x X) H.xv.symm
      hvt.symm hxa.symm
    rwa [hun] at h2

/-- In case (II) the vertex `b` is no cut vertex of `H`. -/
theorem tri_noncut {b c : V} (hC : IsComp G J C) (hT : IsTri G C a b c) (hvb : ¬ G.Adj v b) :
    Conn G ((W.erase x).erase b) := by
  have ma : a ∈ C := by rw [hT.eq]; simp
  have mb : b ∈ C := by rw [hT.eq]; simp
  refine H.hH.erase (c := a) (H.JH (hC.sub ma)) hT.ya.ne fun w hw h => ?_
  rcases H.closedH hC mb hw h with e | e
  · exact absurd (e ▸ h.symm) hvb
  · rw [hT.eq] at e
    simp only [Finset.mem_insert, Finset.mem_singleton] at e
    rcases e with e | e | e
    · exact Or.inl e
    · exact absurd e h.ne'
    · exact Or.inr (e ▸ hT.yb.symm)

/-- Every piece contains a neighbour of `x` that is no cut vertex of `H`. -/
theorem exists_noncut_nbr (hC : IsComp G J C) (hp : PieceType G W x v C) :
    ∃ z ∈ C, G.Adj x z ∧ Conn G ((W.erase x).erase z) := by
  rcases hp with h | ⟨a, b, c, hT, -, hvb, -, hxb, -⟩
  · obtain ⟨z, hz, hxz⟩ := H.contact_x hC
    exact ⟨z, hz, hxz, h z hz⟩
  · exact ⟨b, by rw [hT.eq]; simp, hxb, H.tri_noncut hC hT hvb⟩

/-- **A neighbour of `x` with a neighbour outside `N(x)`.** -/
theorem outside (hp : ∀ C, IsComp G J C → PieceType G W x v C) {y' : V} (hy : y ∈ J)
    (hxy : G.Adj x y) (hyc : Conn G ((W.erase x).erase y)) (hy' : y' ∈ W.erase x) (hxy' : ¬ G.Adj x y')
    (hyy' : G.Adj y y') : HasFlexibleOrderFrom G W x := by
  obtain ⟨C, hC, hyC⟩ := exists_comp_mem (G := G) hy
  obtain ⟨C', hC', hdis⟩ := H.other hC
  obtain ⟨z, hz, hxz, hzc⟩ := H.exists_noncut_nbr hC' (hp C' hC')
  obtain ⟨w, hw⟩ := H.hZ
  exact hasFlexibleOrderFrom_append_pair H.ih H.h7 H.hx (Finset.mem_of_mem_erase (H.JH hy))
    (Finset.mem_of_mem_erase (H.JH (hC'.sub hz))) hxy hxz (fun e => hdis z hz (e ▸ hyC))
    (H.disj hC hC' hdis hyC hz) hyc (H.conn_erase_erase hC hC' hdis hyC hz hyc hzc)
    ⟨w, H.ZH hw, fun e => H.JZ y hy (e ▸ hw), fun e => H.JZ z (hC'.sub hz) (e ▸ hw),
      H.nJZ z (hC'.sub hz) w hw⟩ ⟨y', hy', hxy', hyy'⟩

/-- If no neighbour of `x` is as in the previous step, then `x` is complete to every piece. -/
theorem complete_x (hp : ∀ C, IsComp G J C → PieceType G W x v C)
    (hno : ∀ y ∈ J, G.Adj x y → Conn G ((W.erase x).erase y) → ∀ y' ∈ W.erase x, G.Adj y y' →
      G.Adj x y') : ∀ u ∈ J, G.Adj x u := by
  intro u hu
  obtain ⟨C, hC, huC⟩ := exists_comp_mem (G := G) hu
  by_contra hxu
  rcases hp C hC with h | ⟨a, b, c, hT, -, hvb, -, hxb, hxc⟩
  · obtain ⟨s, hs, hxs⟩ := H.contact_x hC
    obtain ⟨p, hp', q, hq, h1, h2, h3⟩ := hC.conn.exists_adj (fun w => G.Adj x w) hs hxs huC hxu
    exact h2 (hno p (hC.sub hp') h1 (h p hp') q (H.JH (hC.sub hq)) h3)
  · have mb : b ∈ C := by rw [hT.eq]; simp
    have ma : a ∈ C := by rw [hT.eq]; simp
    have hxa := hno b (hC.sub mb) hxb (H.tri_noncut hC hT hvb) a (H.JH (hC.sub ma)) hT.ya.symm
    rw [hT.eq] at huC
    simp only [Finset.mem_insert, Finset.mem_singleton] at huC
    rcases huC with e | e | e
    · exact hxu (e ▸ hxa)
    · exact hxu (e ▸ hxb)
    · exact hxu (e ▸ hxc)

/-- **The edge `vx` is absent.** -/
theorem absent (hvx : ¬ G.Adj v x) (hp : ∀ C, IsComp G J C → PieceType G W x v C)
    (hno : ∀ y ∈ J, G.Adj x y → Conn G ((W.erase x).erase y) → ∀ y' ∈ W.erase x, G.Adj y y' →
      G.Adj x y') : HasFlexibleOrderFrom G W x := by
  have hall := H.complete_x hp hno
  have hII : ∀ C, IsComp G J C →
      ∃ a b c, IsTri G C a b c ∧ G.Adj v a ∧ ¬ G.Adj v b ∧ ¬ G.Adj v c ∧ G.Adj x b ∧ G.Adj x c := by
    intro C hC
    refine (hp C hC).resolve_left fun h => ?_
    obtain ⟨t, ht, hvt⟩ := H.contact_v hC
    exact hvx (hno t (hC.sub ht) (hall t (hC.sub ht)) (h t ht) v H.vH hvt.symm).symm
  obtain ⟨u, hu⟩ := H.hJne
  obtain ⟨C, hC, -⟩ := exists_comp_mem (G := G) hu
  obtain ⟨C', hC', hdis⟩ := H.other hC
  obtain ⟨a, b, c, hT, hva, hvb, hvc, hxb, hxc⟩ := hII C hC
  obtain ⟨a', z, c', hT', hva', hvz, hvc', hxz, hxc'⟩ := hII C' hC'
  obtain ⟨w, hw⟩ := H.hZ
  have ma : a ∈ C := by rw [hT.eq]; simp
  have mb : b ∈ C := by rw [hT.eq]; simp
  have mc : c ∈ C := by rw [hT.eq]; simp
  have hz : z ∈ C' := by rw [hT'.eq]; simp
  have hcH := Finset.card_erase_add_one H.hx
  have m : ∀ {u}, u ∈ W.erase x → u ∉ C → u ∈ W.erase x \ C := fun h1 h2 => Finset.mem_sdiff.2 ⟨h1, h2⟩
  have hvD := m H.vH (H.vC hC)
  have hwD := m (H.ZH hw) fun h => H.JZ w (hC.sub h) hw
  have hzD := m (H.JH (hC'.sub hz)) (hdis z hz)
  have hcard := H.card_sdiff (H.pieceH hC)
  have h5 : 5 ≤ (W.erase x \ C).card := by
    have h1 : insert v (insert w C') ⊆ W.erase x \ C :=
      Finset.insert_subset hvD (Finset.insert_subset hwD fun u hu => m (H.JH (hC'.sub hu)) (hdis u hu))
    have h2 := Finset.card_le_card h1
    have hwC' : w ∉ C' := fun h => H.JZ w (hC'.sub h) hw
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hwC', hT'.card] at h2
    · exact h2
    · rw [Finset.mem_insert]
      exact fun h => h.elim (fun e => H.vZ (e ▸ hw)) (H.vC hC')
  have hDz : HasFlexibleOrderFrom G (W.erase x \ C) z :=
    hasOrder_of_rootBelow H.ih (H.conn_sdiff hC) h5 (by omega) hzD
      (H.conn_sdiff_erase hC hC' hdis hz (H.tri_noncut hC' hT' hvz))
      ⟨v, hvD, fun e => H.vC hC' (e ▸ hz), fun h => hvz h.symm⟩
  have nD : ∀ {u}, u ∈ C → u ∉ W.erase x \ C := fun h h' => (Finset.mem_sdiff.1 h').2 h
  have only : ∀ {u}, u ∈ C → ¬ G.Adj v u → ∀ w ∈ W.erase x \ C, ¬ G.Adj w u := by
    intro u hu hvu w hw h
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hw
    rcases H.closedH hC hu h1 h.symm with e | e
    · exact hvu (e ▸ h)
    · exact h2 e
  refine appendClique (D := W.erase x \ C) (y := a) (a := b) (b := c) (z := z) ?_ hDz
  exact {
    mem_iff := fun u => by
      rw [Finset.mem_sdiff, Finset.mem_erase]
      have h1 : u ∈ C ↔ u = a ∨ u = b ∨ u = c := by rw [hT.eq]; simp
      constructor
      · intro hu; tauto
      · rintro (e | e | e | e | e)
        · exact e ▸ Finset.mem_of_mem_erase (H.pieceH hC ma)
        · exact e ▸ Finset.mem_of_mem_erase (H.pieceH hC mb)
        · exact e ▸ Finset.mem_of_mem_erase (H.pieceH hC mc)
        · exact e ▸ H.hx
        · exact e.1.2
    hy := nD ma
    ha := nD mb
    hb := nD mc
    hx := fun h => (Finset.mem_erase.1 (Finset.mem_sdiff.1 h).1).1 rfl
    ya := hT.ya
    yb := hT.yb
    yx := (hall a (hC.sub ma)).symm
    ab := hT.ab
    ax := hxb.symm
    bx := hxc.symm
    mid := fun w hw => ⟨only mb hvb w hw, only mc hvc w hw⟩
    excl := ⟨v, hvD, hva, hvx⟩
    hz := hzD
    zx := hxz.symm
    zy := fun h => H.disj hC hC' hdis ma hz h.symm }

end Setting

end Eppdc.Relay
