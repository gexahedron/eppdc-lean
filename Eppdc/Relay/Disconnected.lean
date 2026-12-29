module

public import Eppdc.Relay.Cases
public import Eppdc.Relay.Pieces

/-!
# Proposition `cuts:disconnected`

* `Setting.present`: the last step of the proof, in which `vx` is an edge.
* `cutDisconnected`: **Proposition `cuts:disconnected`**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Eppdc.Relay

open Eppdc SimpleGraph PerfMatching Joining Branch TwoConn Pair

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {v x : V} {W J Z C S : Finset V}

/-- A union of pieces. -/
def IsClosedIn (G : SimpleGraph V) (J S : Finset V) : Prop :=
  S ⊆ J ∧ ∀ u ∈ S, ∀ w ∈ J, G.Adj u w → w ∈ S

omit [DecidableEq V] in
theorem IsClosedIn.comp (hS : IsClosedIn G J S) (hC : IsComp G S C) : IsComp G J C :=
  ⟨hC.sub.trans hS.1, hC.conn, fun u hu w hw h => hC.closed u hu w (hS.2 u (hC.sub hu) w hw h) h⟩

theorem IsClosedIn.sdiff (hS : IsClosedIn G J S) (hC : IsClosedIn G J C) : IsClosedIn G J (S \ C) :=
  ⟨Finset.sdiff_subset.trans hS.1, fun u hu w hw h => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hu
    exact Finset.mem_sdiff.2 ⟨hS.2 u h1 w hw h, fun h' => h2 (hC.2 w h' u (hS.1 h1) h.symm)⟩⟩

omit [DecidableEq V] in
theorem isClosedIn_of_comp (hC : IsComp G J C) : IsClosedIn G J C := ⟨hC.sub, hC.closed⟩

omit [DecidableEq V] in
theorem isClosedIn_self : IsClosedIn G J J := ⟨subset_rfl, fun _ _ _ hw _ => hw⟩

namespace Setting

variable (H : Setting G W J Z x v) (hvx : G.Adj v x) (hall : ∀ u ∈ J, G.Adj x u)
  (hp : ∀ C, IsComp G J C → PieceType G W x v C)
  (hbv : ∀ C, IsComp G J C → 4 ≤ C.card → ∀ u ∈ C, G.Adj v u)
include H hvx hall hp

omit hvx hall in
/-- Both vertices of a piece with two vertices are adjacent to `v`. -/
theorem two_contacts (hC : IsComp G J C) (h2 : C.card = 2) : ∀ u ∈ C, G.Adj v u := by
  intro u hu
  obtain ⟨a, ha, hau⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) u
  have hCe : ({a, u} : Finset V) = C := Finset.eq_of_subset_of_card_le (by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with e | e <;> rw [e] <;> assumption) (by rw [Finset.card_pair hau, h2])
  rcases hp C hC with h | ⟨a', b', c', hT, -⟩
  · obtain ⟨c, -, -, e, h3⟩ := H.contact_ne hC (h a ha) ha (· = u) hu hau.symm rfl
      fun w _ _ w' hw' hne _ => by
        rw [← hCe] at hw'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
        exact hw'.resolve_left hne
    exact e ▸ h3
  · have := hT.card; omega

/-- The pieces with three vertices. -/
theorem piece_three (hdense : DenseThreeStatement.{u}) (hsweep : SweepStatement.{u})
    (htl : TriangleLeafStatement) (hC : IsComp G J C) (h3 : C.card = 3) :
    HasRelay G v x C ∧ HasOne G v x (insert x C) := by
  have hvC := H.vC hC
  have hxC := H.xC hC
  have hxvC := notMem_insert' (P := C) hxC hvx
  have hxall : ∀ y ∈ C, G.Adj x y := fun y hy => hall y (hC.sub hy)
  rcases hp C hC with h | ⟨a, b, c, hT, hva, hvb, hvc, hxb, hxc⟩
  swap
  · have mb : b ∈ C := by rw [hT.eq]; simp
    have mc : c ∈ C := by rw [hT.eq]; simp
    have ma : a ∈ C := by rw [hT.eq]; simp
    constructor
    · have hxC' := H.contact_x hC
      rw [hT.eq] at hxvC hxC' ⊢
      exact hasRelay_triangle htl hT.ya hT.yb hT.ab hva hvb hvc (fun e => hvC (e ▸ mb))
        (fun e => hvC (e ▸ mc)) hxvC hxC'
    · refine (piece_complete hvC hxC hvx hxall hdense h3.ge ?_ ⟨a, ma, hva⟩ fun h => by omega).2
      intro p hp' q hq hpq
      rw [hT.eq] at hp' hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp' hq
      have h1 := hT.ya
      have h2 := hT.yb
      have h3 := hT.ab
      rcases hp' with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> first
        | exact absurd rfl hpq | assumption | exact SimpleGraph.Adj.symm (by assumption)
  by_cases hc : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b
  · obtain ⟨t, ht, hvt⟩ := H.contact_v hC
    obtain ⟨u, hu, hut⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) t
    obtain ⟨c, hcC, hct, -, hvc⟩ := H.contact_ne hC (h t ht) ht (fun _ => True) hu hut trivial
      fun _ _ _ _ _ _ _ => trivial
    obtain ⟨h1, h2⟩ := piece_complete hvC hxC hvx hxall hdense h3.ge hc ⟨t, ht, hvt⟩ fun h => by omega
    exact ⟨h1 ⟨t, ht, c, hcC, hct.symm, hvt, hvc⟩, h2⟩
  · push Not at hc
    obtain ⟨p, hpC, q, hqC, hpq, hn⟩ := hc
    obtain ⟨m, hm, hmp, hmq, hCe, -, -, l1, l2⟩ := conn_three hC.conn h3 hpC hqC hpq hn
    have hvp : G.Adj v p := by
      obtain ⟨c, -, -, e, h4⟩ := H.contact_ne hC (h m hm) hm (· = p) hpC hmp.symm rfl
        fun w _ hw w' hw' hne h5 => by
          rcases hCe w' hw' with e | e | e
          · exact e
          · rw [hw, e] at h5; exact absurd h5 hn
          · exact absurd e hne
      exact e ▸ h4
    have hvq : G.Adj v q := by
      obtain ⟨c, -, -, e, h4⟩ := H.contact_ne hC (h m hm) hm (· = q) hqC hmq.symm rfl
        fun w _ hw w' hw' hne h5 => by
          rcases hCe w' hw' with e | e | e
          · rw [hw, e] at h5; exact absurd h5.symm hn
          · exact e
          · exact absurd e hne
      exact e ▸ h4
    obtain ⟨r, hr, -, hmax, hf⟩ := exists_flexible_order_small (conn_iff.1 hC.conn) (Or.inl h3)
      hpC hqC hpq l1 l2
    exact piece_flexible hvC hxC hvx hxall hsweep hqC hmax hvq ⟨p, hpC, hpq, hvp⟩ hf

include hbv

/-- Every piece with at least three vertices is relayed, and `v, C, x` is strongly double with one
mark, for suitable orders. -/
theorem piece_ge_three (hdense : DenseThreeStatement.{u}) (hsweep : SweepStatement.{u})
    (hfull : FourFullStatement) (htl : TriangleLeafStatement) (hC : IsComp G J C) (h3 : 3 ≤ C.card) :
    HasRelay G v x C ∧ HasOne G v x (insert x C) := by
  rcases h3.eq_or_lt with h | h
  · exact H.piece_three hvx hall hp hdense hsweep htl hC h.symm
  · exact piece_big (H.vC hC) (H.xC hC) hvx (fun y hy => hall y (hC.sub hy)) hsweep hfull hdense H.ih
      hC.conn h (card_lt (fun u hu => Finset.mem_of_mem_erase (H.pieceH hC hu)) H.hx (H.xC hC))
      (hbv C hC h)

theorem piece_relay (hdense : DenseThreeStatement.{u}) (hsweep : SweepStatement.{u})
    (hfull : FourFullStatement) (htl : TriangleLeafStatement) (hC : IsComp G J C) (h2 : C.card ≠ 2) :
    HasRelay G v x C := by
  by_cases h3 : 3 ≤ C.card
  · exact (H.piece_ge_three hvx hall hp hbv hdense hsweep hfull htl hC h3).1
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (by have := Finset.card_pos.2 hC.conn.1; omega : C.card = 1)
    obtain ⟨t, ht, hvt⟩ := H.contact_v hC
    rw [hj] at ht ⊢
    have e := Finset.mem_singleton.1 ht
    exact hasRelay_single (e ▸ hvt) (hall j (hC.sub (by rw [hj]; simp))) hvx.ne

/-- A union of pieces, none of which has two vertices, is relayed in a suitable order. -/
theorem union_relay (hdense : DenseThreeStatement.{u}) (hsweep : SweepStatement.{u})
    (hfull : FourFullStatement) (htl : TriangleLeafStatement) (S : Finset V) (hS : IsClosedIn G J S)
    (hne : S.Nonempty) (h2 : ∀ C, IsComp G J C → C ⊆ S → C.card ≠ 2) : HasRelay G v x S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain ⟨a, ha⟩ := hne
    obtain ⟨C, hC, haC⟩ := exists_comp_mem (G := G) ha
    have hCJ := hS.comp hC
    have hrel := H.piece_relay hvx hall hp hbv hdense hsweep hfull htl hCJ (h2 C hCJ hC.sub)
    by_cases he : (S \ C).Nonempty
    swap
    · have e : C = S := hC.sub.antisymm
        (Finset.sdiff_eq_empty_iff_subset.1 (Finset.not_nonempty_iff_eq_empty.1 he))
      rwa [← e]
    have hS' := hS.sdiff (isClosedIn_of_comp hCJ)
    have h1 := ih (S \ C) ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.1 (h ha)).2 haC⟩ hS' he
      fun B hB hBS => h2 B hB (hBS.trans Finset.sdiff_subset)
    have h3 := h1.union hrel (fun u hu => (Finset.mem_sdiff.1 hu).2) (fun a ha b hb h =>
        (Finset.mem_sdiff.1 ha).2 (hCJ.closed b hb a (hS'.1 ha) h.symm)) (fun h => by
        rcases Finset.mem_union.1 h with h | h
        · exact H.vJ (hS'.1 h)
        · exact H.vC hCJ h) (fun h => by
        rcases Finset.mem_insert.1 h with e | h
        · exact H.xv e
        rcases Finset.mem_union.1 h with h | h
        · exact H.xJ (hS'.1 h)
        · exact H.xC hCJ h)
    rwa [Finset.sdiff_union_of_subset hC.sub] at h3

omit hbv in
/-- A union `S` of pieces with two vertices: the order `v, S, x` is strongly double with two marks, for
a suitable order of `S`. -/
theorem union_two (hdense : DenseThreeStatement.{u}) (S : Finset V) (hS : IsClosedIn G J S)
    (hne : S.Nonempty) (h2 : ∀ C, IsComp G J C → C ⊆ S → C.card = 2) : HasTwo G v x (insert x S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain ⟨a₀, ha₀⟩ := hne
    obtain ⟨C, hC, haC⟩ := exists_comp_mem (G := G) ha₀
    have hCJ := hS.comp hC
    have hC2 := h2 C hCJ hC.sub
    have hv := H.two_contacts hp hCJ hC2
    obtain ⟨a, b, hab, hCe⟩ := Finset.card_eq_two.1 hC2
    have ma : a ∈ C := by rw [hCe]; simp
    have mb : b ∈ C := by rw [hCe]; simp
    have hadj : G.Adj a b := by
      obtain ⟨p, hp', q, hq, h3, h4, h5⟩ := hCJ.conn.exists_adj (· = a) ma rfl mb hab.symm
      rw [hCe] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have e := hq.resolve_left h4
      rwa [h3, e] at h5
    have hxa := hall a (hCJ.sub ma)
    have hxb := hall b (hCJ.sub mb)
    by_cases he : (S \ C).Nonempty
    swap
    · have e : C = S := hC.sub.antisymm
        (Finset.sdiff_eq_empty_iff_subset.1 (Finset.not_nonempty_iff_eq_empty.1 he))
      rw [← e]
      have hc3 : (insert x C).card = 3 := by rw [Finset.card_insert_of_notMem (H.xC hCJ), hC2]
      refine (dense_dbl hdense (z := x) ?_ hc3.ge ?_ (Finset.mem_insert_self _ _) hvx
        ⟨a, Finset.mem_insert_of_mem ma, hxa.ne', hv a ma⟩).2.2 ⟨hc3, ?_⟩
      · rw [Finset.mem_insert]; exact fun h => h.elim hvx.ne (H.vC hCJ)
      · intro p hp' q hq hpq
        rw [hCe] at hp' hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp' hq
        rcases hp' with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> first
          | exact absurd rfl hpq | assumption | exact SimpleGraph.Adj.symm (by assumption)
      · intro u hu
        rcases Finset.mem_insert.1 hu with e' | hu
        · rw [e']; exact hvx
        · exact hv u hu
    have hS' := hS.sdiff (isClosedIn_of_comp hCJ)
    have h1 := ih (S \ C) ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.1 (h ha₀)).2 haC⟩ hS' he
      fun B hB hBS => h2 B hB (hBS.trans Finset.sdiff_subset)
    have hn : ∀ {u}, u ∈ C → u ∉ insert x (S \ C) := fun hu h => by
      rcases Finset.mem_insert.1 h with e | h
      · exact H.xC hCJ (e ▸ hu)
      · exact (Finset.mem_sdiff.1 h).2 hu
    have hnadj : ∀ {u}, u ∈ C → ∀ y ∈ insert x (S \ C), y ≠ x → ¬ G.Adj y u := fun hu y hy hyx h => by
      have hy := (Finset.mem_insert.1 hy).resolve_left hyx
      exact (Finset.mem_sdiff.1 hy).2 (hCJ.closed _ hu y (hS'.1 hy) h.symm)
    have h3 := h1.insert_edge (a := a) (b := b) (Finset.mem_insert_self _ _) (fun h => by
      rcases Finset.mem_insert.1 h with e | h
      · exact hvx.ne e
      · exact H.vJ (hS'.1 h)) (hn ma) (hn mb) hadj (hv a ma) (hv b mb) hxa hxb
      fun y hy hyx => ⟨hnadj ma y hy hyx, hnadj mb y hy hyx⟩
    have e : insert a (insert b (insert x (S \ C))) = insert x S := by
      ext u
      have h4 : u ∈ C ↔ u = a ∨ u = b := by rw [hCe]; simp
      have h5 : u ∈ C → u ∈ S := fun h => hC.sub h
      simp only [Finset.mem_insert, Finset.mem_sdiff]
      tauto
    rwa [e] at h3

/-- **The edge `vx` is present.** -/
theorem present (hglue : CutGlueStatement.{u}) (hdense : DenseThreeStatement.{u})
    (hsweep : SweepStatement.{u}) (hfull : FourFullStatement) (htl : TriangleLeafStatement) :
    HasFlexibleOrderFrom G W x := by
  classical
  refine H.glue hglue ?_
  have relay := H.union_relay hvx hall hp hbv hdense hsweep hfull htl
  -- stacking a union of pieces below the rest
  have stack : ∀ S T : Finset V, IsClosedIn G J S → IsClosedIn G J T → S ∪ T = J → (∀ u ∈ S, u ∉ T) →
      HasRelay G v x S → HasOne G v x (insert x T) → HasDbl G v x (insert x J) := by
    intro S T hS hT hST hd h1 h2
    have h3 := h2.stack (Finset.mem_insert_self _ _) h1 (fun u hu h => by
        rcases Finset.mem_insert.1 h with e | h
        · exact H.xJ (e ▸ hS.1 hu)
        · exact hd u hu h) (fun a ha b hb h => by
        rcases Finset.mem_insert.1 hb with e | hb
        · exact e
        · exact absurd hb (hd b (hS.2 a ha b (hT.1 hb) h))) (fun h => H.vJ (hS.1 h)) (fun h => by
        rcases Finset.mem_insert.1 h with e | h
        · exact hvx.ne e
        · exact H.vJ (hT.1 h))
    rw [Finset.union_insert, hST] at h3
    exact h3.dbl
  -- the union of the pieces with two vertices
  let T := J.filter fun u => ∃ C, IsComp G J C ∧ u ∈ C ∧ C.card = 2
  have hT : ∀ u, u ∈ T ↔ u ∈ J ∧ ∃ C, IsComp G J C ∧ u ∈ C ∧ C.card = 2 := fun u => Finset.mem_filter
  have hTc : IsClosedIn G J T := ⟨Finset.filter_subset _ _, fun u hu w hw h => by
    obtain ⟨-, C, hC, huC, h2⟩ := (hT u).1 hu
    exact (hT w).2 ⟨hw, C, hC, hC.closed u huC w hw h, h2⟩⟩
  by_cases hTn : T.Nonempty
  · have h1 := H.union_two hvx hall hp hdense T hTc hTn fun C hC hCT => by
      obtain ⟨a, ha⟩ := hC.conn.1
      obtain ⟨-, C', hC', ha', h2⟩ := (hT a).1 (hCT ha)
      rwa [hC.eq_of_mem hC' ha ha']
    by_cases he : (J \ T).Nonempty
    · exact stack (J \ T) T (isClosedIn_self.sdiff hTc) hTc (Finset.sdiff_union_of_subset hTc.1)
        (fun u hu => (Finset.mem_sdiff.1 hu).2) (relay _ (isClosedIn_self.sdiff hTc) he
          fun C hC hCS h2 => by
            obtain ⟨a, ha⟩ := hC.conn.1
            exact (Finset.mem_sdiff.1 (hCS ha)).2 ((hT a).2 ⟨hC.sub ha, C, hC, ha, h2⟩)) h1.one
    · have e : T = J := hTc.1.antisymm
        (Finset.sdiff_eq_empty_iff_subset.1 (Finset.not_nonempty_iff_eq_empty.1 he))
      rw [e] at h1
      exact h1.one.dbl
  have h2 : ∀ C, IsComp G J C → C.card ≠ 2 := fun C hC h => by
    obtain ⟨a, ha⟩ := hC.conn.1
    exact hTn ⟨a, (hT a).2 ⟨hC.sub ha, C, hC, ha, h⟩⟩
  -- the union of the pieces other than `P`
  have rest : ∀ P, IsComp G J P → HasRelay G v x (J \ P) := fun P hP => by
    obtain ⟨C', hC', hd⟩ := H.other hP
    obtain ⟨a, ha⟩ := hC'.conn.1
    exact relay _ (isClosedIn_self.sdiff (isClosedIn_of_comp hP))
      ⟨a, Finset.mem_sdiff.2 ⟨hC'.sub ha, hd a ha⟩⟩ fun C hC _ => h2 C hC
  by_cases h1 : ∃ P, IsComp G J P ∧ P.card = 1
  · obtain ⟨P, hP, hP1⟩ := h1
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hP1
    have mj : j ∈ P := by rw [hj]; simp
    obtain ⟨t, ht, hvt⟩ := H.contact_v hP
    have e : t = j := by rw [hj] at ht; exact Finset.mem_singleton.1 ht
    have h3 := (rest P hP).dbl_top (e ▸ hvt) hvx (hall j (hP.sub mj)).symm
      (fun h => H.vJ (Finset.mem_sdiff.1 h).1) (fun h => (Finset.mem_sdiff.1 h).2 mj)
      (fun h => H.xJ (Finset.mem_sdiff.1 h).1) fun y hy h =>
        (Finset.mem_sdiff.1 hy).2 (hP.closed j mj y (Finset.mem_sdiff.1 hy).1 h)
    have e' : insert j (insert x (J \ P)) = insert x J := by
      ext u
      have h4 : u ∈ P ↔ u = j := by rw [hj]; simp
      have h5 : u ∈ P → u ∈ J := fun h => hP.sub h
      simp only [Finset.mem_insert, Finset.mem_sdiff]
      tauto
    rwa [e'] at h3
  · obtain ⟨u, hu⟩ := H.hJne
    obtain ⟨P, hP, -⟩ := exists_comp_mem (G := G) hu
    have h3 : 3 ≤ P.card := by
      have h4 := Finset.card_pos.2 hP.conn.1
      have h5 := h2 P hP
      have h6 : P.card ≠ 1 := fun h => h1 ⟨P, hP, h⟩
      omega
    exact stack (J \ P) P (isClosedIn_self.sdiff (isClosedIn_of_comp hP)) (isClosedIn_of_comp hP)
      (Finset.sdiff_union_of_subset hP.sub) (fun u hu => (Finset.mem_sdiff.1 hu).2) (rest P hP)
      (H.piece_ge_three hvx hall hp hbv hdense hsweep hfull htl hP h3).2

end Setting

/-- **Proposition `cuts:disconnected` (Disconnected `J`).**  Under the standing assumptions of the
section, let `n ≥ 7` and suppose that `J` is disconnected.  Then `G` has a flexible order with smallest
vertex `x`.  The hypotheses are Lemma `cuts:glue`, Lemma `cuts:sweep`, Proposition `prop:dense` (iii),
Lemma `ind:fourfull`, Lemma `branch:triangle-leaf` and the two cases of Lemma `lem:star` that are used
for the triangle clause of Lemma `lem:glue`. -/
theorem cutDisconnected (hglue : CutGlueStatement.{u}) (hsweep : SweepStatement.{u})
    (hdense : DenseThreeStatement.{u}) (hfull : FourFullStatement) (htl : TriangleLeafStatement)
    (hstar : TwoPartStar.{u}) : CutDisconnectedStatement.{u} := by
  intro V _ G W x v Y hS h7 hel hnb hcv hY hxY hJ
  obtain ⟨hYW, hvY, hYc, hYcl⟩ := hY
  have hxv : x ≠ v := fun e => hvY (e ▸ hxY)
  have hYJ : insert x (Y.erase x) = Y := Finset.insert_erase hxY
  have hZm : ∀ u, u ∈ (W \ Y).erase v ↔ u ≠ v ∧ u ∈ W ∧ u ∉ Y := fun u => by
    rw [Finset.mem_erase, Finset.mem_sdiff]
  have H : Setting G W (Y.erase x) ((W \ Y).erase v) x v := {
    setup := hS
    h7 := h7
    mem := fun u => by
      rw [Finset.mem_erase, hZm]
      constructor
      · intro hu; tauto
      · rintro (e | e | h | h)
        · exact e ▸ hYW hxY
        · exact e ▸ hcv.1
        · exact hYW h.2
        · exact h.2.1
    xv := hxv
    xJ := Finset.notMem_erase _ _
    xZ := fun h => ((hZm x).1 h).2.2 hxY
    vJ := fun h => hvY (Finset.mem_of_mem_erase h)
    vZ := Finset.notMem_erase _ _
    JZ := fun u hu h => ((hZm u).1 h).2.2 (Finset.mem_of_mem_erase hu)
    nJZ := fun u hu w hw h => by
      obtain ⟨h1, h2, h3⟩ := (hZm w).1 hw
      exact h3 (hYcl u (Finset.mem_of_mem_erase hu) w h2 h1 h)
    nxZ := fun w hw h => by
      obtain ⟨h1, h2, h3⟩ := (hZm w).1 hw
      exact h3 (hYcl x hxY w h2 h1 h)
    hH := conn_of_connected hel.2.1 (by ext u; simp [and_comm])
    hZ := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine hcv.2 (Conn.connected (S := Y) (conn_iff.2 hYc) ?_)
      ext u
      constructor
      · rintro ⟨h1, h2⟩
        by_contra h3
        have : u ∈ (W \ Y).erase v := (hZm u).2 ⟨h2, h1, h3⟩
        rw [hne] at this
        exact absurd this (Finset.notMem_empty u)
      · intro h
        exact ⟨hYW h, fun e => hvY (e ▸ h)⟩
    hY := by rw [hYJ]; exact conn_iff.2 hYc
    hJ := fun h => hJ (conn_iff.1 h)
    hJne := by
      obtain ⟨a, ha, b, hb, hab, hxa, hxb⟩ := hnb
      by_cases e : a = v
      · exact ⟨b, Finset.mem_erase.2 ⟨hxb.ne', hYcl x hxY b hb (fun e' => hab (e.trans e'.symm)) hxb⟩⟩
      · exact ⟨a, Finset.mem_erase.2 ⟨hxa.ne', hYcl x hxY a ha e hxa⟩⟩ }
  by_cases s1 : ∃ C, IsComp G (Y.erase x) C ∧ 4 ≤ C.card ∧ ∃ w ∈ C, ¬ G.Adj x w
  · obtain ⟨C, hC, h4, hn⟩ := s1
    exact H.large_x hC h4 hn
  by_cases s2 : ∃ C, IsComp G (Y.erase x) C ∧ 4 ≤ C.card ∧ ∃ w ∈ C, ¬ G.Adj v w
  · obtain ⟨C, hC, h4, hn⟩ := s2
    exact H.large_v hglue hC h4 hn
  have hbv : ∀ C, IsComp G (Y.erase x) C → 4 ≤ C.card → ∀ u ∈ C, G.Adj v u := fun C hC h4 u hu => by
    by_contra h
    exact s2 ⟨C, hC, h4, u, hu, h⟩
  by_cases s3 : ∀ C, IsComp G (Y.erase x) C → PieceType G W x v C
  swap
  · push Not at s3
    obtain ⟨C, hC, hn⟩ := s3
    obtain ⟨a, ha, hcut⟩ : ∃ a ∈ C, ¬ Conn G ((W.erase x).erase a) := by
      by_contra h
      push Not at h
      exact hn (Or.inl h)
    have h3 : C.card ≤ 3 := by
      by_contra h
      exact hcut (H.noncut_of_complete hC (hbv C hC (by omega)) ha)
    exact (H.small_cut hglue htl hstar hC h3 ha hcut).resolve_right hn
  by_cases s4 : ∃ y ∈ Y.erase x, G.Adj x y ∧ Conn G ((W.erase x).erase y) ∧
      ∃ y' ∈ W.erase x, G.Adj y y' ∧ ¬ G.Adj x y'
  · obtain ⟨y, hy, hxy, hyc, y', hy', hyy', hxy'⟩ := s4
    exact H.outside s3 hy hxy hyc hy' hxy' hyy'
  have hno : ∀ y ∈ Y.erase x, G.Adj x y → Conn G ((W.erase x).erase y) → ∀ y' ∈ W.erase x,
      G.Adj y y' → G.Adj x y' := fun y hy hxy hyc y' hy' hyy' => by
    by_contra h
    exact s4 ⟨y, hy, hxy, hyc, y', hy', hyy', h⟩
  by_cases hvx : G.Adj v x
  · exact H.present hvx (H.complete_x s3 hno) s3 hbv hglue hdense hsweep hfull htl
  · exact H.absent hvx s3 hno

end Eppdc.Relay
