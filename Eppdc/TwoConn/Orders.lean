module

public import Eppdc.TwoConn.Basic
public import Eppdc.Pair

/-!
# Joining orders: the tools of the 2-connected case

* `hasOrder_of_rootBelow`: the induction hypothesis for connected vertex sets.
* `OrderTo G W x h R`: a flexible order of `G[W]` with smallest vertex `x` in which no vertex with a
  neighbour in `R` is greater than `h`; `OrderTo.append` is `lem:greatest`.
* `hasFlexibleOrderFrom_append_pair`: Lemma `ind:append`.
* `appendClique`, `appendCliqueRelaxed`: Lemma `lem:kfour` for induced subgraphs.
* `relaxedFlexibleSet_of_embedding`: transport of relaxed systems.
-/

@[expose] public section

namespace Eppdc.TwoConn

open SimpleGraph Joining Pair

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W R D : Finset V} {x h : V}

/-- The induction hypothesis `(ind:IH)` for a connected vertex set. -/
theorem hasOrder_of_rootBelow {n : ℕ} (ih : RootBelow.{u} n) (hW : Conn G W) (h5 : 5 ≤ W.card)
    (hn : W.card < n) (hx : x ∈ W) (hx' : Conn G (W.erase x)) (hy : ∃ y ∈ W, y ≠ x ∧ ¬ G.Adj x y) :
    HasFlexibleOrderFrom G W x :=
  ih V G W x (conn_iff.1 hW) h5 hn ⟨hx, hx'.connected (by ext v; simp [and_comm]), hy⟩

/-- The reverse of a flexible order: the smallest vertex becomes the greatest one. -/
theorem HasFlexibleOrderFrom.exists_greatest (H : HasFlexibleOrderFrom G W x) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r W), (∀ v ∈ W, r v ≤ r x) ∧
      IsFlexible (OGraph.induce G W r hr) := by
  obtain ⟨r, hr, h1, h2⟩ := H
  exact ⟨fun v => - r v, fun _ ha _ hb e => hr ha hb (neg_injective e),
    fun v hv => neg_le_neg (h1 v hv), isFlexible_reverse.2 h2⟩

/-- A flexible order with greatest vertex `x` gives one with smallest vertex `x`. -/
theorem hasFlexibleOrderFrom_of_greatest {r : V → ℤ} {hr : Set.InjOn r W}
    (h1 : ∀ v ∈ W, r v ≤ r x) (h2 : IsFlexible (OGraph.induce G W r hr)) :
    HasFlexibleOrderFrom G W x :=
  ⟨fun v => - r v, fun _ ha _ hb e => hr ha hb (neg_injective e),
    fun v hv => neg_le_neg (h1 v hv), isFlexible_reverse.2 h2⟩

/-- `G[W]` has a flexible order with smallest vertex `x` in which every vertex with a neighbour in
`R` is at most `h`. -/
def OrderTo (G : SimpleGraph V) (W : Finset V) (x h : V) (R : Finset V) : Prop :=
  ∃ (r : V → ℤ) (hr : Set.InjOn r W), (∀ v ∈ W, r x ≤ r v) ∧
    (∀ w ∈ W, ∀ q ∈ R, G.Adj w q → r w ≤ r h) ∧ IsFlexible (OGraph.induce G W r hr)

/-- Lemma `lem:greatest` for two orders. -/
theorem OrderTo.append (H : OrderTo G W x h R) (hd : Disjoint W R) (hx : x ∈ W) (hh : h ∈ W)
    (H' : HasFlexibleOrderFrom G (insert h R) h) : HasFlexibleOrderFrom G (W ∪ R) x := by
  obtain ⟨r₁, hr₁, h1, h2, h3⟩ := H
  obtain ⟨r₂, hr₂, h4, h5⟩ := H'
  have hhR : h ∉ R := Finset.disjoint_left.1 hd hh
  obtain ⟨r, hr, k1, -, k3, k4⟩ := exists_flexible_concat hd hh hr₁ hr₂ (fun v hv => by
    refine lt_of_le_of_ne (h4 v (Finset.mem_insert_of_mem hv)) fun e => hhR ?_
    rw [hr₂ (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem hv)) e]
    exact hv) h2 h3 h5
  refine ⟨r, hr, fun v hv => ?_, k4⟩
  rcases Finset.mem_union.1 hv with hv | hv
  · rw [k1 x hx, k1 v hv]; exact h1 v hv
  · exact (k3 x hx v hv).le

/-- Lemma `lem:greatest`, where the greatest vertex `h` with a neighbour in `R` is not known; it is
different from the smallest vertex `x`. -/
theorem append_of_forall (H : HasFlexibleOrderFrom G W x) (hd : Disjoint W R) (hx : x ∈ W)
    (hne : ∃ d ∈ W, d ≠ x ∧ ∃ q ∈ R, G.Adj d q)
    (H' : ∀ h ∈ W, h ≠ x → (∃ q ∈ R, G.Adj h q) → HasFlexibleOrderFrom G (insert h R) h) :
    HasFlexibleOrderFrom G (W ∪ R) x := by
  classical
  obtain ⟨r, hr, h1, h2⟩ := H
  obtain ⟨d, hd', hdx, hdR⟩ := hne
  obtain ⟨h, hh, hmax⟩ := (W.filter fun v => ∃ q ∈ R, G.Adj v q).exists_max_image r
    ⟨d, Finset.mem_filter.2 ⟨hd', hdR⟩⟩
  obtain ⟨hhW, hhR⟩ := Finset.mem_filter.1 hh
  have hhx : h ≠ x := by
    rintro rfl
    exact hdx (hr hd' hx ((hmax d (Finset.mem_filter.2 ⟨hd', hdR⟩)).antisymm (h1 d hd')))
  exact OrderTo.append ⟨r, hr, h1, fun w hw q hq hwq =>
    hmax w (Finset.mem_filter.2 ⟨hw, q, hq, hwq⟩), h2⟩ hd hx hhW (H' h hhW hhx hhR)

/-- An order with greatest vertex `h`. -/
theorem orderTo_of_greatest {r : V → ℤ} {hr : Set.InjOn r W} (h1 : ∀ v ∈ W, r x ≤ r v)
    (h2 : ∀ v ∈ W, r v ≤ r h) (h3 : IsFlexible (OGraph.induce G W r hr)) : OrderTo G W x h R :=
  ⟨r, hr, h1, fun w hw _ _ _ => h2 w hw, h3⟩

/-- Lemma `lem:trees` for a connected set with three or four vertices. -/
theorem orderTo_small (hW : Conn G W) (hc : W.card = 3 ∨ W.card = 4) (hx : x ∈ W) (hh : h ∈ W)
    (hxh : x ≠ h) (h1 : IsLeafIn G W x) (h2 : IsLeafIn G W h) : OrderTo G W x h R := by
  obtain ⟨r, hr, k1, k2, k3⟩ := exists_flexible_order_small (conn_iff.1 hW) hc hx hh hxh h1 h2
  exact orderTo_of_greatest k1 k2 k3

theorem hasFlexibleOrderFrom_small (hW : Conn G W) (hc : W.card = 3 ∨ W.card = 4) (hx : x ∈ W)
    (hh : h ∈ W) (hxh : x ≠ h) (h1 : IsLeafIn G W x) (h2 : IsLeafIn G W h) :
    HasFlexibleOrderFrom G W x :=
  let ⟨r, hr, k1, _, k3⟩ := exists_flexible_order_small (conn_iff.1 hW) hc hx hh hxh h1 h2
  ⟨r, hr, k1, k3⟩

/-- An induced path with three vertices. -/
theorem path_three {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : ¬ G.Adj a c)
    (hne : a ≠ c) : Conn G {a, b, c} ∧ ({a, b, c} : Finset V).card = 3 ∧
      IsLeafIn G {a, b, c} a ∧ IsLeafIn G {a, b, c} c := by
  have hac' : ¬ G.Adj c a := fun h => hac h.symm
  refine ⟨conn_of_hub (c := b) (by simp) ?_, Finset.card_eq_three.2 ⟨a, b, c, hab.ne, hne, hbc.ne,
    rfl⟩, ⟨b, by simp, ?_⟩, ⟨b, by simp, ?_⟩⟩
  · simp [hab.symm, hbc]
  · simp [hab, hac, hab.ne, hbc.ne']
  · simp [hbc.symm, hac', hab.ne, hbc.ne']

/-- An induced path with four vertices. -/
theorem path_four {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d) (nac : a ≠ c) (nad : a ≠ d)
    (nbd : b ≠ d) : Conn G {a, b, c, d} ∧ ({a, b, c, d} : Finset V).card = 4 ∧
      IsLeafIn G {a, b, c, d} a ∧ IsLeafIn G {a, b, c, d} d := by
  have hda : ¬ G.Adj d a := fun h => had h.symm
  have hdb : ¬ G.Adj d b := fun h => hbd h.symm
  refine ⟨(path_three hbc hcd hbd nbd).1.insert (by simp) hab, ?_, ⟨b, by simp, ?_⟩,
    ⟨c, by simp, ?_⟩⟩
  · rw [Finset.card_insert_of_notMem (by simp [hab.ne, nac, nad]), (path_three hbc hcd hbd nbd).2.1]
  · simp [hab, hac, had, hab.ne, hbc.ne', nbd.symm]
  · simp [hcd.symm, hda, hdb, hbc.ne, hcd.ne', nac]

/-! ### Appending vertices to an order -/

/-- A rank function can be extended by a new greatest vertex. -/
theorem exists_rank_insert {r : V → ℤ} (hr : Set.InjOn r D) {v : V} (hv : v ∉ D) :
    ∃ r' : V → ℤ, Set.InjOn r' (insert v D : Finset V) ∧ (∀ u ∈ D, r' u = r u) ∧
      ∀ u ∈ D, r' u < r' v := by
  obtain ⟨C, hC⟩ := (D.image r).exists_le
  have hC' : ∀ u ∈ D, r u < C + 1 := fun u hu => by
    have := hC _ (Finset.mem_image_of_mem r hu); omega
  have e1 : ∀ u ∈ D, Function.update r v (C + 1) u = r u := fun u hu =>
    Function.update_of_ne (by rintro rfl; exact hv hu) _ _
  have e2 : Function.update r v (C + 1) v = C + 1 := Function.update_self _ _ _
  refine ⟨Function.update r v (C + 1), ?_, e1, fun u hu => by rw [e1 u hu, e2]; exact hC' u hu⟩
  intro a ha b hb hab
  rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha) with h1 | h1 <;>
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with h2 | h2
  · exact h1.trans h2.symm
  · rw [e1 b h2, h1, e2] at hab; have := hC' b h2; omega
  · rw [e1 a h1, h2, e2] at hab; have := hC' a h1; omega
  · rw [e1 a h1, e1 b h2] at hab; exact hr h1 h2 hab

/-- A flexible order of `D` is a flexible order of the part `D` of a greater set. -/
theorem isFlexible_sub_of_agree {r r' : V → ℤ} {hr : Set.InjOn r D} {hr' : Set.InjOn r' W}
    (h : IsFlexible (OGraph.induce G D r hr)) (he : ∀ u ∈ D, r' u = r u) {T : Finset V}
    (hT : T = D) (hTW : T ⊆ (OGraph.induce G W r' hr').verts) :
    IsFlexible ((OGraph.induce G W r' hr').sub T hTW) := by
  subst hT
  rw [sub_induce (W := W) hTW]
  exact (sameOrder_induce fun u hu v hv => by rw [he u hu, he v hv]).isFlexible_iff.1 h

/-- **Lemma `ind:append`.**  Here `W` is the vertex set of the graph `G` of the paper, and
`H = W.erase x`. -/
theorem hasFlexibleOrderFrom_append_pair (ih : RootBelow.{u} W.card) (h7 : 7 ≤ W.card) {y z : V}
    (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : y ≠ z)
    (hnyz : ¬ G.Adj y z) (hHy : Conn G ((W.erase x).erase y))
    (hHyz : Conn G (((W.erase x).erase y).erase z))
    (hz' : ∃ v ∈ W.erase x, v ≠ y ∧ v ≠ z ∧ ¬ G.Adj z v)
    (hy' : ∃ v ∈ W.erase x, ¬ G.Adj x v ∧ G.Adj y v) : HasFlexibleOrderFrom G W x := by
  obtain ⟨D, hD⟩ : ∃ D, D = (W.erase x).erase y := ⟨_, rfl⟩
  have hyH : y ∈ W.erase x := Finset.mem_erase.2 ⟨hxy.ne', hy⟩
  have hcard : D.card = W.card - 2 := by
    rw [hD, Finset.card_erase_of_mem hyH, Finset.card_erase_of_mem hx]; omega
  have hmem : ∀ v, v ∈ D ↔ v ≠ y ∧ v ≠ x ∧ v ∈ W := fun v => by simp [hD]
  have hzD : z ∈ D := (hmem z).2 ⟨hyz.symm, hxz.ne', hz⟩
  rw [← hD] at hHy hHyz
  obtain ⟨v, hv, hvy, hvz, hzv⟩ := hz'
  obtain ⟨r, hr, h1, h2⟩ := HasFlexibleOrderFrom.exists_greatest
    (hasOrder_of_rootBelow ih hHy (by omega) (by omega) hzD hHyz
      ⟨v, (hmem v).2 ⟨hvy, Finset.mem_erase.1 hv⟩, hvz, hzv⟩)
  have hyD : y ∉ D := fun h => ((hmem y).1 h).1 rfl
  obtain ⟨r₁, hr₁, e1, l1⟩ := exists_rank_insert hr hyD
  have hxD : x ∉ insert y D := fun h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact hxy.ne h
    · exact ((hmem x).1 h).2.1 rfl
  obtain ⟨r₂, hr₂, e2, l2⟩ := exists_rank_insert hr₁ hxD
  have hW : insert x (insert y D) = W := by
    ext v; simp only [Finset.mem_insert, hmem]
    constructor
    · rintro (rfl | rfl | h) <;> tauto
    · tauto
  rw [hW] at hr₂
  have e3 : ∀ u ∈ D, r₂ u = r u := fun u hu => by
    rw [e2 u (Finset.mem_insert_of_mem hu), e1 u hu]
  have l3 : r₂ y < r₂ x := l2 y (Finset.mem_insert_self _ _)
  have l4 : ∀ u ∈ D, r₂ u < r₂ y := fun u hu => by
    rw [e3 u hu, e2 y (Finset.mem_insert_self _ _), ← e1 u hu]; exact l1 u hu
  have hT : W \ {y, x} = D := by ext v; simp only [Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton, hmem]; tauto
  refine hasFlexibleOrderFrom_of_greatest (r := r₂) (hr := hr₂) (fun v hv => ?_) ?_
  · rcases eq_or_ne v x with rfl | hvx
    · exact le_rfl
    · refine (l2 v ?_).le
      rw [← hW] at hv
      exact (Finset.mem_insert.1 hv).resolve_left hvx
  · obtain ⟨c, hc, hxc, hyc⟩ := hy'
    have hc' := Finset.mem_erase.1 hc
    refine isFlexible_upper_pair_one (E := OGraph.induce G W r₂ hr₂) (a := y) (b := x) (i := z)
      hy hx ⟨hxy.symm, hy, hx⟩ l3 (fun v hv h1 h2 => l4 v ((hmem v).2 ⟨h1, h2, hv⟩))
      (isFlexible_sub_of_agree h2 e3 hT _) ⟨c, ?_, ⟨hyc.symm, hc'.2, hy⟩, fun h => hxc h.1.symm⟩
      ⟨⟨?_, Or.inr ⟨hxz.symm, hz, hx⟩⟩, ?_⟩ (Or.inr ⟨?_, ⟨hxz.symm, hz, hx⟩, fun h => hnyz h.1.symm⟩)
    · change c ∈ W \ {y, x}
      rw [hT]; exact (hmem c).2 ⟨hyc.ne', hc'⟩
    · change z ∈ W \ {y, x}
      rw [hT]; exact hzD
    · rintro c ⟨hc, -⟩ hcz
      change c ∈ W \ {y, x} at hc
      rw [hT] at hc
      change r₂ c < r₂ z
      rw [e3 c hc, e3 z hzD]
      exact lt_of_le_of_ne (h1 c hc) fun e => hcz (hr hc hzD e)
    · change z ∈ W \ {y, x}
      rw [hT]; exact hzD

/-! ### Relaxed systems along an embedding -/

/-- A flexible set of relaxed systems is transported along an injective map that is an isomorphism of
the ordered graphs. -/
theorem relaxedFlexibleSet_of_embedding {U : Type*} [DecidableEq U] {φ : U → V} {D : OGraph U}
    {D' : OGraph V} (hφ : Function.Injective φ) (hv : D'.verts = D.verts.image φ)
    (hadj : ∀ u ∈ D.verts, ∀ v ∈ D.verts, D'.graph.Adj (φ u) (φ v) ↔ D.graph.Adj u v)
    (hlt : ∀ u ∈ D.verts, ∀ v ∈ D.verts, D'.rank (φ u) < D'.rank (φ v) ↔ D.rank u < D.rank v)
    {free : Set (Start U)} {𝔖 : Set (Start U → List U)} (h : RelaxedFlexibleSet D free 𝔖) :
    ∃ 𝔗, RelaxedFlexibleSet D' (mapStart φ '' free) 𝔗 := by
  have hmem : ∀ v, φ v ∈ D'.verts ↔ v ∈ D.verts := fun v => by
    rw [hv, Finset.mem_image]
    exact ⟨fun ⟨x, hx, e⟩ => hφ e ▸ hx, fun h => ⟨v, h, rfl⟩⟩
  let e₀ : D.Port → D'.Port := fun s => ⟨mapStart φ s.1, (hmem _).2 s.2⟩
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun x y hxy => Subtype.ext (mapStart_injective hφ (congrArg Subtype.val hxy)), ?_⟩
    rintro ⟨⟨v, ε⟩, hx⟩
    have hx' : v ∈ D.verts.image φ := hv ▸ hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx'
    exact ⟨⟨(u, ε), hu⟩, rfl⟩
  let e : D.Port ≃ D'.Port := Equiv.ofBijective e₀ he₀
  let τ : (Start U → List U) → Start V → List V := fun σ =>
    Function.extend (mapStart φ) (fun s => (σ s).map φ) fun _ => []
  have hτ : ∀ σ s, τ σ (mapStart φ s) = (σ s).map φ := fun σ s =>
    (mapStart_injective hφ).extend_apply _ _ s
  have hτ' : ∀ σ, ∀ s : D.Port, τ σ (e s).1 = (σ s.1).map φ := fun σ s => hτ σ s.1
  have hport : ∀ s ∈ D'.starts, ∃ x : D.Port, (e x).1 = s := fun s hs =>
    ⟨e.symm ⟨s, OGraph.mem_starts.1 hs⟩, by rw [Equiv.apply_symm_apply]⟩
  have key : ∀ w : List U, w.IsChain D.graph.Adj → (w.map φ).IsChain D'.graph.Adj := by
    intro w hc
    induction w with
    | nil => exact List.isChain_nil
    | cons a l ih =>
      cases l with
      | nil => exact List.isChain_singleton _
      | cons b l =>
        obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
        obtain ⟨h3, h4⟩ := D.adj_mem h1
        exact List.isChain_cons_cons.2 ⟨(hadj a h3 b h4).2 h1, ih h2⟩
  refine ⟨τ '' 𝔖, ?_, fun M => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    have hσ := h.1 σ hσ
    refine ⟨fun s hs hsf => ?_, fun s hs hsf => ?_, fun u v huv => ?_, fun v hv' => ?_⟩
    · obtain ⟨s, rfl⟩ := hport s hs
      rw [hτ' σ s]
      have harm := hσ.arm s.1 (OGraph.mem_starts.2 s.2) fun h' => hsf ⟨s.1, h', rfl⟩
      have hw := harm.mem_verts s.2
      refine ⟨by rw [List.head?_map, harm.1]; rfl, key _ harm.isChain, harm.nodup.map hφ, ?_⟩
      intro u hu
      rw [← List.map_tail] at hu
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      have h1 := harm.sign x hx
      have h2 := hw x (List.mem_of_mem_tail hx)
      obtain ⟨⟨v, _ | _⟩, hv⟩ := s
      · exact signOK_false.2 ((hlt x h2 v hv).2 (signOK_false.1 h1))
      · exact signOK_true.2 ((hlt v hv x h2).2 (signOK_true.1 h1))
    · obtain ⟨s, rfl⟩ := hport s hs
      rw [hτ' σ s]
      have hsf' : s.1 ∈ free := by
        obtain ⟨t, ht, e'⟩ := hsf
        exact mapStart_injective hφ e' ▸ ht
      obtain ⟨h1, h2, h3⟩ := hσ.path s.1 (OGraph.mem_starts.2 s.2) hsf'
      exact ⟨by rw [List.head?_map, h1]; rfl, key _ h2, h3.map hφ⟩
    · obtain ⟨hu', hv''⟩ := D'.adj_mem huv
      rw [hv] at hu' hv''
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv''
      rw [← hσ.edge_twice x y ((hadj x hx y hy).1 huv), card_starts_filter, card_starts_filter]
      refine (Nat.card_congr (e.subtypeEquiv fun s => ?_)).symm
      rw [hτ' σ s, usesEdge_map hφ]
    · rw [hv] at hv'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv'
      rw [← hσ.term_twice x hx, card_starts_filter, card_starts_filter]
      refine (Nat.card_congr (e.subtypeEquiv fun s => ?_)).symm
      rw [hτ' σ s, List.getLast?_map]
      exact ⟨fun h => by rw [h]; rfl, fun h => Option.map_injective hφ h⟩
  · obtain ⟨σ, hσ, hc⟩ := h.2 (M.map e.symm)
    refine ⟨τ σ, ⟨σ, hσ, rfl⟩, ?_⟩
    rw [sysCloses_iff_famCloses]
    refine (famCloses_map e.symm (t' := fun s : D.Port => ((σ s.1).getLast?).map φ)
      (fun s => ?_) M).1 fun x y => Relation.ReflTransGen.mono (fun a b hab => ?_) x y (hc x y)
    · obtain ⟨s, rfl⟩ := e.surjective s
      rw [Equiv.symm_apply_apply, hτ' σ s, List.getLast?_map]
    · exact hab.imp_left (congrArg (Option.map φ))

/-! ### Appending a four-clique -/

/-- The situation of Lemma `lem:kfour` for induced subgraphs: `W` consists of `D` and four pairwise
adjacent vertices `y, a, b, x`, where `a` and `b` have no neighbours in `D`, some vertex of `D` is
adjacent to `y` and not to `x`, and `z ∈ D` is adjacent to `x` and not to `y`. -/
structure CliqueData (G : SimpleGraph V) (W D : Finset V) (y a b x z : V) : Prop where
  mem_iff : ∀ v, v ∈ W ↔ v = y ∨ v = a ∨ v = b ∨ v = x ∨ v ∈ D
  hy : y ∉ D
  ha : a ∉ D
  hb : b ∉ D
  hx : x ∉ D
  ya : G.Adj y a
  yb : G.Adj y b
  yx : G.Adj y x
  ab : G.Adj a b
  ax : G.Adj a x
  bx : G.Adj b x
  mid : ∀ v ∈ D, ¬ G.Adj v a ∧ ¬ G.Adj v b
  excl : ∃ c ∈ D, G.Adj c y ∧ ¬ G.Adj c x
  hz : z ∈ D
  zx : G.Adj z x
  zy : ¬ G.Adj z y

/-- The order `D, y, a, b, x`, where `D` is ordered by `r` with greatest vertex `z`; the hypothesis is
the conclusion of Lemma `lem:kfour`, with all its order-theoretic assumptions discharged. -/
theorem appendClique_aux {y a b z : V} (H : CliqueData G W D y a b x z) {r : V → ℤ}
    (hr : Set.InjOn r D) (hmax : ∀ v ∈ D, r v ≤ r z)
    (hflex : ∀ (r' : V → ℤ) (hr' : Set.InjOn r' W), (∀ u ∈ D, r' u = r u) →
      let E := OGraph.induce G W r' hr'
      W \ {y, a, b, x} = D → r' y < r' a → r' a < r' b → r' b < r' x →
      (∀ v ∈ E.verts, v ≠ y → v ≠ a → v ≠ b → v ≠ x → E.rank v < E.rank y) →
      IsLastContact E (W \ {y, a, b, x}) y x z → IsFlexible E) :
    HasFlexibleOrderFrom G W x := by
  obtain ⟨r₁, hr₁, e1, l1⟩ := exists_rank_insert hr H.hy
  have ha' : a ∉ insert y D := by simp [H.ha, H.ya.ne']
  obtain ⟨r₂, hr₂, e2, l2⟩ := exists_rank_insert hr₁ ha'
  have hb' : b ∉ insert a (insert y D) := by simp [H.hb, H.yb.ne', H.ab.ne']
  obtain ⟨r₃, hr₃, e3, l3⟩ := exists_rank_insert hr₂ hb'
  have hx' : x ∉ insert b (insert a (insert y D)) := by simp [H.hx, H.yx.ne', H.ax.ne', H.bx.ne']
  obtain ⟨r₄, hr₄, e4, l4⟩ := exists_rank_insert hr₃ hx'
  have hW : insert x (insert b (insert a (insert y D))) = W := by
    ext v; simp only [Finset.mem_insert, H.mem_iff]; tauto
  rw [hW] at hr₄
  have m1 : ∀ {u}, u ∈ D → u ∈ insert y D := fun h => Finset.mem_insert_of_mem h
  have m2 : ∀ {u}, u ∈ insert y D → u ∈ insert a (insert y D) := fun h => Finset.mem_insert_of_mem h
  have m3 : ∀ {u}, u ∈ insert a (insert y D) → u ∈ insert b (insert a (insert y D)) := fun h =>
    Finset.mem_insert_of_mem h
  have hyy : y ∈ insert y D := Finset.mem_insert_self _ _
  have haa : a ∈ insert a (insert y D) := Finset.mem_insert_self _ _
  have hbb : b ∈ insert b (insert a (insert y D)) := Finset.mem_insert_self _ _
  have f : ∀ u ∈ D, r₄ u = r u := fun u hu => by
    rw [e4 u (m3 (m2 (m1 hu))), e3 u (m2 (m1 hu)), e2 u (m1 hu), e1 u hu]
  have g1 : ∀ u ∈ D, r₄ u < r₄ y := fun u hu => by
    rw [e4 u (m3 (m2 (m1 hu))), e3 u (m2 (m1 hu)), e2 u (m1 hu), e4 y (m3 (m2 hyy)), e3 y (m2 hyy),
      e2 y hyy]
    exact l1 u hu
  have g2 : r₄ y < r₄ a := by
    rw [e4 y (m3 (m2 hyy)), e3 y (m2 hyy), e4 a (m3 haa), e3 a haa]; exact l2 y hyy
  have g3 : r₄ a < r₄ b := by
    rw [e4 a (m3 haa), e4 b hbb]; exact l3 a haa
  have g4 : r₄ b < r₄ x := l4 b hbb
  have hT : W \ {y, a, b, x} = D := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, H.mem_iff]
    constructor
    · tauto
    · intro hv
      refine ⟨by tauto, ?_⟩
      rintro (rfl | rfl | rfl | rfl)
      · exact H.hy hv
      · exact H.ha hv
      · exact H.hb hv
      · exact H.hx hv
  refine hasFlexibleOrderFrom_of_greatest (r := r₄) (hr := hr₄) (fun v hv => ?_)
    (hflex r₄ hr₄ f hT g2 g3 g4 (fun v hv h1 h2 h3 h4 => g1 v ?_) ⟨⟨?_, Or.inr ⟨H.zx, ?_, ?_⟩⟩, ?_⟩)
  · rcases (H.mem_iff v).1 hv with rfl | rfl | rfl | rfl | hv
    · exact (g2.trans (g3.trans g4)).le
    · exact (g3.trans g4).le
    · exact g4.le
    · exact le_rfl
    · exact ((g1 v hv).trans (g2.trans (g3.trans g4))).le
  · have := (H.mem_iff v).1 hv; tauto
  · rw [hT]; exact H.hz
  · exact (H.mem_iff z).2 (by simp [H.hz])
  · exact (H.mem_iff x).2 (by simp)
  · rintro c ⟨hc, -⟩ hcz
    rw [hT] at hc
    change r₄ c < r₄ z
    rw [f c hc, f z H.hz]
    exact lt_of_le_of_ne (hmax c hc) fun e => hcz (hr hc H.hz e)

/-- **Lemma `lem:kfour`** for induced subgraphs: `y, a, b, x` are appended to a flexible order of `D`
with greatest vertex `z`. -/
theorem appendClique {y a b z : V} (H : CliqueData G W D y a b x z)
    (hD : HasFlexibleOrderFrom G D z) : HasFlexibleOrderFrom G W x := by
  obtain ⟨r, hr, hmax, hf⟩ := HasFlexibleOrderFrom.exists_greatest hD
  have w1 : y ∈ W := (H.mem_iff y).2 (by simp)
  have w2 : a ∈ W := (H.mem_iff a).2 (by simp)
  have w3 : b ∈ W := (H.mem_iff b).2 (by simp)
  have w4 : x ∈ W := (H.mem_iff x).2 (by simp)
  have w5 : ∀ v ∈ D, v ∈ W := fun v hv => (H.mem_iff v).2 (by simp [hv])
  refine appendClique_aux H hr hmax fun r' hr' he hT g1 g2 g3 htop hlast => ?_
  obtain ⟨c, hc, hcy, hcx⟩ := H.excl
  exact isFlexible_append_four_clique (E := OGraph.induce G W r' hr') w1 w2 w3 w4 g1 g2 g3 htop ⟨H.ya, w1, w2⟩
    ⟨H.yb, w1, w3⟩ ⟨H.yx, w1, w4⟩ ⟨H.ab, w2, w3⟩ ⟨H.ax, w2, w4⟩ ⟨H.bx, w3, w4⟩
    (fun v hv => ⟨fun h => (H.mid v (hT ▸ hv)).1 h.1, fun h => (H.mid v (hT ▸ hv)).2 h.1⟩)
    (isFlexible_sub_of_agree hf he hT _)
    ⟨c, by change c ∈ W \ _; rwa [hT], ⟨hcy, w5 c hc, w1⟩, fun h => hcx h.1⟩ hlast
    ⟨by change z ∈ W \ _; rw [hT]; exact H.hz, ⟨H.zx, w5 z H.hz, w4⟩, fun h => H.zy h.1⟩

end Eppdc.TwoConn
