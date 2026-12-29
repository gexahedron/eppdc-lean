module

public import Eppdc.Cuts.LeafOrder
public import Eppdc.Branch.Glue

/-!
# Gluing at a cut vertex (Lemma `cuts:glue`)

* `component_conn_sdiff`, `component_exists_nbr`, `component_exists_two_nbrs`: the consequences
  `(C1)` and `(C3)` of the standing assumptions.
* `strongDouble_sameOrder`: a strong double system depends only on the graph and the order.
* `UnitHyp`: one of the hypotheses (i)-(iii) of `cuts:glue`; `UnitHyp.of_glueOrder` moves it to an
  order of the whole graph.
* `cutGlue`: Lemma `cuts:glue`.
-/

@[expose] public section

namespace Eppdc.Cuts

open SimpleGraph Joining TwoConn Branch

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W B D : Finset V} {c d : V} {g : V → ℤ}

/-! ### Components at a cut vertex -/

section Component

variable (hD : IsComponentAt G W c D)
include hD

omit [DecidableEq V] in
/-- The vertex `c` is the only vertex outside `D` with neighbours in `D`. -/
theorem component_eq_of_adj {a b : V} (ha : a ∈ D) (hb : b ∈ W) (hb' : b ∉ D)
    (h : G.Adj a b) : b = c := by
  by_contra e
  exact hb' (hD.2.2.2 a ha b hb e h)

/-- `(C1)`: the graph without the component `D` is connected. -/
theorem component_conn_sdiff (hW : Conn G W) (hc : c ∈ W) : Conn G (W \ D) := by
  refine conn_of_comps (Finset.mem_sdiff.2 ⟨hc, hD.2.1⟩) fun C hC => ?_
  by_contra hcC
  have h1 : IsComp G W C := ⟨hC.sub.trans Finset.sdiff_subset, hC.conn, fun u hu v hv huv => by
    by_cases hvD : v ∈ D
    · have hu' := Finset.mem_sdiff.1 (hC.sub hu)
      exact absurd (component_eq_of_adj hD hvD hu'.1 hu'.2 huv.symm ▸ hu) hcC
    · exact hC.closed u hu v (Finset.mem_sdiff.2 ⟨hv, hvD⟩) huv⟩
  exact hcC (h1.eq_of_conn hW ▸ hc)

omit [DecidableEq V] in
/-- The vertex `c` has a neighbour in the component `D`. -/
theorem component_exists_nbr (hW : Conn G W) (hc : c ∈ W) : ∃ d ∈ D, G.Adj c d := by
  obtain ⟨d, hd⟩ := (conn_iff.2 hD.2.2.1).1
  obtain ⟨u, -, v, hv, h1, h2, h3⟩ := hW.exists_adj (· ∈ D) (hD.1 hd) hd hc hD.2.1
  exact ⟨u, h1, component_eq_of_adj hD h1 hv h2 h3 ▸ h3.symm⟩

/-- `(C3)`: the vertex `c` has at least two neighbours in the component `D`, if `D` and its
complement have at least two vertices. -/
theorem component_exists_two_nbrs (hW : Conn G W) (hb : ¬ HasBigBridge G W) (hc : c ∈ W)
    (h2 : 2 ≤ D.card) (h2' : 2 ≤ (W \ D).card) :
    ∃ d ∈ D, ∃ d' ∈ D, d ≠ d' ∧ G.Adj c d ∧ G.Adj c d' := by
  obtain ⟨d, hd, hcd⟩ := component_exists_nbr hD hW hc
  by_contra hcon
  push Not at hcon
  refine hb ⟨D, d, c, hD.1, hd, hc, hD.2.1, hcd.symm, h2, h2', fun a ha b hb hab => ?_⟩
  obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.1 hb
  obtain rfl := component_eq_of_adj hD ha hb1 hb2 hab
  refine ⟨?_, rfl⟩
  by_contra e
  exact hcon d hd a ha (Ne.symm e) hcd hab.symm

end Component

/-! ### Moving the hypotheses to an order of the whole graph -/

/-- A strong double system depends only on the graph and the order. -/
theorem strongDouble_sameOrder {E E' : OGraph V} {v : V} {𝔖 : Set (Start V → List V)}
    (h : E.SameOrder E') (h𝔖 : StrongDouble E v 𝔖) : StrongDouble E' v 𝔖 := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h𝔖
  refine ⟨h.verts_eq ▸ h1, fun u hu => ?_, ⟨fun σ hσ => ?_, fun M => ?_⟩, h5⟩
  · have hu' : u ∈ E.verts := h.verts_eq ▸ hu
    exact not_lt.1 fun h' => not_lt.2 (h2 u hu') ((h.rank_lt_iff u hu' v h1).2 h')
  · have H := h3 σ hσ
    exact
      { arm := fun s hs hs' => h.isArm_mp (H.arm s (h.starts_eq ▸ hs) hs')
        path := fun s hs hs' => by
          have := H.path s (h.starts_eq ▸ hs) hs'
          exact ⟨this.1, h.graph_eq ▸ this.2.1, this.2.2⟩
        edge_twice := fun u v huv => by
          rw [← h.starts_eq]; exact H.edge_twice u v (h.graph_eq ▸ huv)
        term_twice := fun v hv => by
          rw [← h.starts_eq]; exact H.term_twice v (h.verts_eq ▸ hv) }
  · obtain ⟨σ, hσ, hc⟩ := h4 (M.map h.portEquiv.symm)
    exact ⟨σ, hσ, by simpa using (h.sysCloses_iff _).2 hc⟩

/-- One of the hypotheses (i)-(iii) of Lemma `cuts:glue` for the order `g` of `D`. -/
def UnitHyp (G : SimpleGraph V) (c : V) (D : Finset V) (g : V → ℤ) : Prop :=
  (∃ hg : Set.InjOn g D, IsFlexible (OGraph.induce G D g hg)) ∨
  (∃ hg : Set.InjOn g (insert c D : Finset V), (∀ d ∈ D, g c < g d) ∧
    FlexibleSet (OGraph.induce G (insert c D) g hg)
      {σ | IsSystem (OGraph.induce G (insert c D) g hg) σ ∧ σ (c, true) ≠ [c]}) ∨
  ∃ hg : Set.InjOn g (insert c D : Finset V),
    ∃ 𝔖, StrongDouble (OGraph.induce G (insert c D) g hg) c 𝔖

theorem UnitHyp.injOn (h : UnitHyp G c D g) : Set.InjOn g D := by
  have : (D : Set V) ⊆ (insert c D : Finset V) := fun x hx => Finset.mem_insert_of_mem hx
  rcases h with ⟨hg, -⟩ | ⟨hg, -⟩ | ⟨hg, -⟩
  · exact hg
  · exact hg.mono this
  · exact hg.mono this

/-- Two orders in which `c` is smaller than all vertices of `D` and which agree on `D` agree on
`c, D`. -/
theorem lt_iff_insert {r : V → ℤ} (h1 : ∀ d ∈ D, g c < g d) (h2 : ∀ d ∈ D, r c < r d)
    (h : ∀ a ∈ D, ∀ b ∈ D, (r a < r b ↔ g a < g b)) :
    ∀ a ∈ insert c D, ∀ b ∈ insert c D, (g a < g b ↔ r a < r b) := by
  intro a ha b hb
  rcases Finset.mem_insert.1 ha with e | ha' <;> rcases Finset.mem_insert.1 hb with e' | hb'
  · rw [e, e']; simp
  · rw [e]; exact iff_of_true (h1 b hb') (h2 b hb')
  · rw [e']; exact iff_of_false (h1 a ha').not_gt (h2 a ha').not_gt
  · exact (h a ha' b hb').symm

/-- The hypotheses (i)-(iii) of `cuts:glue` give the hypotheses of `lem:glue` for an order of
`B ∪ D` that agrees with `g` on `D`. -/
theorem UnitHyp.of_glueOrder (h : UnitHyp G c D g) {r : V → ℤ}
    {hr : Set.InjOn r (B ∪ D : Finset V)}
    (hrg : ∀ a ∈ D, ∀ b ∈ D, (r a < r b ↔ g a < g b))
    (H : IsGlueOrder (OGraph.induce G (B ∪ D) r hr) c B D) :
    IsFlexible ((OGraph.induce G (B ∪ D) r hr).sub D H.subset_D) ∨
      (∃ 𝔘, IsFullUnit H.toIsUnion.part c 1 𝔘) ∨ ∃ 𝔖, StrongDouble H.toIsUnion.part c 𝔖 := by
  have hrc : ∀ d ∈ D, r c < r d := H.lt c H.mem
  have hcD : c ∉ D := H.disj c H.mem
  have key : ∀ hg : Set.InjOn g (insert c D : Finset V), (∀ d ∈ D, g c < g d) →
      (OGraph.induce G (insert c D) g hg).SameOrder H.toIsUnion.part := fun hg hgc => by
    have e : H.toIsUnion.part = _ := sub_induce (W := B ∪ D) H.toIsUnion.subset
    rw [e]
    exact sameOrder_induce (lt_iff_insert hgc hrc hrg)
  rcases h with ⟨hg, h⟩ | ⟨hg, hgc, h⟩ | ⟨hg, 𝔖, h⟩
  · left
    rw [sub_induce (W := B ∪ D) H.subset_D]
    exact (sameOrder_induce fun a ha b hb => (hrg a ha b hb).symm).isFlexible_iff.1 h
  · right; left
    have hf : IsFirst (OGraph.induce G (insert c D) g hg) c :=
      ⟨Finset.mem_insert_self _ _, fun u hu => by
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact le_rfl
        · exact (hgc u hu).le⟩
    exact ⟨_, (isFullUnit_of_systems hf h).sameOrder (key hg hgc)⟩
  · right; right
    refine ⟨𝔖, strongDouble_sameOrder (key hg fun d hd => ?_) h⟩
    refine lt_of_le_of_ne (h.2.1 d (Finset.mem_insert_of_mem hd)) fun e => hcD ?_
    rw [hg (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hd) e]
    exact hd

/-! ### The gluing lemma -/

omit [DecidableEq V] in
/-- An order in which the vertices of `D` come last and are ordered by `g`. -/
theorem glueOrder_of [DecidableEq V] {r : V → ℤ} {hr : Set.InjOn r (B ∪ D : Finset V)}
    (hrg : ∀ a ∈ D, ∀ b ∈ D, (r a < r b ↔ g a < g b))
    (H : IsGlueOrder (OGraph.induce G (B ∪ D) r hr) c B D)
    (h : IsFlexible (OGraph.induce G (B ∪ D) r hr)) : GlueOrder G (B ∪ D) D g :=
  ⟨r, hr, h, fun b hb hbD d hd => H.lt b ((Finset.mem_union.1 hb).resolve_right hbD) d hd, hrg⟩

/-- An order of `B ∪ {d}` with greatest vertex `d`, where `d ∈ D` is a neighbour of `c`, is the
graph `B_w` of `lem:glue` and is followed by the order `g` of `D`. -/
theorem exists_glueOrder (hBD : ∀ x ∈ B, x ∉ D) (hc : c ∈ B)
    (hadj : ∀ b ∈ B, ∀ d ∈ D, G.Adj b d → b = c) (hg : Set.InjOn g D) (hd : d ∈ D)
    (hcd : G.Adj c d) {q : V → ℤ} (hq : Set.InjOn q (insert d B : Finset V))
    (hlast : ∀ b ∈ B, q b < q d) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r (B ∪ D : Finset V)),
      IsLastLeafExt (OGraph.induce G (B ∪ D) r hr) (OGraph.induce G (insert d B) q hq) c d B ∧
      (∀ a ∈ D, ∀ b ∈ D, (r a < r b ↔ g a < g b)) ∧
      IsGlueOrder (OGraph.induce G (B ∪ D) r hr) c B D := by
  have hdB : d ∉ B := fun h => hBD d h hd
  refine exists_order_glue (K := OGraph.induce G (insert d B) q hq) (w := d) hBD hc hadj hg
    (fun x => by change x ∈ insert d B ↔ _; rw [Finset.mem_insert, or_comm]) hdB
    (fun a ha b hb => and_iff_left ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩)
    (fun x => ⟨fun h => ?_, ?_⟩) hlast
  · obtain ⟨h1, -, h2⟩ := h
    rcases Finset.mem_insert.1 h2 with rfl | h2
    · exact absurd h1 (G.loopless.irrefl _)
    · exact hadj x h2 d hd h1.symm
  · rintro rfl
    exact ⟨hcd.symm, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hc⟩

/-- Lemma `cuts:glue` if the graph `B` outside the component is not a triangle: the order of `B`
with a leaf comes from `cuts:leaf-order`. -/
theorem glueOrder_of_leafOrder (hBD : ∀ x ∈ B, x ∉ D) (hc : c ∈ B)
    (hadj : ∀ b ∈ B, ∀ d ∈ D, G.Adj b d → b = c) (hd : d ∈ D) (hcd : G.Adj c d)
    (hB : HasFlexibleOrderFrom G (insert d B) d) (h : UnitHyp G c D g) :
    GlueOrder G (B ∪ D) D g := by
  have hdB : d ∉ B := fun h => hBD d h hd
  obtain ⟨q, hq, h1, h2⟩ := HasFlexibleOrderFrom.exists_greatest hB
  obtain ⟨r, hr, L, hrg, H⟩ := exists_glueOrder hBD hc hadj h.injOn hd hcd hq fun b hb =>
    lt_of_le_of_ne (h1 b (Finset.mem_insert_of_mem hb)) fun e => hdB (by
      rwa [← hq (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self _ _) e])
  refine glueOrder_of hrg H (isFlexible_glue H L h2 ?_)
  exact (h.of_glueOrder hrg H).imp_left fun h' =>
    ⟨h', d, hd, hcd, Finset.mem_union_left _ hc, Finset.mem_union_right _ hd⟩

/-- Lemma `cuts:glue` if the graph `B` outside the component is a triangle. -/
theorem glueOrder_of_triangle (hstar : TwoPartStar.{u}) (hBD : ∀ x ∈ B, x ∉ D) (hc : c ∈ B)
    (hadj : ∀ b ∈ B, ∀ d ∈ D, G.Adj b d → b = c) (h3 : B.card = 3)
    (htri : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b)
    (hd : ∃ d ∈ D, ∃ d' ∈ D, d ≠ d' ∧ G.Adj c d ∧ G.Adj c d') (h : UnitHyp G c D g) :
    GlueOrder G (B ∪ D) D g := by
  obtain ⟨d, hd, d', hd', hdd, hcd, hcd'⟩ := hd
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1
    (show (B.erase c).card = 2 by rw [Finset.card_erase_of_mem hc, h3])
  have hmem : ∀ x, x ∈ B ∧ x ≠ c ↔ x = a ∨ x = b := fun x => by
    rw [and_comm, ← Finset.mem_erase, he]; simp
  obtain ⟨haB, hac⟩ := (hmem a).2 (Or.inl rfl)
  obtain ⟨hbB, hbc⟩ := (hmem b).2 (Or.inr rfl)
  obtain rfl : B = {a, b, c} := by
    ext x
    have := hmem x
    by_cases e : x = c
    · simp [e, hc]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hdB : d ∉ ({a, b, c} : Finset V) := fun h => hBD d h hd
  have hda : d ≠ a := fun e => hdB (by simp [e])
  have hdb : d ≠ b := fun e => hdB (by simp [e])
  have hdc : d ≠ c := hcd.ne'
  let q : V → ℤ := fun x => if x = a then 0 else if x = b then 1 else if x = c then 2 else 3
  have qa : q a = 0 := by simp [q]
  have qb : q b = 1 := by simp [q, hab.symm]
  have qc : q c = 2 := by simp [q, hac.symm, hbc.symm]
  have qd : q d = 3 := by simp [q, hda, hdb, hdc]
  have hq : Set.InjOn q (insert d {a, b, c} : Finset V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; omega)
  obtain ⟨r, hr, L, hrg, H⟩ := exists_glueOrder hBD hc hadj h.injOn hd hcd hq fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hB : ∀ {x}, x ∈ ({a, b, c} : Finset V) → x ∈ ({a, b, c} : Finset V) ∪ D := fun h =>
    Finset.mem_union_left _ h
  refine glueOrder_of hrg H (isFlexible_glue_triangle hstar H ⟨htri c hc a haB hac.symm, hB hc,
    hB haB⟩ ⟨htri c hc b hbB hbc.symm, hB hc, hB hbB⟩ ⟨htri a haB b hbB hab, hB haB, hB hbB⟩
    ((L.rank a haB b hbB).1 (show q a < q b by omega))
    ((L.rank b hbB c hc).1 (show q b < q c by omega)) ?_)
  exact (h.of_glueOrder hrg H).imp_left fun h' => ⟨h', d, hd, d', hd', hdd,
    ⟨hcd, hB hc, Finset.mem_union_right _ hd⟩, ⟨hcd', hB hc, Finset.mem_union_right _ hd'⟩⟩

/-- Lemma `cuts:glue` for any of the hypotheses (i)-(iii). -/
theorem glueOrder_of_unitHyp (hstar : TwoPartStar.{u}) (hS : CutSetup G W) (hc : c ∈ W)
    (hD : IsComponentAt G W c D) (hw : ∃ w ∈ W, w ≠ c ∧ w ∉ D) (h2 : 2 ≤ D.card)
    (h : UnitHyp G c D g) : GlueOrder G W D g := by
  have hW : Conn G W := conn_iff.2 hS.connected
  have hK := component_conn_sdiff hD hW hc
  have hcK : c ∈ W \ D := Finset.mem_sdiff.2 ⟨hc, hD.2.1⟩
  have hK2 : 2 ≤ (W \ D).card := by
    obtain ⟨w, hw1, hw2, hw3⟩ := hw
    exact Finset.one_lt_card.2 ⟨w, Finset.mem_sdiff.2 ⟨hw1, hw3⟩, c, hcK, hw2⟩
  have hn : (W \ D).card + 2 ≤ W.card := by
    have := Finset.card_sdiff_add_card_eq_card hD.1; omega
  have hBD : ∀ x ∈ W \ D, x ∉ D := fun x hx => (Finset.mem_sdiff.1 hx).2
  have hadj : ∀ b ∈ W \ D, ∀ d ∈ D, G.Adj b d → b = c := fun b hb d hd hbd =>
    component_eq_of_adj hD hd (Finset.mem_sdiff.1 hb).1 (hBD b hb) hbd.symm
  have hnb := component_exists_two_nbrs hD hW hS.bridges hc h2 hK2
  have key : GlueOrder G (W \ D ∪ D) D g := by
    by_cases htri : (W \ D).card = 3 ∧ ∀ a ∈ W \ D, ∀ b ∈ W \ D, a ≠ b → G.Adj a b
    · exact glueOrder_of_triangle hstar hBD hcK hadj htri.1 htri.2 hnb h
    · obtain ⟨d, hd, -, -, -, hcd, -⟩ := hnb
      exact glueOrder_of_leafOrder hBD hcK hadj hd hcd
        (leafOrder V G (W \ D) d c W.card hS.ih (conn_iff.1 hK) hK2 hn htri
          (fun h' => hBD d h' hd) hcK hcd.symm fun a ha hda => hadj a ha d hd hda.symm) h
  rwa [Finset.sdiff_union_of_subset hD.1] at key

/-- **Lemma `cuts:glue` (Cut gluing).**  Let `c` be a cut vertex and let `D` be a component of the
graph without `c` with at least two vertices.  If (i) the given order of `D` is flexible, or (ii) the
order `c, D` gives a fully linked single unit, or (iii) the order `c, D` is strongly double, then the
whole graph has a flexible order in which the vertices of `D` are greater than all others and appear
in the given order.  The hypothesis `hstar` consists of the two cases of `lem:star` that are used in
`lem:glue` for a triangle. -/
theorem cutGlue (hstar : Branch.TwoPartStar.{u}) : CutGlueStatement.{u} := by
  intro V _ G W c D hS hc hD hw h2
  exact ⟨fun g hg h => glueOrder_of_unitHyp hstar hS hc hD hw h2 (Or.inl ⟨hg, h⟩),
    fun g hg hgc h => glueOrder_of_unitHyp hstar hS hc hD hw h2 (Or.inr (Or.inl ⟨hg, hgc, h⟩)),
    fun g hg h => glueOrder_of_unitHyp hstar hS hc hD hw h2 (Or.inr (Or.inr ⟨hg, h⟩))⟩

end Eppdc.Cuts
