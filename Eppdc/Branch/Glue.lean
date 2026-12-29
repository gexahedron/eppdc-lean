module

public import Eppdc.Branch.Double

/-!
# Gluing at a cut vertex (Lemma `lem:glue`)

* `GlueUnit H`: the conditions (i)-(iii) of `lem:glue` on the part `v, D`.
* `isFlexible_glue`: the main part of `lem:glue`, for an ordered graph `K = B_w` in which the leaf
  `w` is the greatest vertex.
* `exists_order_glue`: the same for given orders of `B_w` and of `v, D`.
* `isFlexible_glue_triangle`: the last part of `lem:glue`, in which `B` is a triangle.  The paper
  derives it from `lem:star`; the two cases of `lem:star` that are used are the explicit hypothesis
  `TwoPartStar`.
-/

@[expose] public section

namespace Eppdc.Branch

open Eppdc SimpleGraph PerfMatching Joining

universe u

variable {V : Type u} [DecidableEq V] {E K : OGraph V} {v w : V} {B D : Finset V}

/-- The graph of `E` is the union of a graph on `B ∋ v` and a graph on `v + D` that have only the
vertex `v` in common, and `D` comes after `B` in the order of `E`. -/
structure IsGlueOrder (E : OGraph V) (v : V) (B D : Finset V) : Prop extends IsUnion E v B D where
  lt : ∀ b ∈ B, ∀ d ∈ D, E.rank b < E.rank d

namespace IsGlueOrder

variable (H : IsGlueOrder E v B D)
include H

omit [DecidableEq V] in
theorem subset_D : D ⊆ E.verts := fun x hx => (H.verts x).2 (Or.inr hx)

theorem isFirst : IsFirst H.toIsUnion.part v := ⟨Finset.mem_insert_self _ _, fun d hd => by
  rcases Finset.mem_insert.1 hd with rfl | hd
  · exact le_rfl
  · exact (H.lt v H.mem d hd).le⟩

theorem delVert_part : delVert H.toIsUnion.part v = E.sub D H.subset_D := by
  have h : (insert v D).erase v = D := Finset.erase_insert (H.disj v H.mem)
  refine ograph_ext (fun x y => ?_) h rfl
  change (E.graph.Adj x y ∧ x ∈ insert v D ∧ y ∈ insert v D) ∧ x ∈ (insert v D).erase v ∧
    y ∈ (insert v D).erase v ↔ E.graph.Adj x y ∧ x ∈ D ∧ y ∈ D
  rw [h]
  simp only [Finset.mem_insert]; tauto

end IsGlueOrder

/-- The conditions (i)-(iii) of `lem:glue`: the order of `D` is flexible (and `v` has a neighbour in
`D`), or there is a fully linked single unit on `v, D`, or there is a strong double system on
`v, D`. -/
def GlueUnit (H : IsGlueOrder E v B D) : Prop :=
  (IsFlexible (E.sub D H.subset_D) ∧ ∃ d ∈ D, E.graph.Adj v d) ∨
  (∃ 𝔘, IsFullUnit H.toIsUnion.part v 1 𝔘) ∨ ∃ 𝔖, StrongDouble H.toIsUnion.part v 𝔖

/-- `K` is the ordered graph `B_w`: it arises from `B`, in the order of `E`, by adding a leaf `w` at
`v` as the greatest vertex. -/
structure IsLastLeafExt (E K : OGraph V) (v w : V) (B : Finset V) : Prop where
  verts : ∀ x, x ∈ K.verts ↔ x ∈ B ∨ x = w
  notMem : w ∉ B
  adj : ∀ a ∈ B, ∀ b ∈ B, (K.graph.Adj a b ↔ E.graph.Adj a b)
  leaf : IsLeafAt K v w
  rank : ∀ a ∈ B, ∀ b ∈ B, (K.rank a < K.rank b ↔ E.rank a < E.rank b)
  last : ∀ b ∈ B, K.rank b < K.rank w

omit [DecidableEq V] in
theorem IsLastLeafExt.leafExt (L : IsLastLeafExt E K v w B) (H : IsGlueOrder E v B D) :
    IsLeafExt E K v w B D :=
  ⟨L.verts, L.notMem, L.adj, L.leaf, L.rank, fun b hb d hd =>
    iff_of_true (H.lt b hb d hd) (L.last b hb)⟩

/-- **Lemma `lem:glue` (Gluing at a cut vertex).**  Let the graph of `E` be the union of `B` and
`v + D`, where `D` comes last, and let the order of `B_w`, in which the leaf `w` is the greatest
vertex, be flexible.  If (i) the order of `D` is flexible, or (ii) there is a fully linked single unit
on `v, D`, or (iii) there is a strong double system on `v, D`, then the order of `E` is flexible. -/
theorem isFlexible_glue (H : IsGlueOrder E v B D) (L : IsLastLeafExt E K v w B) (hK : IsFlexible K)
    (h : GlueUnit H) : IsFlexible E := by
  have L' := L.leafExt H
  rcases h with ⟨h1, d, hd, hd'⟩ | ⟨𝔘, h𝔘⟩ | ⟨𝔖, h𝔖⟩
  · obtain ⟨𝔘, arr, h𝔘⟩ := exists_single_of_isFlexible H.isFirst (H.delVert_part ▸ h1)
      ⟨d, hd', Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hd⟩
    exact (glue_single H.toIsUnion L' hK (Or.inl ⟨arr, h𝔘⟩)).isFlexible
  · exact (glue_single H.toIsUnion L' hK (Or.inr h𝔘)).isFlexible
  · exact (glue_double H.toIsUnion L' L.last hK (isFullUnit_of_strongDouble h𝔖)).isFlexible

/-- The remark after the proof of `lem:glue`, for a strong double system: the arms at the starts of
`D` begin with the paths of a member of the strong double system. -/
theorem flexibleSet_glue_strongDouble (H : IsGlueOrder E v B D) (L : IsLastLeafExt E K v w B)
    (hK : IsFlexible K) {𝔖 : Set (Start V → List V)} (h : StrongDouble H.toIsUnion.part v 𝔖) :
    FlexibleSet E {σ | IsSystem E σ ∧ ∃ ρ ∈ 𝔖, ∀ s : Start V, s.1 ∈ D → ρ s <+: σ s} := by
  have h1 := glue_double H.toIsUnion (L.leafExt H) L.last hK (isFullUnit_of_strongDouble h)
  refine flexibleSet_mono h1 ?_ fun σ hσ => hσ.1
  rintro σ ⟨h2, _, ⟨ρ, hρ, rfl⟩, h3⟩
  exact ⟨h2, ρ, hρ, h3⟩

/-- The remark after the proof of `lem:glue`, for nontrivial arms: if all members of the unit have a
nontrivial path at a start `s` of `D`, then the order remains flexible when the arm at `s` is required
to be nontrivial. -/
theorem flexibleSet_nontrivial_of_extends {k : ℕ} {𝔘 : Set (Start V ⊕ Fin k → List V)}
    (h : FlexibleSet E (Extends E D 𝔘)) {s : Start V} (hs : s.1 ∈ D)
    (hU : ∀ U ∈ 𝔘, 2 ≤ (U (Sum.inl s)).length) :
    FlexibleSet E {σ | IsSystem E σ ∧ 2 ≤ (σ s).length} :=
  flexibleSet_mono h (fun _ ⟨h1, U, hU', h2⟩ => ⟨h1, (hU U hU').trans (h2 s hs).length_le⟩)
    fun _ hσ => hσ.1

/-- **Lemma `lem:glue`, for given orders.**  Let the graph `Γ` on `B ∪ D` be the union of `B` and
`v + D`, let `K = B_w` be an ordered graph in which the leaf `w` is the greatest vertex,
and let `g` be an order of `D`.  Then there is an order `r` of `B ∪ D` in
which `B` has the order of `B_w` and is followed by `D` in the order `g`, and `isFlexible_glue` applies
to it. -/
theorem exists_order_glue {Γ : SimpleGraph V} (hBD : ∀ x ∈ B, x ∉ D) (hv : v ∈ B)
    (hΓ : ∀ b ∈ B, ∀ d ∈ D, Γ.Adj b d → b = v) {g : V → ℤ} (hg : Set.InjOn g D)
    (hK1 : ∀ x, x ∈ K.verts ↔ x ∈ B ∨ x = w) (hw : w ∉ B)
    (hK2 : ∀ a ∈ B, ∀ b ∈ B, (K.graph.Adj a b ↔ Γ.Adj a b)) (hK3 : IsLeafAt K v w)
    (hK4 : ∀ b ∈ B, K.rank b < K.rank w) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r (B ∪ D : Finset V)),
      IsLastLeafExt (OGraph.induce Γ (B ∪ D) r hr) K v w B ∧
      (∀ a ∈ D, ∀ b ∈ D, (r a < r b ↔ g a < g b)) ∧
      IsGlueOrder (OGraph.induce Γ (B ∪ D) r hr) v B D := by
  have hB : ∀ {x}, x ∈ B → x ∈ K.verts := fun h => (hK1 _).2 (Or.inl h)
  obtain ⟨r, r1, r2, r3, r4⟩ := exists_replace_rank (B := B) (D := D) (w := w) (f := K.rank) (g := g)
    (fun a ha b hb e => K.rank_injOn (hB ha) (hB hb) e) (fun a ha => (hK4 a ha).ne) hg hBD
  refine ⟨r, fun a ha b hb e => r1 a (Finset.mem_union.1 ha) b (Finset.mem_union.1 hb) e,
    ⟨hK1, hw, fun a ha b hb => ?_, hK3, fun a ha b hb => (r2 a ha b hb).symm, hK4⟩, r3,
    ⟨⟨fun x => Finset.mem_union, hBD, hv, fun a ha d hd h => hΓ a ha d hd h.1⟩, fun b hb d hd =>
      (r4 b hb d hd).2 (hK4 b hb)⟩⟩
  rw [hK2 a ha b hb]
  exact (and_iff_left ⟨Finset.mem_union_left _ ha, Finset.mem_union_left _ hb⟩).symm

/-! ### A triangle -/

/-- The two cases of `lem:star` that are used for a triangle in `lem:glue`: an arrangement with one
double unit on the left of `v`, on the set `L`, and one unit on the right, on the set `R`, which is
double (case (i) with `l = r = 2`) or single and fully linked (the reverse of case (iii)). -/
def TwoPartStar : Prop :=
  ∀ (V : Type u) [DecidableEq V] (E : OGraph V) (v : V) (L R : Finset V)
    (hL : insert v L ⊆ E.verts) (hR : insert v R ⊆ E.verts)
    (𝔘 : Set (Start V ⊕ Fin 2 → List V)),
    (∀ x, x ∈ E.verts ↔ x = v ∨ x ∈ L ∨ x ∈ R) → L.Nonempty → R.Nonempty → (∀ x ∈ L, x ∉ R) →
    (∀ x ∈ L, ∀ y ∈ R, ¬ E.graph.Adj x y) → (∀ x ∈ L, E.rank x < E.rank v) →
    (∀ y ∈ R, E.rank v < E.rank y) → UnitOn (E.sub (insert v L) hL) v 2 𝔘 →
    ((∃ 𝔙, UnitOn (E.sub (insert v R) hR) v 2 𝔙) ∨ ∃ 𝔙, IsFullUnit (E.sub (insert v R) hR) v 1 𝔙) →
    IsFlexible E

/-- **The last part of `lem:glue`.**  If `B` is a triangle on `a, b, v`, then the order `a, b, v`
followed by `D` is flexible if (ii) or (iii) holds, or if (i) holds and `v` has at least two
neighbours in `D`.  The hypothesis `hstar` consists of the two cases of `lem:star` from which the paper
derives this. -/
theorem isFlexible_glue_triangle (hstar : TwoPartStar.{u}) {a b : V}
    (H : IsGlueOrder E v {a, b, v} D) (hva : E.graph.Adj v a) (hvb : E.graph.Adj v b)
    (hab : E.graph.Adj a b) (h1 : E.rank a < E.rank b) (h2 : E.rank b < E.rank v)
    (h : (IsFlexible (E.sub D H.subset_D) ∧
        ∃ d ∈ D, ∃ d' ∈ D, d ≠ d' ∧ E.graph.Adj v d ∧ E.graph.Adj v d') ∨
      (∃ 𝔘, IsFullUnit H.toIsUnion.part v 1 𝔘) ∨ ∃ 𝔖, StrongDouble H.toIsUnion.part v 𝔖) :
    IsFlexible E := by
  have hL : insert v ({a, b} : Finset V) ⊆ E.verts := fun x hx => (H.verts x).2 (Or.inl (by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))
  -- the bare double on the left
  have hbare : IsBare (E.sub (insert v {a, b}) hL).reverse v b a :=
    { verts := fun u => by
        change u ∈ insert v ({a, b} : Finset V) ↔ _
        simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      adj_a := ⟨hvb, by simp, by simp⟩
      adj_b := ⟨hva, by simp, by simp⟩
      adj_ab := ⟨hab.symm, by simp, by simp⟩
      first := ⟨Finset.mem_insert_self _ _, fun u hu => by
        change -E.rank v ≤ -E.rank u
        have hu : u ∈ insert v ({a, b} : Finset V) := hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> omega⟩
      lt := by change -E.rank b < -E.rank a; omega }
  have hleft := UnitOn.reverse (Or.inl ⟨_, hbare.isFixedUnit⟩)
  rw [OGraph.reverse_reverse] at hleft
  have hDne : ∀ {k} {𝔘}, UnitOn H.toIsUnion.part v (k + 1) 𝔘 → D.Nonempty := fun {k 𝔘} h => by
    obtain ⟨U, hU⟩ := h.nonempty
    obtain ⟨arr, harr⟩ := (h.isUnitSystem U hU).exists_arrivals
    exact ⟨_, H.toIsUnion.mem_part.1 (harr.mem 0)⟩
  -- the unit on the right
  have hright : (∃ 𝔙, UnitOn H.toIsUnion.part v 2 𝔙) ∨ ∃ 𝔙, IsFullUnit H.toIsUnion.part v 1 𝔙 := by
    rcases h with ⟨h3, d, hd, d', hd', hne, hvd, hvd'⟩ | h | ⟨𝔖, h𝔖⟩
    · left
      classical
      let N := D.filter fun x => E.graph.Adj v x
      have hN : ∀ x, H.toIsUnion.part.graph.Adj v x ↔ x ∈ N := fun x => by
        rw [Finset.mem_filter, sub_adj]
        constructor
        · rintro ⟨h4, -, h5⟩
          exact ⟨(Finset.mem_insert.1 h5).resolve_left h4.ne', h4⟩
        · exact fun h => ⟨h.2, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h.1⟩
      have hd1 : d ∈ N := Finset.mem_filter.2 ⟨hd, hvd⟩
      have hd1' : d' ∈ N := Finset.mem_filter.2 ⟨hd', hvd'⟩
      obtain ⟨m, hm, hm'⟩ := Finset.exists_min_image (N.erase d) E.rank
        ⟨d', Finset.mem_erase.2 ⟨hne.symm, hd1'⟩⟩
      obtain ⟨𝔘, h𝔘⟩ := exists_double_of_isFlexible H.isFirst (H.delVert_part ▸ h3)
        (N₁ := {d}) (N₂ := N.erase d) (fun x => by
          rw [hN, Finset.mem_singleton, Finset.mem_erase]
          constructor
          · intro h; by_cases h' : x = d
            · exact Or.inl h'
            · exact Or.inr ⟨h', h⟩
          · rintro (rfl | h)
            · exact hd1
            · exact h.2) (by simp) (Finset.mem_singleton_self d) hm
        (fun x hx => by rw [Finset.mem_singleton.1 hx]) hm'
      exact ⟨𝔘, Or.inl ⟨_, h𝔘⟩⟩
    · exact Or.inr h
    · exact Or.inl ⟨_, Or.inr (isFullUnit_of_strongDouble h𝔖)⟩
  have hRne : D.Nonempty := by
    rcases hright with ⟨𝔙, h⟩ | ⟨𝔙, h⟩
    · exact hDne h
    · exact hDne (Or.inr h)
  have hB : ∀ x ∈ ({a, b} : Finset V), x ∈ ({a, b, v} : Finset V) := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  refine hstar V E v {a, b} D hL H.toIsUnion.subset _ (fun x => ?_) ⟨a, by simp⟩ hRne
    (fun x hx => H.disj x (hB x hx)) (fun x hx y hy hxy => ?_) (fun x hx => ?_)
    (fun y hy => H.lt v H.mem y hy) hleft hright
  · rw [H.verts x]
    simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · have h4 := H.adj x (hB x hx) y hy hxy
    subst h4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hva.ne rfl
    · exact hvb.ne rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega

end Eppdc.Branch
