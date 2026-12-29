module

public import Eppdc.Leaf.Four
public import Eppdc.CutsStatements

/-!
# The units of all components, and the placements of `ind:leaf` and `cutsb:edge`

* `comp_unit`: every component of `G - v` that does not contain `x` is a single unit, a fully linked
  double unit or a bare double, unless the graph has the required order by `ind:four` (iii).
* `exists_packs`: the units of all components that do not contain `x`.
* `leafStep`: Proposition `ind:leaf` for `n ≥ 7`.
* `cutEdge`: Proposition `cutsb:edge` for `n ≥ 7`.
-/

@[expose] public section

namespace Eppdc.Leaf

open Eppdc SimpleGraph Joining Branch TwoConn

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {v x : V} {W C K : Finset V}

/-! ### The unit of one component -/

/-- The distinction of the components in the proofs of `ind:leaf` and `cutsb:edge`: `C` has a
flexible order, or it consists of two adjacent vertices, or it is a fully linked unit. -/
theorem CompSetup.cases (S : CompSetup G W x v C) (hdense : DenseThreeStatement.{u})
    (hfull : FourFullStatement)
    (h2 : 2 ≤ C.card → ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    HasFlexibleOrderFrom G W x ∨ (∃ y, HasFlexibleOrderFrom G C y) ∨
      (C.card = 2 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) ∨ ∃ p : Pack G v, p.D = C ∧ p.Full := by
  have hC := S.comp.conn
  have hpos := Finset.card_pos.2 hC.1
  have hlt := S.card_lt
  by_cases h1 : C.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    exact Or.inr (Or.inl ⟨a, order_singleton G a⟩)
  by_cases hc : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b
  · by_cases h3 : C.card = 2
    · exact Or.inr (Or.inr (Or.inl ⟨h3, hc⟩))
    · obtain ⟨p, k1, -, k2⟩ := exists_pack_complete hdense S.hvC (by omega) hc (h2 (by omega))
      exact Or.inr (Or.inr (Or.inr ⟨p, k1, k2⟩))
  have hn : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ¬ G.Adj a b := by
    push Not at hc; exact hc
  rcases Nat.lt_or_ge 4 C.card with h5 | h5
  · exact Or.inr (Or.inl (exists_order_of_not_complete S.ih hC h5 (by omega) hn))
  rcases Nat.eq_or_lt_of_le h5 with h4 | h4
  · rcases four_cases hC h4 hn with ⟨l, hl, s, hs, hls, k1, k2⟩ | ⟨a, b, c, d, hF, h⟩
    · exact Or.inr (Or.inl ⟨l, hasFlexibleOrderFrom_small hC (Or.inr h4) hl hs hls k1 k2⟩)
    · rcases S.four_unit hfull (h2 (by omega)) hF h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
  · obtain ⟨a, ha, b, hb, hab, hnab⟩ := hn
    obtain ⟨_, _, c, hc', rfl, hca, hac⟩ := hC.exists_adj (· = a) ha rfl hb hab.symm
    obtain ⟨_, _, d, hd, rfl, hdb, hbd⟩ := hC.exists_adj (· = b) hb rfl ha hab
    rename_i a' _ b' _
    have hcb : c ≠ b' := by rintro rfl; exact hnab hac
    have hsub : ({a', c, b'} : Finset V) ⊆ C := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have h3 : ({a', c, b'} : Finset V).card = 3 :=
      Finset.card_eq_three.2 ⟨a', c, b', fun e => hca e.symm, hab, hcb, rfl⟩
    have he := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hdc : d = c := by
      have : d ∈ ({a', c, b'} : Finset V) := he ▸ hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | h | h
      · exact absurd hbd.symm hnab
      · exact h
      · exact absurd h hdb
    subst hdc
    obtain ⟨k1, k2, k3, k4⟩ := path_three hac hbd.symm hnab hab
    rw [he] at k1 k2 k3 k4
    exact Or.inr (Or.inl ⟨a', hasFlexibleOrderFrom_small k1 (Or.inl k2) ha hb hab k3 k4⟩)

/-- The units of the proofs of `ind:leaf` and `cutsb:edge`: a single unit, or a double unit that is
fully linked or has two vertices. -/
def Good (p : Pack G v) : Prop := p.k = 1 ∨ (p.k = 2 ∧ (p.Full ∨ p.D.card = 2))

/-- A component with two vertices is a bare double (`branch:bare`). -/
theorem bare_of_card (h2 : C.card = 2) (hc : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b)
    (hv : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    ∃ p : Pack G v, p.D = C ∧ p.k = 2 := by
  obtain ⟨a, ha, b, hb, hab, hva, hvb⟩ := hv
  obtain ⟨p, k1, k2, -⟩ := exists_pack_bare hva hvb (hc a ha b hb hab)
  refine ⟨p, k1.trans (Finset.eq_of_subset_of_card_le ?_ ?_), k2⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  · rw [Finset.card_pair hab, h2]

/-- Every component is a unit, unless the graph has the required order; a single unit is preferred. -/
theorem CompSetup.unit (S : CompSetup G W x v C) (hdense : DenseThreeStatement.{u})
    (hfull : FourFullStatement)
    (h2 : 2 ≤ C.card → ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    HasFlexibleOrderFrom G W x ∨ ∃ p : Pack G v, p.D = C ∧ Good p := by
  rcases S.cases hdense hfull h2 with h | ⟨y, h⟩ | ⟨h, hc⟩ | ⟨p, h, hp⟩
  · exact Or.inl h
  · obtain ⟨p, k1, k2⟩ := exists_pack_single S.hvC (S.comp.exists_adj S.conn S.hv) h
    exact Or.inr ⟨p, k1, Or.inl k2⟩
  · obtain ⟨p, k1, k2⟩ := bare_of_card h hc (h2 h.ge)
    exact Or.inr ⟨p, k1, Or.inr ⟨k2, Or.inr (k1 ▸ h)⟩⟩
  · exact Or.inr ⟨p, h, p.width.imp_right fun k => ⟨k, Or.inl hp⟩⟩

/-- Every component with at least two vertices is a double unit or a fully linked single unit, unless
the graph has the required order. -/
theorem CompSetup.unit_double (S : CompSetup G W x v C) (hdense : DenseThreeStatement.{u})
    (hfull : FourFullStatement) (h2 : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    HasFlexibleOrderFrom G W x ∨ ∃ p : Pack G v, p.D = C ∧ (p.k = 2 ∨ (p.k = 1 ∧ p.Full)) := by
  rcases S.cases hdense hfull (fun _ => h2) with h | ⟨y, h⟩ | ⟨h, hc⟩ | ⟨p, h, hp⟩
  · exact Or.inl h
  · obtain ⟨p, k1, k2⟩ := exists_pack_double S.hvC h2 h
    exact Or.inr ⟨p, k1, Or.inl k2⟩
  · obtain ⟨p, k1, k2⟩ := bare_of_card h hc h2
    exact Or.inr ⟨p, k1, Or.inl k2⟩
  · exact Or.inr ⟨p, h, p.width.symm.imp_right fun k => ⟨k, hp⟩⟩

/-! ### The units of all components -/

/-- A choice of one object for every member of a list, unless `A` holds. -/
theorem exists_list {α β : Type*} {A : Prop} (f : β → α) (Q : β → Prop) :
    ∀ L : List α, (∀ a ∈ L, A ∨ ∃ b, f b = a ∧ Q b) → A ∨ ∃ P : List β, P.map f = L ∧ ∀ b ∈ P, Q b
  | [], _ => Or.inr ⟨[], rfl, by simp⟩
  | a :: L, h => by
    rcases h a (by simp) with h1 | ⟨b, hb, hQ⟩
    · exact Or.inl h1
    rcases exists_list f Q L (fun a ha => h a (List.mem_cons_of_mem _ ha)) with h1 | ⟨P, hP, hQ'⟩
    · exact Or.inl h1
    · refine Or.inr ⟨b :: P, by rw [List.map_cons, hb, hP], ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hQ
      · exact hQ' c hc

/-- The units of the components of `G - v` different from the component `K` of `x`. -/
theorem exists_packs {A : Prop} {Q : Pack G v → Prop} (hv : v ∈ W) (hK : IsComp G (W.erase v) K)
    (h : ∀ C, IsComp G (W.erase v) C → C ≠ K → A ∨ ∃ p : Pack G v, p.D = C ∧ Q p) :
    A ∨ ∃ P : List (Pack G v), (∀ p ∈ P, Q p) ∧ (∀ p ∈ P, IsComp G (W.erase v) p.D ∧ p.D ≠ K) ∧
      ∀ px : Pack G v, px.D = K → Covers G W v (px :: P) := by
  classical
  obtain ⟨L, hL, hL'⟩ := exists_compList G (W.erase v)
  rcases exists_list Pack.D Q (L.filter (· ≠ K)) (fun C hC => by
    have h1 := List.mem_filter.1 hC
    exact h C ((hL' C).1 h1.1) (by simpa using h1.2)) with h1 | ⟨P, hP, hQ⟩
  · exact Or.inl h1
  have hmem : ∀ C, (∃ p ∈ P, p.D = C) ↔ IsComp G (W.erase v) C ∧ C ≠ K := fun C => by
    rw [← List.mem_map, hP, List.mem_filter, hL']; simp
  refine Or.inr ⟨P, hQ, fun p hp => (hmem p.D).1 ⟨p, hp, rfl⟩, fun px hpx => ?_⟩
  have hcomp : ∀ p ∈ px :: P, IsComp G (W.erase v) p.D := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hpx ▸ hK
    · exact ((hmem p.D).1 ⟨p, hp, rfl⟩).1
  have hnd : ((px :: P).map Pack.D).Nodup := by
    rw [List.map_cons, hP, hpx]
    exact List.nodup_cons.2 ⟨fun h => by simp [List.mem_filter] at h, hL.filter _⟩
  refine ⟨(List.pairwise_map.1 hnd).imp_of_mem fun {p q} hp hq hne => ⟨fun t ht ht' => ?_,
    fun t ht w hw htw => ?_⟩, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · exact hne ((hcomp p hp).eq_of_mem (hcomp q hq) ht ht')
  · exact hne ((hcomp p hp).eq_of_mem (hcomp q hq)
      ((hcomp p hp).closed t ht w ((hcomp q hq).sub hw) htw) hw)
  · by_cases e : u = v
    · exact Or.inl e
    · obtain ⟨C, hC, huC⟩ := exists_comp_mem (G := G) (Finset.mem_erase.2 ⟨e, hu⟩)
      by_cases hCK : C = K
      · exact Or.inr ⟨px, by simp, by rw [hpx, ← hCK]; exact huC⟩
      · obtain ⟨p, hp, rfl⟩ := (hmem C).2 ⟨hC, hCK⟩
        exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, huC⟩
  · rintro (rfl | ⟨p, hp, hu⟩)
    · exact hv
    · exact Finset.mem_of_mem_erase ((hcomp p hp).sub hu)

/-! ### Counting places -/

/-- The empty list has no places. -/
theorem places_nil : places ([] : List (Pack G v)) = 0 := rfl

/-- The number of places of a list with a first unit. -/
theorem places_cons (p : Pack G v) (P : List (Pack G v)) : places (p :: P) = p.k + places P := by
  simp [places]

/-- The number of places does not depend on the order of the units. -/
theorem places_perm {P Q : List (Pack G v)} (h : P.Perm Q) : places P = places Q :=
  (h.map _).sum_eq

/-- Every unit has at least one place. -/
theorem length_le_places (P : List (Pack G v)) : P.length ≤ places P := by
  induction P with
  | nil => exact le_rfl
  | cons p P ih => rw [places_cons, List.length_cons]; have := p.width; omega

/-- A member of a list can be moved to the front. -/
theorem exists_front {P : List (Pack G v)} {p : Pack G v} (h : p ∈ P) :
    ∃ P', P.Perm (p :: P') := by
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.1 h
  exact ⟨s ++ t, List.perm_middle⟩

/-- A list of units contains a single unit, or all its units are double. -/
theorem single_or (P : List (Pack G v)) :
    (∃ p P', p.k = 1 ∧ P.Perm (p :: P')) ∨ ((∀ p ∈ P, p.k = 2) ∧ places P = 2 * P.length) := by
  by_cases h : ∃ p ∈ P, p.k = 1
  · obtain ⟨p, hp, h1⟩ := h
    obtain ⟨P', h2⟩ := exists_front hp
    exact Or.inl ⟨p, P', h1, h2⟩
  · have h2 : ∀ p ∈ P, p.k = 2 := fun p hp => p.width.resolve_left fun e => h ⟨p, hp, e⟩
    refine Or.inr ⟨h2, ?_⟩
    clear h
    induction P with
    | nil => rfl
    | cons p P ih =>
      rw [places_cons, List.length_cons, ih fun q hq => h2 q (List.mem_cons_of_mem _ hq),
        h2 p (by simp)]
      omega

/-- A list of units contains a double unit, or all its units are single. -/
theorem double_or (P : List (Pack G v)) :
    (∃ p P', p.k = 2 ∧ P.Perm (p :: P')) ∨ places P = P.length := by
  by_cases h : ∃ p ∈ P, p.k = 2
  · obtain ⟨p, hp, h1⟩ := h
    obtain ⟨P', h2⟩ := exists_front hp
    exact Or.inl ⟨p, P', h1, h2⟩
  · have h2 : ∀ p ∈ P, p.k = 1 := fun p hp => p.width.resolve_right fun e => h ⟨p, hp, e⟩
    refine Or.inr ?_
    clear h
    induction P with
    | nil => rfl
    | cons p P ih =>
      rw [places_cons, List.length_cons, ih fun q hq => h2 q (List.mem_cons_of_mem _ hq),
        h2 p (by simp)]
      omega

/-- The numbers of vertices when there is only one unit besides `px`. -/
theorem Covers.card_two {px p : Pack G v} (H : Covers G W v [px, p]) :
    W.card ≤ 1 + (px.D.card + p.D.card) := by
  have : W ⊆ insert v (px.D ∪ p.D) := fun u hu => by
    have := (H.mem u).1 hu
    simpa using this
  refine (Finset.card_le_card this).trans ((Finset.card_insert_le _ _).trans ?_)
  have := Finset.card_union_le px.D p.D
  omega

/-! ### The placements of `ind:leaf` -/

/-- The placements in the proof of `ind:leaf`: `px` is the single unit `{x}` and `P` is the list of
the units of the components of `J`. -/
theorem place_leaf {px : Pack G v} {P : List (Pack G v)} (hx : IsTop px x) (h1 : px.k = 1)
    (hne : P ≠ []) (H : Covers G W v (px :: P))
    (hone : ∀ p, P = [p] → p.k = 2 → p.Full) : HasFlexibleOrderFrom G W x := by
  obtain ⟨p, P, rfl⟩ := List.exists_cons_of_ne_nil hne
  rcases P with _ | ⟨q, R⟩
  · -- `J` is connected
    rcases p.width with hp | hp
    · exact order_equal (Ls := []) (Rs := [p]) hx H (by simp [places, h1, hp])
    · exact order_one_double (Ls := []) (Rs := []) hx H (by simp [places, h1])
        (by simp [places, hp]) (hone p rfl hp)
  · -- `J` is disconnected
    generalize hP : p :: q :: R = P at *
    have hlen : 2 ≤ P.length := by rw [← hP]; simp
    have hle := length_le_places P
    have perm : ∀ {Q}, P.Perm Q → Covers G W v (px :: Q) := fun h => H.perm (h.cons px)
    rcases Nat.lt_or_ge 4 (places P) with h5 | h5
    · rcases double_or P with ⟨d, P', hd, h2⟩ | h2
      · have h3 := places_perm h2
        rw [places_cons, hd] at h3
        exact order_large (Ls := [d]) (Rs := P') hx (perm h2) (by simp [places, h1, hd]) (by omega)
      · subst hP
        have hp := p.width
        have hq := q.width
        have h3 : places (p :: q :: R) = p.k + (q.k + places R) := by
          rw [places_cons, places_cons]
        have h4 := length_le_places R
        simp only [List.length_cons] at h2
        exact order_large (Ls := [p, q]) (Rs := R) hx H
          (by simp only [places_cons, places_nil]; omega) (by omega)
    · rcases single_or P with ⟨s, P', hs, h2⟩ | ⟨h2, h3⟩
      · have h3 := places_perm h2
        have h6 := h2.length_eq
        have h7 := length_le_places P'
        rw [places_cons, hs] at h3
        rw [List.length_cons] at h6
        have hc : places P' = 1 ∨ places P' = 2 ∨ places P' = 3 := by omega
        rcases hc with hc | hc | hc
        · exact order_one_two (Ls := []) hx (perm h2) (by simp [places, h1])
            (by rw [places_cons, hs, hc]) hs
        · exact order_equal (Ls := [s]) (Rs := P') hx (perm h2)
            (by rw [hc]; simp [places, h1, hs])
        · rcases single_or P' with ⟨t, P'', ht, h8⟩ | ⟨-, h8⟩
          · refine order_two_three (Ls := [s]) (q := t) (Rs := P'') hx
              (perm (h2.trans (h8.cons s))) (by simp [places, h1, hs]) ?_ ht
            rw [← places_perm h8, hc]
          · omega
      · subst hP
        simp only [List.length_cons] at h3
        have hR : R = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hR
        exact order_three_two (p := p) (Rs := [q]) hx H h1 (h2 p (by simp))
          (by simp [places, h2 q (by simp)])

/-- An eligible vertex is different from a cut vertex. -/
theorem ne_of_conn {G : SimpleGraph V} (hx : Conn G (W.erase x)) (hv : ¬ Conn G (W.erase v)) :
    x ≠ v := by
  rintro rfl; exact hv hx

/-- **Proposition `ind:leaf`** for `n ≥ 7`: if every bridge has a side with exactly one vertex and
`x` has exactly one neighbour, then there is a flexible order whose smallest vertex is `x`. -/
theorem leafStep (hdense : DenseThreeStatement.{u}) (hfull : FourFullStatement) :
    LeafStepStatement.{u} := by
  intro V _ G W x hW h7 ⟨hx, hx', _⟩ hb ⟨v, hv, hxv, hux⟩ ih
  have hWc : Conn G W := conn_iff.2 hW
  have hx'' : Conn G (W.erase x) := conn_of_connected hx' (by ext t; simp [and_comm])
  have hK : IsComp G (W.erase v) {x} := by
    refine ⟨by simpa using ⟨hxv.ne, hx⟩, conn_singleton x, fun u hu w hw huw => ?_⟩
    obtain rfl := Finset.mem_singleton.1 hu
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hw
    exact absurd (hux w h2 huw) h1
  have hnot : ∀ {C}, IsComp G (W.erase v) C → C ≠ {x} → x ∉ C := fun hC hne h =>
    hne (hC.eq_of_mem hK h (Finset.mem_singleton_self x))
  rcases exists_packs (A := HasFlexibleOrderFrom G W x) (Q := Good) hv hK fun C hC hne =>
    (CompSetup.unit ⟨hWc, h7, ih, hv, hx, hxv.ne, hx'', hC, hnot hC hne⟩ hdense hfull
      fun h2 => two_neighbours hb hWc hv hC h2 ⟨x, hx, hxv.ne, hnot hC hne⟩)
    with h | ⟨P, hQ, hP, hcov⟩
  · exact h
  obtain ⟨px, k1, k2, k3⟩ := exists_pack_vertex hxv.symm
  have H := hcov px k1
  refine place_leaf k3 k2 ?_ H ?_
  · rintro rfl
    have : W ⊆ {v, x} := fun u hu => by
      have := (H.mem u).1 hu
      simpa [k1] using this
    have := (Finset.card_le_card this).trans Finset.card_le_two
    omega
  · rintro p rfl hp
    rcases hQ p (by simp) with h | ⟨-, h | h⟩
    · omega
    · exact h
    · have := H.card_two
      rw [k1, h, Finset.card_singleton] at this
      omega

/-! ### The placements of `cutsb:edge` -/

/-- Three triangles with a common vertex (`cutsb:three-triangles`). -/
theorem three_triangles (hthree : ThreeTrianglesStatement) {j a b c d : V}
    (hmem : ∀ u, u ∈ W ↔ u = x ∨ u = a ∨ u = c ∨ u = v ∨ u = j ∨ u = b ∨ u = d)
    (vx : G.Adj v x) (vj : G.Adj v j) (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c)
    (vd : G.Adj v d) (xj : G.Adj x j) (ab : G.Adj a b) (cd : G.Adj c d)
    (s1 : ∀ u, u = x ∨ u = j → ∀ w, w = a ∨ w = b ∨ w = c ∨ w = d → u ≠ w ∧ ¬ G.Adj u w)
    (s2 : ∀ u, u = a ∨ u = b → ∀ w, w = c ∨ w = d → u ≠ w ∧ ¬ G.Adj u w) :
    HasFlexibleOrderFrom G W x := by
  let φ : Fin 7 → V := ![x, a, c, v, j, b, d]
  have key : ∀ i j, threeTrianglesSeven.Adj i j ↔ i ≠ j ∧ (i = 3 ∨ j = 3 ∨
      (i, j) ∈ [((0 : Fin 7), (4 : Fin 7)), (4, 0), (1, 5), (5, 1), (2, 6), (6, 2)]) := by
    unfold threeTrianglesSeven
    simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have yes : ∀ {p q : V} {i k : Fin 7}, G.Adj p q → threeTrianglesSeven.Adj i k →
      p ≠ q ∧ (G.Adj p q ↔ threeTrianglesSeven.Adj i k) := fun h h' => ⟨h.ne, iff_of_true h h'⟩
  have no : ∀ {p q : V} {i k : Fin 7}, p ≠ q ∧ ¬ G.Adj p q → ¬ threeTrianglesSeven.Adj i k →
      p ≠ q ∧ (G.Adj p q ↔ threeTrianglesSeven.Adj i k) := fun h h' => ⟨h.1, iff_of_false h.2 h'⟩
  have no' : ∀ {p q : V} {i k : Fin 7}, p ≠ q ∧ ¬ G.Adj p q → ¬ threeTrianglesSeven.Adj i k →
      q ≠ p ∧ (G.Adj q p ↔ threeTrianglesSeven.Adj i k) := fun h h' =>
    ⟨h.1.symm, iff_of_false (fun e => h.2 e.symm) h'⟩
  have hφ : ∀ i k : Fin 7, i < k → φ i ≠ φ k ∧ (G.Adj (φ i) (φ k) ↔ threeTrianglesSeven.Adj i k) := by
    have txa := s1 x (Or.inl rfl) a (Or.inl rfl)
    have txb := s1 x (Or.inl rfl) b (Or.inr (Or.inl rfl))
    have txc := s1 x (Or.inl rfl) c (Or.inr (Or.inr (Or.inl rfl)))
    have txd := s1 x (Or.inl rfl) d (Or.inr (Or.inr (Or.inr rfl)))
    have tja := s1 j (Or.inr rfl) a (Or.inl rfl)
    have tjb := s1 j (Or.inr rfl) b (Or.inr (Or.inl rfl))
    have tjc := s1 j (Or.inr rfl) c (Or.inr (Or.inr (Or.inl rfl)))
    have tjd := s1 j (Or.inr rfl) d (Or.inr (Or.inr (Or.inr rfl)))
    have tac := s2 a (Or.inl rfl) c (Or.inl rfl)
    have tad := s2 a (Or.inl rfl) d (Or.inr rfl)
    have tbc := s2 b (Or.inr rfl) c (Or.inl rfl)
    have tbd := s2 b (Or.inr rfl) d (Or.inr rfl)
    intro i k hik
    fin_cases i <;> fin_cases k <;> first
      | exact absurd hik (by decide)
      | exact yes vx.symm (by rw [key]; decide)
      | exact yes vj (by rw [key]; decide)
      | exact yes va.symm (by rw [key]; decide)
      | exact yes vb (by rw [key]; decide)
      | exact yes vc.symm (by rw [key]; decide)
      | exact yes vd (by rw [key]; decide)
      | exact yes xj (by rw [key]; decide)
      | exact yes ab (by rw [key]; decide)
      | exact yes cd (by rw [key]; decide)
      | exact no txa (by rw [key]; decide)
      | exact no txb (by rw [key]; decide)
      | exact no txc (by rw [key]; decide)
      | exact no txd (by rw [key]; decide)
      | exact no' tja (by rw [key]; decide)
      | exact no tjb (by rw [key]; decide)
      | exact no' tjc (by rw [key]; decide)
      | exact no tjd (by rw [key]; decide)
      | exact no tac (by rw [key]; decide)
      | exact no tad (by rw [key]; decide)
      | exact no' tbc (by rw [key]; decide)
      | exact no tbd (by rw [key]; decide)
  have hinj : Function.Injective φ := by
    intro i k e
    rcases lt_trichotomy i k with h | h | h
    · exact absurd e (hφ i k h).1
    · exact h
    · exact absurd e.symm (hφ k i h).1
  obtain ⟨r, hr, h1, h2⟩ := exists_order_of_embedding (K := natOrder threeTrianglesSeven) (φ := φ)
    (fun i => Finset.mem_univ i) hinj (G := G) (W := W) (fun u => by
      rw [hmem]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [φ])
    (adj_iff_of_lt fun i k hik => (hφ i k hik).2) hthree
  refine ⟨r, hr, fun u hu => ?_, h2⟩
  have hu' : ∃ i, φ i = u := by
    rcases (hmem u).1 hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]
  obtain ⟨i, rfl⟩ := hu'
  have h3 := h1 0
  change r (φ 0) ≤ _
  rw [h3, h1 i]
  change ((0 : ℕ) : ℤ) ≤ ((i : ℕ) : ℤ)
  omega

/-- The placements in the proof of `cutsb:edge`: `py` is the bare double on `Y` and `P` is the list
of the units of the other components.  There remain the cases of one component and of two components
with two vertices. -/
theorem place_edge {py : Pack G v} {P : List (Pack G v)} (hx : IsTop py x) (h1 : py.k = 2)
    (hlen : 2 ≤ P.length) (H : Covers G W v (py :: P)) (hQ : ∀ p ∈ P, Good p)
    (htwo : ∀ p q, P = [p, q] → p.D.card = 2 → q.D.card = 2 → HasFlexibleOrderFrom G W x) :
    HasFlexibleOrderFrom G W x := by
  have hle := length_le_places P
  have perm : ∀ {Q}, P.Perm Q → Covers G W v (py :: Q) := fun h => H.perm (h.cons py)
  rcases Nat.lt_or_ge 2 P.length with h3 | h3
  · -- at least three components
    rcases single_or P with ⟨s, P', hs, h2⟩ | ⟨h2, h4⟩
    · have h4 := places_perm h2
      rw [places_cons, hs] at h4
      rcases Nat.eq_or_lt_of_le (h3.trans_le hle : 3 ≤ places P) with h5 | h5
      · exact order_two_three (Ls := []) hx (perm h2) (by simp [places, h1])
          (by rw [places_cons, hs]; omega) hs
      · exact order_large (Ls := [s]) (Rs := P') hx (perm h2) (by simp [places, h1, hs]) (by omega)
    · obtain ⟨p, P', rfl⟩ := List.exists_cons_of_ne_nil (l := P) (by rintro rfl; simp at h3)
      rw [places_cons, h2 p (by simp)] at h4
      exact order_large (Ls := [p]) (Rs := P') hx H (by simp [places, h1, h2 p (by simp)]) (by omega)
  · -- two components
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 (le_antisymm h3 hlen)
    have hswap : Covers G W v (py :: [q, p]) := perm (List.Perm.swap q p [])
    rcases hQ p (by simp) with hp | ⟨hp, hp'⟩ <;> rcases hQ q (by simp) with hq | ⟨hq, hq'⟩
    · exact order_equal (Ls := []) (Rs := [p, q]) hx H (by simp [places, h1, hp, hq])
    · exact order_two_three (Ls := []) (Rs := [q]) hx H (by simp [places, h1])
        (by simp [places, hp, hq]) hp
    · exact order_two_three (Ls := []) (Rs := [p]) hx hswap (by simp [places, h1])
        (by simp [places, hp, hq]) hq
    · rcases hq' with hq' | hq'
      · exact order_two_four (Ls := []) hx H (by simp [places, h1]) hp hq hq'
      rcases hp' with hp' | hp'
      · exact order_two_four (Ls := []) hx hswap (by simp [places, h1]) hq hp hp'
      · exact htwo p q rfl hp' hq'

/-- A connected set with two vertices, both adjacent to `v`. -/
theorem pair_of_card (h : C.card = 2) (hC : Conn G C)
    (hv : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    ∃ a b, (∀ u, u ∈ C ↔ u = a ∨ u = b) ∧ G.Adj a b ∧ G.Adj v a ∧ G.Adj v b := by
  obtain ⟨a, ha, b, hb, hab, hva, hvb⟩ := hv
  have he : ({a, b} : Finset V) = C := Finset.eq_of_subset_of_card_le (by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption) (by rw [Finset.card_pair hab, h])
  have hm : ∀ u, u ∈ C ↔ u = a ∨ u = b := fun u => by rw [← he]; simp
  obtain ⟨p, hp, q, hq, h1, h2, h3⟩ := hC.exists_adj (· = a) ha rfl hb hab.symm
  have h4 := ((hm q).1 hq).resolve_left h2
  subst h1; subst h4
  exact ⟨p, q, hm, h3, hva, hvb⟩

/-- **Proposition `cutsb:edge`** for `n ≥ 7`: if the component `Y` of `x` in `G - v` has exactly two
vertices, then there is a flexible order with smallest vertex `x`. -/
theorem cutEdge (hdense : DenseThreeStatement.{u}) (hfull : FourFullStatement)
    (hthree : ThreeTrianglesStatement) : CutEdgeStatement.{u} := by
  intro V _ G W x v Y ⟨hW, ih, hb⟩ h7 ⟨hx, hx', _⟩ _ ⟨hv, hcut⟩ ⟨hYW, hvY, hYc, hYcl⟩ hxY hY2
  have hWc : Conn G W := conn_iff.2 hW
  have hx'' : Conn G (W.erase x) := conn_of_connected hx' (by ext t; simp [and_comm])
  have hv'' : ¬ Conn G (W.erase v) := fun h => hcut (h.connected (by ext t; simp [and_comm]))
  have hxv := ne_of_conn hx'' hv''
  have hK : IsComp G (W.erase v) Y :=
    ⟨fun u hu => Finset.mem_erase.2 ⟨fun e => hvY (e ▸ hu), hYW hu⟩, conn_iff.2 hYc,
      fun u hu w hw huw => hYcl u hu w (Finset.mem_erase.1 hw).2 (Finset.mem_erase.1 hw).1 huw⟩
  have hnot : ∀ {C}, IsComp G (W.erase v) C → C ≠ Y → x ∉ C := fun hC hne h =>
    hne (hC.eq_of_mem hK h hxY)
  have hS : ∀ {C}, IsComp G (W.erase v) C → C ≠ Y → CompSetup G W x v C := fun hC hne =>
    ⟨hWc, h7, ih, hv, hx, hxv, hx'', hC, hnot hC hne⟩
  have hN : ∀ {C}, IsComp G (W.erase v) C → C ≠ Y → 2 ≤ C.card →
      ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := fun hC hne h2 =>
    two_neighbours hb hWc hv hC h2 ⟨x, hx, hxv, hnot hC hne⟩
  rcases exists_packs (A := HasFlexibleOrderFrom G W x) (Q := Good) hv hK fun C hC hne =>
    (hS hC hne).unit hdense hfull (hN hC hne) with h | ⟨P, hQ, hP, hcov⟩
  · exact h
  -- the bare double on `Y`
  have hoY : ∃ w ∈ W, w ≠ v ∧ w ∉ Y := by
    by_contra h
    push Not at h
    have : W ⊆ insert v Y := fun u hu => by
      by_cases e : u = v
      · exact Finset.mem_insert.2 (Or.inl e)
      · exact Finset.mem_insert_of_mem (h u hu e)
    have := (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
    omega
  obtain ⟨j, hjY, hjx, vx, vj, xj⟩ : ∃ j, (∀ u, u ∈ Y ↔ u = x ∨ u = j) ∧ j ≠ x ∧ G.Adj v x ∧
      G.Adj v j ∧ G.Adj x j := by
    obtain ⟨a, b, hm, hab, hva, hvb⟩ := pair_of_card hY2 hK.conn
      (two_neighbours hb hWc hv hK hY2.ge hoY)
    rcases (hm x).1 hxY with rfl | rfl
    · exact ⟨b, hm, hab.ne', hva, hvb, hab⟩
    · exact ⟨a, fun u => (hm u).trans or_comm, hab.ne, hvb, hva, hab.symm⟩
  obtain ⟨py, k1, k2, k3⟩ := exists_pack_bare vj vx xj.symm
  have hpy : py.D = Y := by
    rw [k1]; ext u; rw [hjY]; simp [or_comm]
  have H := hcov py hpy
  rcases P with _ | ⟨p, _ | ⟨q, R⟩⟩
  · obtain ⟨w, hw, hwv, hwY⟩ := hoY
    rcases (H.mem w).1 hw with h | ⟨p, hp, h⟩
    · exact absurd h hwv
    · rw [List.mem_singleton.1 hp, hpy] at h; exact absurd h hwY
  · -- one further component
    have hc := H.card_two
    rw [hpy, hY2] at hc
    obtain ⟨hC, hne⟩ := hP p (by simp)
    rcases (hS hC hne).unit_double hdense hfull (hN hC hne (by omega)) with h | ⟨p', hp', h⟩
    · exact h
    have H' : Covers G W v [py, p'] :=
      ⟨by simpa [Sep, hp'] using H.pair, by simpa [hp'] using H.mem⟩
    rcases h with h | ⟨h, hf⟩
    · exact order_equal (Ls := []) (Rs := [p']) k3 H' (by simp [places, k2, h])
    · exact order_double_one (Ls := []) (Rs := []) k3 H' (by simp [places, k2])
        (by simp [places, h]) hf
  · refine place_edge k3 k2 (by simp) H hQ ?_
    rintro p' q' he hp2 hq2
    rw [he] at H hP
    clear he hQ hcov
    obtain ⟨hC, hne⟩ := hP p' (by simp)
    obtain ⟨hC', hne'⟩ := hP q' (by simp)
    obtain ⟨a, b, hm, ab, va, vb⟩ := pair_of_card hp2 hC.conn (hN hC hne hp2.ge)
    obtain ⟨c, d, hm', cd, vc, vd⟩ := pair_of_card hq2 hC'.conn (hN hC' hne' hq2.ge)
    have hpair := H.pair
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hpair
    obtain ⟨⟨s1, s2⟩, s3, -⟩ := hpair
    refine three_triangles hthree (fun u => ?_) vx vj va vb vc vd xj ab cd (fun u hu w hw => ?_)
      (fun u hu w hw => ?_)
    · rw [H.mem]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, hpy,
        hjY, hm, hm']
      tauto
    · have hu' : u ∈ py.D := by rw [hpy, hjY]; exact hu
      rcases hw with hw | hw | hw
      · have hw' : w ∈ p'.D := (hm w).2 (Or.inl hw)
        exact ⟨fun e => s1.1 u hu' (e ▸ hw'), s1.2 u hu' w hw'⟩
      · have hw' : w ∈ p'.D := (hm w).2 (Or.inr hw)
        exact ⟨fun e => s1.1 u hu' (e ▸ hw'), s1.2 u hu' w hw'⟩
      · have hw' : w ∈ q'.D := (hm' w).2 hw
        exact ⟨fun e => s2.1 u hu' (e ▸ hw'), s2.2 u hu' w hw'⟩
    · have hu' : u ∈ p'.D := (hm u).2 hu
      have hw' : w ∈ q'.D := (hm' w).2 hw
      exact ⟨fun e => s3.1 u hu' (e ▸ hw'), s3.2 u hu' w hw'⟩

end Eppdc.Leaf
