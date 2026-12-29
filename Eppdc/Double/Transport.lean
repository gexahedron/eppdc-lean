module

public import Eppdc.Double.Check

/-!
# Renaming of the vertices and the reduction of `prop:dense` (iii) to one set of contacts

* `strongDouble_transport`: a strong double system is transported along an isomorphism.
* `dGraph m C`: the graph `D_m(C)` of the paper.
* `DoubleCase m d`: the assertion of the paper for the pair `(m, d)`.
* `denseThree_of_case`: the final step of the proof of `prop:dense` (iii).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Eppdc.Double

open Eppdc.Joining PerfMatching

universe u u'

section Transport

variable {V : Type u} {V' : Type u'} [DecidableEq V] [DecidableEq V'] {φ : V → V'} {W : Finset V}

theorem ec_map (hφ : Set.InjOn φ W) : ∀ {w : List V}, (∀ x ∈ w, x ∈ W) → ∀ {u v : V}, u ∈ W →
    v ∈ W → ec (w.map φ) (φ u) (φ v) = ec w u v
  | [], _, _, _, _, _ => rfl
  | [_], _, _, _, _, _ => rfl
  | a :: b :: l, hw, u, v, hu, hv => by
    have ha := hw a (by simp)
    have hb := hw b (by simp)
    have ih := ec_map hφ (w := b :: l) (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hu hv
    rw [List.map_cons] at ih
    rw [List.map_cons, List.map_cons, ec_cons_cons, ec_cons_cons, ih]
    have e : ∀ x ∈ W, ∀ y ∈ W, (φ x = φ y ↔ x = y) := fun x hx y hy =>
      hφ.eq_iff (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy)
    simp only [e u hu a ha, e v hv b hb, e u hu b hb, e v hv a ha]

theorem lc_map (hφ : Set.InjOn φ W) {w : List V} (hw : ∀ x ∈ w, x ∈ W) {v : V} (hv : v ∈ W) :
    lc (w.map φ) (φ v) = lc w v := by
  unfold lc
  rw [List.getLast?_map]
  cases h : w.getLast? with
  | none => rfl
  | some x =>
    have hx := hw x (List.mem_of_getLast? h)
    simp only [Option.map_some, Option.some.injEq,
      hφ.eq_iff (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hv)]

/-- **Transport of a strong double system** along a map that is an isomorphism of the ordered
graphs. -/
theorem strongDouble_transport {D : OGraph V} {D' : OGraph V'} {v : V}
    {𝔖 : Set (Start V → List V)} (hφ : Set.InjOn φ D.verts) (hv : D'.verts = D.verts.image φ)
    (hadj : ∀ u ∈ D.verts, ∀ w ∈ D.verts, D'.graph.Adj (φ u) (φ w) ↔ D.graph.Adj u w)
    (hlt : ∀ u ∈ D.verts, ∀ w ∈ D.verts, D'.rank (φ u) < D'.rank (φ w) ↔ D.rank u < D.rank w)
    (h : StrongDouble D v 𝔖) : ∃ 𝔖' : Set (Start V' → List V'), StrongDouble D' (φ v) 𝔖' ∧
      ∀ τ ∈ 𝔖', ∃ σ ∈ 𝔖, ∀ s : Start V, s.1 ∈ D.verts → τ (φ s.1, s.2) = (σ s).map φ := by
  classical
  obtain ⟨hvD, hmin, ⟨hrel, hcl⟩, hlen⟩ := h
  have : Nonempty V := ⟨v⟩
  let ψ : V' → V := Function.invFunOn φ D.verts
  have hψ : ∀ u ∈ D.verts, ψ (φ u) = u := fun u hu =>
    hφ.leftInvOn_invFunOn (Finset.mem_coe.2 hu)
  let ren : (Start V → List V) → Start V' → List V' := fun σ s => (σ (ψ s.1, s.2)).map φ
  have hren : ∀ σ (s : Start V), s.1 ∈ D.verts → ren σ (φ s.1, s.2) = (σ s).map φ := by
    intro σ s hs
    simp only [ren, hψ s.1 hs]
  have hmem : ∀ u ∈ D.verts, φ u ∈ D'.verts := fun u hu => by
    rw [hv]; exact Finset.mem_image_of_mem _ hu
  have hmem' : ∀ u' ∈ D'.verts, ∃ u ∈ D.verts, φ u = u' := fun u' hu' => by
    rw [hv] at hu'; exact Finset.mem_image.1 hu'
  have hstarts : D'.starts = D.starts.image (mapStart φ) := by
    ext ⟨t, ε⟩
    rw [OGraph.mem_starts, Finset.mem_image]
    constructor
    · intro ht
      obtain ⟨x, hx, rfl⟩ := hmem' t ht
      exact ⟨(x, ε), OGraph.mem_starts.2 hx, rfl⟩
    · rintro ⟨⟨x, ε'⟩, hx, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact hmem x (OGraph.mem_starts.1 hx)
  have hsum : ∀ f : Start V' → ℕ, ∑ s ∈ D'.starts, f s = ∑ s ∈ D.starts, f (φ s.1, s.2) := by
    intro f
    rw [hstarts, Finset.sum_image]
    · rfl
    · intro x hx y hy e
      exact Prod.ext (hφ (OGraph.mem_starts.1 (Finset.mem_coe.1 hx))
        (OGraph.mem_starts.1 (Finset.mem_coe.1 hy)) (Prod.mk.inj e).1) (Prod.mk.inj e).2
  have key : ∀ w : List V, w.IsChain D.graph.Adj → (∀ u ∈ w, u ∈ D.verts) →
      (w.map φ).IsChain D'.graph.Adj := by
    intro w hc hw
    induction w with
    | nil => exact List.isChain_nil
    | cons a l ih =>
      cases l with
      | nil => exact List.isChain_singleton _
      | cons b l =>
        obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
        exact List.isChain_cons_cons.2 ⟨(hadj a (hw a (by simp)) b (hw b (by simp))).2 h1,
          ih h2 fun u hu => hw u (List.mem_cons_of_mem _ hu)⟩
  refine ⟨ren '' 𝔖, ⟨hmem v hvD, fun u' hu' => ?_, ⟨?_, fun M => ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hmem' u' hu'
    have h1 := hmin u hu
    by_contra h2
    exact absurd ((hlt u hu v hvD).1 (not_le.1 h2)) (not_lt.2 h1)
  · rintro _ ⟨σ, hσ, rfl⟩
    have hr := hrel σ hσ
    have hword : ∀ s : Start V, s.1 ∈ D.verts → ∀ x ∈ σ s, x ∈ D.verts := fun s hs =>
      path_mem_verts (relaxed_isPath hr hs) hs
    have hpath : ∀ s : Start V, s.1 ∈ D.verts →
        ((σ s).map φ).head? = some (φ s.1) ∧ ((σ s).map φ).IsChain D'.graph.Adj ∧
          ((σ s).map φ).Nodup := by
      intro s hs
      obtain ⟨h1, h2, h3⟩ := relaxed_isPath hr hs
      refine ⟨by rw [List.head?_map, h1]; rfl, key _ h2 (hword s hs), ?_⟩
      exact List.Nodup.map_on (fun x hx y hy e => hφ (hword s hs x hx) (hword s hs y hy) e) h3
    refine isRelaxedSystem_of_sums (fun s hs hf => ?_) (fun s hs hf => ?_) (fun a b hab => ?_)
      fun a ha => ?_
    · obtain ⟨t, ε⟩ := s
      obtain ⟨x, hx, rfl⟩ := hmem' t (OGraph.mem_starts.1 hs)
      have hf' : ((x, ε) : Start V) ∉ ({(v, false)} : Set (Start V)) := by
        intro e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact hf rfl
      have harm := hr.arm (x, ε) (OGraph.mem_starts.2 hx) hf'
      rw [hren σ (x, ε) hx]
      obtain ⟨h1, h2, h3⟩ := hpath (x, ε) hx
      refine ⟨h1, h2, h3, fun u hu => ?_⟩
      rw [← List.map_tail] at hu
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
      have h4 := harm.sign y hy
      have h5 := hword _ hx y (List.mem_of_mem_tail hy)
      cases ε
      · exact signOK_false.2 ((hlt y h5 x hx).2 (signOK_false.1 h4))
      · exact signOK_true.2 ((hlt x hx y h5).2 (signOK_true.1 h4))
    · obtain rfl : s = (φ v, false) := hf
      rw [hren σ (v, false) hvD]
      exact hpath (v, false) hvD
    · obtain ⟨ha, hb⟩ := D'.adj_mem hab
      obtain ⟨x, hx, rfl⟩ := hmem' a ha
      obtain ⟨y, hy, rfl⟩ := hmem' b hb
      rw [hsum, ← relaxed_edge_sum hr ((hadj x hx y hy).1 hab)]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := OGraph.mem_starts.1 hs
      rw [hren σ s hs', ec_map hφ (hword s hs') hx hy]
    · obtain ⟨x, hx, rfl⟩ := hmem' a ha
      rw [hsum, ← relaxed_term_sum hr hx]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := OGraph.mem_starts.1 hs
      rw [hren σ s hs', lc_map hφ (hword s hs') hx]
  · let e₀ : D.Port → D'.Port := fun s => ⟨(φ s.1.1, s.1.2), hmem _ s.2⟩
    have he₀ : Function.Bijective e₀ := by
      constructor
      · rintro ⟨⟨x, ε⟩, hx⟩ ⟨⟨y, ε'⟩, hy⟩ hxy
        obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val hxy)
        exact Subtype.ext (Prod.ext (hφ hx hy h1) h2)
      · rintro ⟨⟨t, ε⟩, ht⟩
        obtain ⟨x, hx, rfl⟩ := hmem' t ht
        exact ⟨⟨(x, ε), hx⟩, rfl⟩
    let e : D.Port ≃ D'.Port := Equiv.ofBijective e₀ he₀
    obtain ⟨σ, hσ, hc⟩ := hcl (M.map e.symm)
    refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
    rw [sysCloses_iff_famCloses]
    refine (famCloses_map e.symm (t' := fun s : D.Port => ((σ s.1).getLast?).map φ)
      (fun s => ?_) M).1 fun x y => Relation.ReflTransGen.mono (fun a b hab => ?_) x y (hc x y)
    · obtain ⟨s, rfl⟩ := e.surjective s
      rw [Equiv.symm_apply_apply]
      change _ = (ren σ (φ s.1.1, s.1.2)).getLast?
      rw [hren σ s.1 s.2, List.getLast?_map]
    · exact hab.imp_left (congrArg (Option.map φ))
  · rintro _ ⟨σ, hσ, rfl⟩
    have := hlen σ hσ
    rw [hren σ (v, true) hvD, hren σ (v, false) hvD, List.length_map, List.length_map]
    exact this
  · rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ, hren σ⟩

end Transport

/-- The graph `D_m(C)`: the vertices `2, …, m` form a complete graph, and `1` has the set `C` of
neighbours. -/
def dGraph (m : ℕ) (C : Finset ℕ) : OGraph ℕ :=
  mkGraph 1 m fun u w => decide (u ≠ 1 ∨ w ∈ C)

theorem mem_dGraph {m : ℕ} {C : Finset ℕ} {u : ℕ} : u ∈ (dGraph m C).verts ↔ 1 ≤ u ∧ u ≤ m := by
  rw [dGraph, mem_mkGraph]; omega

/-- The assertion of `prop:dense` (iii) for the pair `(m, d)`, where `m - 1` is the number of
vertices of the clique and `d` is the number of neighbours of `v`: for a suitable set `C` with
`m ∈ C` and `|C| = d` there is a strong double system on `1, {2, …, m}` for `D_m(C)`, with the
additional properties of the paths at `F₁` and `F₂`. -/
def DoubleCase (m d : ℕ) : Prop :=
  ∃ C : Finset ℕ, C ⊆ Finset.Icc 2 m ∧ m ∈ C ∧ C.card = d ∧ ∃ 𝔖 : Set (Start ℕ → List ℕ),
    StrongDouble (dGraph m C) 1 𝔖 ∧ ∀ σ ∈ 𝔖,
      ((d + 1 = m ∨ m = 5) → m ∈ σ (1, true)) ∧
      ((m = 4 ∧ d = 3) → (σ (1, true)).take 2 = [1, 4] ∧ (σ (1, false)).take 2 = [1, 4])

theorem exists_bij {α β : Type*} {s : Finset α} {t : Finset β} (y₀ : β) (h : s.card = t.card) :
    ∃ f : α → β, (∀ x ∈ s, f x ∈ t) ∧ Set.InjOn f s ∧ ∀ y ∈ t, ∃ x ∈ s, f x = y := by
  classical
  let e := Finset.equivOfCardEq h
  refine ⟨fun x => if hx : x ∈ s then (e ⟨x, hx⟩).1 else y₀, fun x hx => ?_, fun x hx y hy hxy => ?_,
    fun y hy => ?_⟩
  · simp only [hx, dite_true]; exact (e ⟨x, hx⟩).2
  · have hx' : x ∈ s := hx
    have hy' : y ∈ s := hy
    simp only [hx', hy', dite_true] at hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  · refine ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, ?_⟩
    simp only [(e.symm ⟨y, hy⟩).2, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- **The final step of the proof of `prop:dense` (iii)**: the assertion for a clique `K` and a
vertex `v` with exactly `d` neighbours in `K` follows from the case `(|K| + 1, d)`. -/
theorem denseThree_of_case {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Finset V) (v r : V) (hvK : v ∉ K) (hK3 : 3 ≤ K.card)
    (hK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) (hr : r ∈ K) (hvr : G.Adj v r)
    (hcase : DoubleCase (K.card + 1) (K.filter (G.Adj v)).card) :
    ∃ (rk : V → ℤ) (hrk : Set.InjOn rk (insert v K : Finset V)) (𝔖 : Set (Start V → List V)),
      (∀ w ∈ K, rk v < rk w) ∧ (∀ w ∈ K, rk w ≤ rk r) ∧
      StrongDouble (OGraph.induce G (insert v K) rk hrk) v 𝔖 ∧
      (((∀ a ∈ K, G.Adj v a) ∨ K.card = 4) → ∀ σ ∈ 𝔖, r ∈ σ (v, true)) ∧
      ((K.card = 3 ∧ ∀ a ∈ K, G.Adj v a) →
        ∀ σ ∈ 𝔖, (σ (v, true)).take 2 = [v, r] ∧ (σ (v, false)).take 2 = [v, r]) := by
  classical
  obtain ⟨C, hC, hmC, hcard, 𝔖, h𝔖, hprop⟩ := hcase
  set m := K.card + 1 with hm
  set N := K.filter (G.Adj v) with hN
  have hrN : r ∈ N := Finset.mem_filter.2 ⟨hr, hvr⟩
  have hNK : N ⊆ K := Finset.filter_subset _ _
  obtain ⟨f, f1, f2, f3⟩ := exists_bij (s := C.erase m) (t := N.erase r) v (by
    rw [Finset.card_erase_of_mem hmC, Finset.card_erase_of_mem hrN, hcard])
  obtain ⟨g, g1, g2, g3⟩ := exists_bij (s := Finset.Icc 2 m \ C) (t := K \ N) v (by
    rw [Finset.card_sdiff_of_subset hC, Finset.card_sdiff_of_subset hNK, hcard, Nat.card_Icc]
    omega)
  let φ : ℕ → V := fun j => if j = 1 then v else if j = m then r else if j ∈ C then f j else g j
  have hm1 : m ≠ 1 := by omega
  have φ1 : φ 1 = v := by simp [φ]
  have φm : φ m = r := by simp [φ, hm1]
  have φC : ∀ j ∈ C, j ≠ m → φ j = f j := fun j hj hjm => by
    have : j ≠ 1 := by have := Finset.mem_Icc.1 (hC hj); omega
    simp [φ, this, hjm, hj]
  have φD : ∀ j ∈ Finset.Icc 2 m \ C, φ j = g j := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hj
    have h3 : j ≠ 1 := by have := Finset.mem_Icc.1 h1; omega
    have h4 : j ≠ m := fun e => h2 (e ▸ hmC)
    simp [φ, h3, h4, h2]
  -- the images
  have cases_j : ∀ j, 1 ≤ j → j ≤ m → j = 1 ∨ j = m ∨ (j ∈ C ∧ j ≠ m) ∨ j ∈ Finset.Icc 2 m \ C := by
    intro j h1 h2
    by_cases e1 : j = 1
    · exact Or.inl e1
    by_cases e2 : j = m
    · exact Or.inr (Or.inl e2)
    by_cases e3 : j ∈ C
    · exact Or.inr (Or.inr (Or.inl ⟨e3, e2⟩))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨by omega, h2⟩, e3⟩)))
  have imC : ∀ j ∈ C, j ≠ m → φ j ∈ N ∧ φ j ≠ r := fun j hj hjm => by
    rw [φC j hj hjm]
    have := Finset.mem_erase.1 (f1 j (Finset.mem_erase.2 ⟨hjm, hj⟩))
    exact ⟨this.2, this.1⟩
  have imD : ∀ j ∈ Finset.Icc 2 m \ C, φ j ∈ K ∧ φ j ∉ N := fun j hj => by
    rw [φD j hj]; exact Finset.mem_sdiff.1 (g1 j hj)
  have imN : ∀ j ∈ C, φ j ∈ N := fun j hj => by
    by_cases e : j = m
    · rw [e, φm]; exact hrN
    · exact (imC j hj e).1
  have imK : ∀ j, 2 ≤ j → j ≤ m → φ j ∈ K := fun j h1 h2 => by
    by_cases e : j ∈ C
    · exact hNK (imN j e)
    · exact (imD j (Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, e⟩)).1
  have hφ : ∀ i, 1 ≤ i → i ≤ m → ∀ j, 1 ≤ j → j ≤ m → φ i = φ j → i = j := by
    intro i hi hi' j hj hj' e
    by_cases i1 : i = 1
    · by_contra hne
      have := imK j (by omega) hj'
      rw [← e, i1, φ1] at this
      exact hvK this
    by_cases j1 : j = 1
    · have := imK i (by omega) hi'
      rw [e, j1, φ1] at this
      exact absurd this hvK
    rcases cases_j i hi hi' with h | h | ⟨h, h'⟩ | h
    · exact absurd h i1
    · rcases cases_j j hj hj' with k | k | ⟨k, k'⟩ | k
      · exact absurd k j1
      · rw [h, k]
      · exact absurd (by rw [← e, h, φm]) (imC j k k').2
      · exact absurd (by rw [← e, h, φm]; exact hrN) (imD j k).2
    · rcases cases_j j hj hj' with k | k | ⟨k, k'⟩ | k
      · exact absurd k j1
      · exact absurd (by rw [e, k, φm]) (imC i h h').2
      · rw [φC i h h', φC j k k'] at e
        exact f2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h', h⟩))
          (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨k', k⟩)) e
      · exact absurd (by rw [← e]; exact (imC i h h').1) (imD j k).2
    · rcases cases_j j hj hj' with k | k | ⟨k, k'⟩ | k
      · exact absurd k j1
      · exact absurd (by rw [e, k, φm]; exact hrN) (imD i h).2
      · exact absurd (by rw [e]; exact (imC j k k').1) (imD i h).2
      · rw [φD i h, φD j k] at e
        exact g2 (Finset.mem_coe.2 h) (Finset.mem_coe.2 k) e
  have hsurj : ∀ w ∈ K, ∃ j, 2 ≤ j ∧ j ≤ m ∧ φ j = w := by
    intro w hw
    by_cases h1 : w = r
    · exact ⟨m, by omega, le_rfl, by rw [φm, h1]⟩
    by_cases h2 : w ∈ N
    · obtain ⟨j, hj, e⟩ := f3 w (Finset.mem_erase.2 ⟨h1, h2⟩)
      obtain ⟨hj1, hj2⟩ := Finset.mem_erase.1 hj
      have := Finset.mem_Icc.1 (hC hj2)
      exact ⟨j, this.1, this.2, by rw [φC j hj2 hj1, e]⟩
    · obtain ⟨j, hj, e⟩ := g3 w (Finset.mem_sdiff.2 ⟨hw, h2⟩)
      have := Finset.mem_Icc.1 (Finset.mem_sdiff.1 hj).1
      exact ⟨j, this.1, this.2, by rw [φD j hj, e]⟩
  have hinj : Set.InjOn φ (dGraph m C).verts := by
    intro i hi j hj e
    have h1 := mem_dGraph.1 (Finset.mem_coe.1 hi)
    have h2 := mem_dGraph.1 (Finset.mem_coe.1 hj)
    exact hφ i h1.1 h1.2 j h2.1 h2.2 e
  let ψ : V → ℕ := Function.invFunOn φ (dGraph m C).verts
  have hψ : ∀ j, 1 ≤ j → j ≤ m → ψ (φ j) = j := fun j h1 h2 =>
    hinj.leftInvOn_invFunOn (Finset.mem_coe.2 (mem_dGraph.2 ⟨h1, h2⟩))
  have hall : ∀ w ∈ insert v K, ∃ j, 1 ≤ j ∧ j ≤ m ∧ φ j = w := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨1, le_rfl, by omega, φ1⟩
    · obtain ⟨j, h1, h2, h3⟩ := hsurj w hw
      exact ⟨j, by omega, h2, h3⟩
  have hrk : Set.InjOn (fun w => (ψ w : ℤ)) (insert v K : Finset V) := by
    intro a ha b hb e
    obtain ⟨i, h1, h2, rfl⟩ := hall a (Finset.mem_coe.1 ha)
    obtain ⟨j, h3, h4, rfl⟩ := hall b (Finset.mem_coe.1 hb)
    have e' : ψ (φ i) = ψ (φ j) := Int.ofNat.inj e
    rw [hψ i h1 h2, hψ j h3 h4] at e'
    rw [e']
  refine Exists.elim (strongDouble_transport (D' := OGraph.induce G (insert v K)
    (fun w => (ψ w : ℤ)) hrk) hinj ?_ ?_ ?_ h𝔖) ?_
  rotate_left 3
  · rintro 𝔖' ⟨h𝔖', hren⟩
    rw [φ1] at h𝔖'
    have w1 : ∀ τ ∈ 𝔖', ∃ σ ∈ 𝔖, τ (v, true) = (σ (1, true)).map φ ∧
        τ (v, false) = (σ (1, false)).map φ := by
      intro τ hτ
      obtain ⟨σ, hσ, h⟩ := hren τ hτ
      have h1 : 1 ∈ (dGraph m C).verts := mem_dGraph.2 ⟨le_rfl, by omega⟩
      have h2 := h (1, true) h1
      have h3 := h (1, false) h1
      rw [φ1] at h2 h3
      exact ⟨σ, hσ, h2, h3⟩
    have hdeg : (∀ a ∈ K, G.Adj v a) → N.card + 1 = m := by
      intro h
      rw [hN, Finset.filter_true_of_mem h]
    refine ⟨fun w => (ψ w : ℤ), hrk, 𝔖', fun w hw => ?_, fun w hw => ?_, h𝔖', ?_, ?_⟩
    · obtain ⟨j, h1, h2, rfl⟩ := hsurj w hw
      dsimp only
      rw [hψ j (by omega) h2, ← φ1, hψ 1 le_rfl (by omega)]
      exact_mod_cast h1
    · obtain ⟨j, h1, h2, rfl⟩ := hsurj w hw
      dsimp only
      rw [hψ j (by omega) h2, ← φm, hψ m (by omega) le_rfl]
      exact_mod_cast h2
    · intro h τ hτ
      obtain ⟨σ, hσ, h1, -⟩ := w1 τ hτ
      rw [h1, ← φm]
      refine List.mem_map_of_mem ((hprop σ hσ).1 ?_)
      rcases h with h | h
      · exact Or.inl (hdeg h)
      · exact Or.inr (by omega)
    · rintro ⟨h, h'⟩ τ hτ
      obtain ⟨σ, hσ, h1, h2⟩ := w1 τ hτ
      have hd := hdeg h'
      obtain ⟨h3, h4⟩ := (hprop σ hσ).2 ⟨by omega, by omega⟩
      have hm4 : m = 4 := by omega
      rw [h1, h2, ← List.map_take, ← List.map_take, h3, h4, ← φm, hm4]
      simp [φ1]
  · change insert v K = _
    ext w
    rw [Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨j, h1, h2, h3⟩ := hall w hw
      exact ⟨j, mem_dGraph.2 ⟨h1, h2⟩, h3⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨h1, h2⟩ := mem_dGraph.1 hj
      by_cases e : j = 1
      · rw [e, φ1]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (imK j (by omega) h2)
  · intro i hi j hj
    obtain ⟨h1, h2⟩ := mem_dGraph.1 hi
    obtain ⟨h3, h4⟩ := mem_dGraph.1 hj
    have hin : ∀ j, 1 ≤ j → j ≤ m → φ j ∈ insert v K := fun j h1 h2 => by
      by_cases e : j = 1
      · rw [e, φ1]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (imK j (by omega) h2)
    have hone : ∀ j, 2 ≤ j → j ≤ m → (G.Adj v (φ j) ↔ j ∈ C) := by
      intro j h1 h2
      constructor
      · intro h
        by_contra hj
        exact (imD j (Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hj⟩)).2
          (Finset.mem_filter.2 ⟨imK j h1 h2, h⟩)
      · intro h
        exact (Finset.mem_filter.1 (imN j h)).2
    change G.Adj (φ i) (φ j) ∧ φ i ∈ insert v K ∧ φ j ∈ insert v K ↔
      i ≠ j ∧ (1 ≤ i ∧ i < 1 + m) ∧ (1 ≤ j ∧ j < 1 + m) ∧
        decide (min i j ≠ 1 ∨ max i j ∈ C) = true
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨h, -, -⟩
      have hij : i ≠ j := fun e => G.loopless.irrefl _ (e ▸ h)
      refine ⟨hij, by omega, by omega, ?_⟩
      by_cases e1 : i = 1
      · subst e1
        rw [φ1] at h
        rw [max_eq_right h3]
        exact Or.inr ((hone j (by omega) h4).1 h)
      by_cases e2 : j = 1
      · subst e2
        rw [φ1] at h
        rw [max_eq_left h1]
        exact Or.inr ((hone i (by omega) h2).1 h.symm)
      · exact Or.inl (by omega)
    · rintro ⟨hij, -, -, h⟩
      refine ⟨?_, hin i h1 h2, hin j h3 h4⟩
      by_cases e1 : i = 1
      · subst e1
        rw [max_eq_right h3, min_eq_left h3] at h
        rw [φ1]
        exact (hone j (by omega) h4).2 (h.resolve_left fun h => h rfl)
      by_cases e2 : j = 1
      · subst e2
        rw [max_eq_left h1, min_eq_right h1] at h
        rw [φ1]
        exact ((hone i (by omega) h2).2 (h.resolve_left fun h => h rfl)).symm
      · exact hK _ (imK i (by omega) h2) _ (imK j (by omega) h4)
          fun e => hij (hφ i h1 h2 j h3 h4 e)
  · intro i hi j hj
    obtain ⟨h1, h2⟩ := mem_dGraph.1 hi
    obtain ⟨h3, h4⟩ := mem_dGraph.1 hj
    change (ψ (φ i) : ℤ) < (ψ (φ j) : ℤ) ↔ (i : ℤ) < (j : ℤ)
    rw [hψ i h1 h2, hψ j h3 h4]

/-- `prop:dense` (iii) follows from the cases `(m, d)` with `m ≥ 4` and `2 ≤ d ≤ m - 1`. -/
theorem denseThreeStatement_of_cases (h : ∀ m d, 4 ≤ m → 2 ≤ d → d + 1 ≤ m → DoubleCase m d) :
    DenseThreeStatement.{u} := by
  classical
  intro V _ G K v r hvK hK3 hK hr hvr ⟨a, ha, har, hva⟩
  refine denseThree_of_case G K v r hvK hK3 hK hr hvr (h _ _ (by omega) ?_ ?_)
  · have : ({a, r} : Finset V) ⊆ K.filter (G.Adj v) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_filter.2 ⟨ha, hva⟩
      · obtain rfl := Finset.mem_singleton.1 hx
        exact Finset.mem_filter.2 ⟨hr, hvr⟩
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair har] at h2
  · have := Finset.card_filter_le K (G.Adj v)
    omega

end Eppdc.Double
