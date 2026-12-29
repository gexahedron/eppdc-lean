module

public import Eppdc.Leaf.Placement
public import Eppdc.Leaf.Components
public import Eppdc.Branch.Constructions
public import Eppdc.Double.Transport

/-!
# The units that a component offers

* `exists_pack_single`, `exists_pack_double`: Lemma `branch:flexible-unit` for a component with a
  flexible order.
* `exists_pack_bare`: the bare double, with a prescribed greatest vertex.
* `exists_pack_strong`: a strong double system gives a fully linked double unit (`lem:expose`).
* `exists_pack_complete`: a complete component with at least three vertices (`prop:dense` (iii)).
* `exists_pack_full_single`: Lemma `branch:single`.
-/

@[expose] public section

namespace Eppdc.Leaf

open Eppdc SimpleGraph Joining Branch TwoConn

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {v x : V} {C : Finset V}

/-- A rank function can be extended by a new smallest vertex. -/
theorem exists_rank_first {r : V → ℤ} (hr : Set.InjOn r C) (hv : v ∉ C) :
    ∃ r' : V → ℤ, Set.InjOn r' (insert v C : Finset V) ∧ (∀ u ∈ C, r' u = r u) ∧
      ∀ u ∈ C, r' v < r' u := by
  obtain ⟨r', h1, h2, h3⟩ := exists_rank_insert (r := fun u => - r u)
    (fun a ha b hb e => hr ha hb (neg_injective e)) hv
  refine ⟨fun u => - r' u, fun a ha b hb e => h1 ha hb (neg_injective e), fun u hu => ?_,
    fun u hu => neg_lt_neg (h3 u hu)⟩
  change - r' u = _
  rw [h2 u hu, neg_neg]

/-- A vertex below all vertices of `C` is the first vertex of `v + C`. -/
theorem isFirst_induce {r : V → ℤ} {hr : Set.InjOn r (insert v C : Finset V)}
    (h : ∀ u ∈ C, r v < r u) : IsFirst (OGraph.induce G (insert v C) r hr) v :=
  ⟨Finset.mem_insert_self _ _, fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact le_rfl
    · exact (h u hu).le⟩

/-- The extension of a flexible order of `C` by the smallest vertex `v`. -/
theorem exists_extension (hv : v ∉ C) {r : V → ℤ} {hr : Set.InjOn r C}
    (h : IsFlexible (OGraph.induce G C r hr)) :
    ∃ (r' : V → ℤ) (hr' : Set.InjOn r' (insert v C : Finset V)), (∀ u ∈ C, r' v < r' u) ∧
      IsFlexible (delVert (OGraph.induce G (insert v C) r' hr') v) := by
  obtain ⟨r', h1, h2, h3⟩ := exists_rank_first hr hv
  exact ⟨r', h1, h3, isFlexible_sub_of_agree h h2 (Finset.erase_insert hv) _⟩

/-- **`branch:flexible-unit` (i)** for a component with a flexible order. -/
theorem exists_pack_single (hv : v ∉ C) (hne : ∃ a ∈ C, G.Adj v a)
    {y : V} (h : HasFlexibleOrderFrom G C y) : ∃ p : Pack G v, p.D = C ∧ p.k = 1 := by
  obtain ⟨r, hr, -, hf⟩ := h
  obtain ⟨r', hr', h1, h2⟩ := exists_extension hv hf
  obtain ⟨a, ha, hva⟩ := hne
  obtain ⟨𝔘, arr, h3⟩ := exists_single_of_isFlexible (isFirst_induce h1) h2
    ⟨a, hva, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ha⟩
  exact ⟨⟨C, 1, r', hr', ⟨a, ha⟩, h1, Or.inl rfl, 𝔘, Or.inl ⟨arr, h3⟩⟩, rfl, rfl⟩

/-- **`branch:flexible-unit` (ii)** for a component with a flexible order and at least two neighbours
of `v`. -/
theorem exists_pack_double (hv : v ∉ C) (hne : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj v a ∧ G.Adj v b)
    {y : V} (h : HasFlexibleOrderFrom G C y) : ∃ p : Pack G v, p.D = C ∧ p.k = 2 := by
  classical
  obtain ⟨r, hr, -, hf⟩ := h
  obtain ⟨r', hr', h1, h2⟩ := exists_extension hv hf
  obtain ⟨a, ha, b, hb, hab, hva, hvb⟩ := hne
  obtain ⟨m, hm, hmin⟩ := ((C.filter (G.Adj v)).erase a).exists_min_image r'
    ⟨b, Finset.mem_erase.2 ⟨hab.symm, Finset.mem_filter.2 ⟨hb, hvb⟩⟩⟩
  obtain ⟨𝔘, h3⟩ := exists_double_of_isFlexible (isFirst_induce h1) h2
    (N₁ := {a}) (N₂ := (C.filter (G.Adj v)).erase a) (fun u => by
      change (G.Adj v u ∧ v ∈ insert v C ∧ u ∈ insert v C) ↔ _
      simp only [Finset.mem_singleton, Finset.mem_erase, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h, -, rfl | hu⟩
        · exact absurd h (G.loopless.irrefl _)
        · by_cases e : u = a
          · exact Or.inl e
          · exact Or.inr ⟨e, hu, h⟩
      · rintro (rfl | ⟨-, hu, h⟩)
        · exact ⟨hva, by simp [ha]⟩
        · exact ⟨h, by simp [hu]⟩) (by simp)
    (Finset.mem_singleton_self a) hm (fun u hu => by rw [Finset.mem_singleton.1 hu]) hmin
  exact ⟨⟨C, 2, r', hr', ⟨a, ha⟩, h1, Or.inr rfl, 𝔘, Or.inl ⟨_, h3⟩⟩, rfl, rfl⟩

/-- **`branch:bare`**: the bare double on an edge `ab` whose ends are adjacent to `v`; `b` is the
greatest vertex. -/
theorem exists_pack_bare {a b : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hab : G.Adj a b) :
    ∃ p : Pack G v, p.D = {a, b} ∧ p.k = 2 ∧ IsTop p b := by
  let r : V → ℤ := fun u => if u = v then 0 else if u = a then 1 else 2
  have r0 : r v = 0 := ite_eq_left rfl
  have r1 : r a = 1 := by simp [r, hva.ne']
  have r2 : r b = 2 := by simp [r, hvb.ne', hab.ne']
  have hr : Set.InjOn r (insert v {a, b} : Finset V) := by
    intro u hu w hw h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> first | rfl | omega
  have h1 : ∀ u ∈ ({a, b} : Finset V), r v < r u := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> omega
  have hB : IsBare (OGraph.induce G (insert v {a, b}) r hr) v a b :=
    { verts := fun u => by
        change u ∈ insert v {a, b} ↔ _
        simp
      adj_a := ⟨hva, by simp, by simp⟩
      adj_b := ⟨hvb, by simp, by simp⟩
      adj_ab := ⟨hab, by simp, by simp⟩
      first := isFirst_induce h1
      lt := by change r a < r b; omega }
  refine ⟨⟨{a, b}, 2, r, hr, ⟨a, by simp⟩, h1, Or.inr rfl, _, Or.inl ⟨_, hB.isFixedUnit⟩⟩, rfl, rfl,
    by simp, fun d hd => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  change r d ≤ r b
  rcases hd with rfl | rfl <;> omega

/-- **`lem:expose`** for a component with a strong double system. -/
theorem exists_pack_strong (hv : v ∉ C) (hne : C.Nonempty) {r : V → ℤ}
    {hr : Set.InjOn r (insert v C : Finset V)}
    (h : ∃ 𝔖, StrongDouble (OGraph.induce G (insert v C) r hr) v 𝔖) :
    ∃ p : Pack G v, p.D = C ∧ p.k = 2 ∧ p.Full := by
  obtain ⟨𝔖, h⟩ := h
  have h1 := isFullUnit_of_strongDouble h
  refine ⟨⟨C, 2, r, hr, hne, fun d hd => ?_, Or.inr rfl, _, Or.inr h1⟩, rfl, rfl, h1⟩
  exact lt_of_le_of_ne (h.2.1 d (Finset.mem_insert_of_mem hd)) fun e =>
    hv (hr (by simp) (by simp [hd]) e ▸ hd)

/-- A complete component with at least three vertices, two of them adjacent to `v`, is a fully linked
double unit (`prop:dense` (iii) and `lem:expose`). -/
theorem exists_pack_complete (hdense : DenseThreeStatement.{u}) (hv : v ∉ C) (h3 : 3 ≤ C.card)
    (hc : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b)
    (hne : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    ∃ p : Pack G v, p.D = C ∧ p.k = 2 ∧ p.Full := by
  obtain ⟨a, ha, b, hb, hab, hva, hvb⟩ := hne
  obtain ⟨rk, hrk, 𝔖, -, -, h, -⟩ := hdense V G C v b hv h3 hc hb hvb ⟨a, ha, hab, hva⟩
  exact exists_pack_strong hv ⟨a, ha⟩ ⟨𝔖, h⟩

/-- **`branch:single`**: a flexible order of `v + C` with smallest vertex `v` such that the arm at
`v⁺` is nontrivial in every system gives a fully linked single unit. -/
theorem exists_pack_full_single (hv : v ∉ C) (hne : C.Nonempty) {r : V → ℤ}
    {hr : Set.InjOn r (insert v C : Finset V)} (h1 : ∀ u ∈ insert v C, r v ≤ r u)
    (h2 : IsFlexible (OGraph.induce G (insert v C) r hr))
    (h3 : ∀ σ, IsSystem (OGraph.induce G (insert v C) r hr) σ → σ (v, true) ≠ [v]) :
    ∃ p : Pack G v, p.D = C ∧ p.k = 1 ∧ p.Full := by
  have hlt : ∀ d ∈ C, r v < r d := fun d hd =>
    lt_of_le_of_ne (h1 d (Finset.mem_insert_of_mem hd)) fun e =>
      hv (hr (by simp) (by simp [hd]) e ▸ hd)
  have h4 := isFullUnit_of_systems (isFirst_induce (G := G) (hr := hr) hlt)
    ⟨fun σ hσ => hσ.1, fun M => let ⟨σ, h5, h6⟩ := h2 M; ⟨σ, ⟨h5, h3 σ h5⟩, h6⟩⟩
  exact ⟨⟨C, 1, r, hr, hne, hlt, Or.inl rfl, _, Or.inr h4⟩, rfl, rfl, h4⟩

/-- A graph with one vertex has a flexible order. -/
theorem order_singleton (G : SimpleGraph V) (a : V) : HasFlexibleOrderFrom G {a} a := by
  refine ⟨fun _ => 0, by simp, fun _ _ => le_rfl, fun M => ?_⟩
  refine ⟨fun s => [s.1], ⟨fun s _ => by simp, fun u w h => ?_, fun u hu => ?_⟩, fun s t => ?_⟩
  · have h1 : u = a := Finset.mem_singleton.1 h.2.1
    have h2 : w = a := Finset.mem_singleton.1 h.2.2
    exact absurd (h1.trans h2.symm) h.1.ne
  · have hu' : u = a := Finset.mem_singleton.1 hu
    subst hu'
    change (Finset.filter _ (({u} : Finset V) ×ˢ (Finset.univ : Finset Bool))).card = 2
    rw [Finset.filter_true_of_mem (by simp)]
    simp
  · refine Relation.ReflTransGen.single (Or.inl ?_)
    have h1 : s.1.1 = a := Finset.mem_singleton.1 s.2
    have h2 : t.1.1 = a := Finset.mem_singleton.1 t.2
    change ([s.1.1] : List V).getLast? = ([t.1.1] : List V).getLast?
    rw [h1, h2]

/-- The single unit on one vertex `a` adjacent to `v`. -/
theorem exists_pack_vertex {a : V} (hva : G.Adj v a) :
    ∃ p : Pack G v, p.D = {a} ∧ p.k = 1 ∧ IsTop p a := by
  obtain ⟨p, h1, h2⟩ := exists_pack_single (v := v) (C := {a})
    (by simpa using hva.ne) ⟨a, by simp, hva⟩ (order_singleton G a)
  refine ⟨p, h1, h2, by simp [h1], fun d hd => ?_⟩
  rw [h1, Finset.mem_singleton] at hd
  rw [hd]

end Eppdc.Leaf
