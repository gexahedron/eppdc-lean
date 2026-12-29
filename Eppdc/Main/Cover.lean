module

public import Eppdc.Main.Words

/-!
# From systems to covers (`lem:cover`)
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

variable {V : Type u}

theorem UsesEdge.mem {w : List V} {a b : V} (h : UsesEdge w a b) : a ∈ w ∧ b ∈ w := by
  rcases h with h | h
  · exact ⟨(List.of_mem_zip h).1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩
  · exact ⟨List.mem_of_mem_tail (List.of_mem_zip h).2, (List.of_mem_zip h).1⟩

/-- An arm is its origin followed by vertices on the prescribed side. -/
theorem IsArm.exists_eq {D : OGraph V} {s : Start V} {w : List V} (h : IsArm D s w) :
    ∃ t, w = s.1 :: t ∧ s.1 ∉ t ∧ t.Nodup ∧ ∀ u ∈ t, SignOK D s u := by
  obtain ⟨h1, -, h3, h4⟩ := h
  cases w with
  | nil => simp at h1
  | cons a t =>
    obtain rfl : a = s.1 := by simpa using h1
    exact ⟨t, rfl, (List.nodup_cons.1 h3).1, (List.nodup_cons.1 h3).2, h4⟩

/-- The two arms at a vertex have only this vertex in common. -/
theorem IsArm.eq_of_mem_of_mem {D : OGraph V} {v u : V} {w w' : List V}
    (h : IsArm D (v, false) w) (h' : IsArm D (v, true) w') (hu : u ∈ w) (hu' : u ∈ w') :
    u = v := by
  obtain ⟨t, rfl, -, -, ht⟩ := h.exists_eq
  obtain ⟨t', rfl, -, -, ht'⟩ := h'.exists_eq
  by_contra hne
  have h1 := ht u ((List.mem_cons.1 hu).resolve_left hne)
  have h2 := ht' u ((List.mem_cons.1 hu').resolve_left hne)
  simp only [SignOK, Bool.false_eq_true, ite_false, ite_true] at h1 h2
  exact lt_asymm h1 h2

/-- `lem:cover`: a system on the whole graph whose terminal matching closes `M₀` gives an
Eulerian perfect path double cover indexed by the vertices. -/
theorem exists_eulerian_of_system {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : V → ℤ) (hr : Function.Injective r) (σ : Start V → List V)
    (hσ : IsSystem (OGraph.ofGraph G r hr) σ)
    (hc : SysCloses (OGraph.ofGraph G r hr) σ (OGraph.flipMatching _)) :
    ∃ P : PathFamily G V, P.IsPPDC ∧ P.IsEulerian := by
  have hstarts : (OGraph.ofGraph G r hr).starts = Finset.univ := by
    ext s; simp [OGraph.starts, OGraph.ofGraph]
  have harm : ∀ s, IsArm (OGraph.ofGraph G r hr) s (σ s) := fun s =>
    hσ.arm s (by rw [hstarts]; exact Finset.mem_univ s)
  have hlast : ∀ s, ∃ b, (σ s).getLast? = some b := by
    intro s
    obtain ⟨t, ht, -⟩ := (harm s).exists_eq
    exact ⟨_, by rw [ht]; exact List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)⟩
  choose T hT using hlast
  choose p hp using fun s => exists_walk_of_word (G := G) (σ s) s.1 (T s) (harm s).1 (hT s)
    (harm s).2.1
  let P : PathFamily G V :=
    { fst := fun v => T (v, false)
      lst := fun v => T (v, true)
      walk := fun v => (p (v, false)).reverse.append (p (v, true))
      isPath := fun v => by
        rw [Walk.isPath_def, Walk.support_append, Walk.support_reverse, hp, hp,
          List.nodup_append]
        refine ⟨List.nodup_reverse.2 (harm _).2.2.1, (harm _).2.2.1.sublist (List.tail_sublist _),
          ?_⟩
        rintro a ha b hb rfl
        have h1 := (harm (v, false)).eq_of_mem_of_mem (harm (v, true)) (List.mem_reverse.1 ha)
          (List.mem_of_mem_tail hb)
        obtain ⟨t, ht, ht', -⟩ := (harm (v, true)).exists_eq
        rw [ht] at hb
        exact ht' (h1 ▸ hb) }
  have hend : ∀ x : V × Bool, P.endVert x = T x := by
    rintro ⟨v, b⟩; cases b <;> rfl
  have hedge : ∀ v a b, s(a, b) ∈ (P.walk v).edges ↔ ∃ c, UsesEdge (σ (v, c)) a b := by
    intro v a b
    change s(a, b) ∈ ((p (v, false)).reverse.append (p (v, true))).edges ↔ _
    rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse,
      mem_edges_iff_usesEdge, mem_edges_iff_usesEdge, hp, hp]
    simp
  have hP : P.IsPPDC := by
    constructor
    · intro e
      induction e with
      | _ a b =>
        intro hab
        have hab : G.Adj a b := hab
        have h2 := hσ.edge_twice a b hab
        rw [hstarts] at h2
        rw [← h2]
        symm
        refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
        · rintro ⟨v, c⟩ hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          exact (hedge v a b).2 ⟨c, hs⟩
        · rintro ⟨v, c⟩ hs ⟨v', c'⟩ hs' (rfl : v = v')
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
          have key : UsesEdge (σ (v, false)) a b → UsesEdge (σ (v, true)) a b → False := by
            intro h h'
            have h1 := (harm (v, false)).eq_of_mem_of_mem (harm (v, true)) h.mem.1 h'.mem.1
            have h2 := (harm (v, false)).eq_of_mem_of_mem (harm (v, true)) h.mem.2 h'.mem.2
            exact hab.ne (h1.trans h2.symm)
          cases c <;> cases c'
          · rfl
          · exact (key hs hs').elim
          · exact (key hs' hs).elim
          · rfl
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          obtain ⟨c, hc⟩ := (hedge v a b).1 hv
          exact ⟨(v, c), by simpa using hc, rfl⟩
    · intro v
      have h2 := hσ.term_twice v (Finset.mem_univ v)
      rw [hstarts] at h2
      rw [← h2]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hend, hT, Option.some.injEq]
  refine ⟨P, hP, P.isEulerian_of_connected hP fun x y => ?_⟩
  refine Relation.ReflTransGen.lift (fun s : (OGraph.ofGraph G r hr).Port => s.1) ?_ _ _
    (hc ⟨x, Finset.mem_univ _⟩ ⟨y, Finset.mem_univ _⟩)
  rintro a b (h | h)
  · left
    rw [hT, hT, Option.some.injEq] at h
    rw [hend, hend, h]
  · right
    rw [h]
    rfl

end Eppdc
