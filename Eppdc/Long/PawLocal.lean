module

public import Eppdc.Long.PawTable

/-!
# Local systems in the proof of Lemma `lem:paw`

* `PawSetup E x s v t J`: the ordered graph `G*` of the lemma.
* `LocalSys`: local systems; `LocalSys.exists_system` turns a local system into a system on `G*`.
* `LocalSys.swap`: exchanging two final parts.
* `exists_join`: the first construction, with the steps that it adds.
-/

@[expose] public section

namespace Eppdc.Long

open SimpleGraph Joining PerfMatching

universe u

variable {V : Type u} [DecidableEq V] {E : OGraph V} {x s v t : V} {J : Finset V}

/-- The ordered graph `G*` of Lemma `lem:paw`, in the order `x, s, v, t, J`. -/
structure PawSetup (E : OGraph V) (x s v t : V) (J : Finset V) : Prop where
  verts : ∀ y, y ∈ E.verts ↔ y = x ∨ y = s ∨ y = v ∨ y = t ∨ y ∈ J
  xs : E.rank x < E.rank s
  sv : E.rank s < E.rank v
  vt : E.rank v < E.rank t
  tJ : ∀ j ∈ J, E.rank t < E.rank j
  axv : E.graph.Adj x v
  asv : E.graph.Adj s v
  avt : E.graph.Adj v t
  ast : E.graph.Adj s t
  nxs : ¬ E.graph.Adj x s
  nxt : ¬ E.graph.Adj x t
  nJ : ∀ j ∈ J, ¬ E.graph.Adj s j ∧ ¬ E.graph.Adj t j

/-- The vertices of the paw `P`. -/
abbrev four (x s v t : V) : Finset V := {x, s, v, t}

namespace PawSetup

variable (H : PawSetup E x s v t J)

include H

theorem greatest : IsGreatestNbr E (four x s v t) J v where
  verts_eq := by ext y; rw [H.verts]; simp
  lt := by
    have h1 := H.xs; have h2 := H.sv; have h3 := H.vt
    intro w hw j hj
    have h4 := H.tJ j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> omega
  mem := by simp
  le := by
    have h1 := H.xs; have h2 := H.sv
    intro w hw j hj hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact le_rfl
    · exact absurd hadj (H.nJ j hj).2

theorem cross {a b : V} (h : (crossGraph E (four x s v t) J v).Adj a b) :
    (a = x ∧ b ∈ J) ∨ (b = x ∧ a ∈ J) := by
  have key : ∀ a b, E.graph.Adj a b → a ∈ four x s v t → a ≠ v → b ∈ J → a = x := by
    intro a b hab ha hv hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hab (H.nJ b hb).1
    · exact absurd rfl hv
    · exact absurd hab (H.nJ b hb).2
  rcases h with ⟨hab, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
  · exact Or.inl ⟨key a b hab h1 h2 h3, h3⟩
  · exact Or.inr ⟨key b a hab.symm h1 h2 h3, h3⟩

omit [DecidableEq V] in
theorem four_injective : Function.Injective (![x, s, v, t] : Fin 4 → V) := by
  have h1 := H.xs; have h2 := H.sv; have h3 := H.vt
  refine injective_four ?_ ?_ ?_ ?_ ?_ ?_ <;> rintro rfl <;> omega

/-- The paw `P` with its order is the paw of `lem:four`. -/
noncomputable def iso : Compute.OGraph.Iso (natOrder pawFour)
    (E.sub (four x s v t) H.greatest.lower) :=
  isoOfInj (φ := ![x, s, v, t]) H.four_injective
    (fun u => by simp [Fin.exists_fin_succ, eq_comm (a := u)])
    (by
      have h1 : ¬ E.graph.Adj s x := fun h => H.nxs h.symm
      have h2 : ¬ E.graph.Adj t x := fun h => H.nxt h.symm
      intro i j
      rw [pawFour_adj]
      fin_cases i <;> fin_cases j <;>
        simp [H.axv, H.axv.symm, H.asv, H.asv.symm, H.avt, H.avt.symm, H.ast, H.ast.symm, H.nxs, H.nxt,
          h1, h2])
    (by
      have h1 := H.xs; have h2 := H.sv; have h3 := H.vt
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | (simp; omega))

theorem iso_fwd (i : Fin 4) : H.iso.fwd i = ![x, s, v, t] i := rfl

theorem iso_start_symm (i : Fin 4) (b : Bool) :
    H.iso.symm.start (![x, s, v, t] i, b) = (i, b) :=
  Prod.ext (H.iso.inv_to i (Finset.mem_univ _)) rfl

theorem push_apply (σ : Start (Fin 4) → List (Fin 4)) (i : Fin 4) (b : Bool) :
    H.iso.push σ (![x, s, v, t] i, b) = (σ (i, b)).map ![x, s, v, t] := by
  unfold Compute.OGraph.Iso.push
  rw [iso_start_symm]; rfl

/-- The paths on the paw used in the first construction. -/
theorem exists_relaxed : ∃ ρ : Start V → List V,
    IsRelaxedSystem (E.sub (four x s v t) H.greatest.lower) {(v, true)} ρ ∧
    ρ (x, false) = [x] ∧ ρ (x, true) = [x, v] ∧ ρ (s, false) = [s] ∧ ρ (s, true) = [s, v, t] ∧
    ρ (v, false) = [v, x] ∧ ρ (v, true) = [v, t, s] ∧ ρ (t, false) = [t, s, v] ∧
    ρ (t, true) = [t] := by
  have h := H.iso.isRelaxedSystem_push isRelaxedSystem_pawRelaxed
  have hf : ∀ r ∈ (E.sub (four x s v t) H.greatest.lower).starts,
      (r ∈ {r | H.iso.symm.start r ∈ ({(2, true)} : Set (Start (Fin 4)))} ↔
        r ∈ ({(v, true)} : Set (Start V))) := by
    rintro ⟨y, b⟩ hr
    have h1 : ∃ i, ![x, s, v, t] i = y := by
      have : y ∈ four x s v t := OGraph.mem_starts.1 hr
      simpa [Fin.exists_fin_succ, eq_comm (a := y)] using this
    obtain ⟨i, rfl⟩ := h1
    rw [Set.mem_ofPred_eq, iso_start_symm, Set.mem_singleton_iff, Set.mem_singleton_iff,
      Prod.mk.injEq, Prod.mk.injEq]
    exact and_congr_left' (H.four_injective.eq_iff (a := i) (b := 2)).symm
  refine ⟨_, ⟨fun r hr hn => h.arm r hr fun h' => hn ((hf r hr).1 h'),
    fun r hr hn => h.path r hr ((hf r hr).2 hn), h.edge_twice, h.term_twice⟩,
    H.push_apply _ 0 false, H.push_apply _ 0 true, H.push_apply _ 1 false, H.push_apply _ 1 true,
    H.push_apply _ 2 false, H.push_apply _ 2 true, H.push_apply _ 3 false, H.push_apply _ 3 true⟩

end PawSetup

/-- A local system: arms of `G*` that use every edge outside `F` twice and no edge of `F`, such that
every vertex is twice a last vertex, the arms at `j⁻` avoid `x`, and the arm at `x⁺` avoids `J`. -/
structure LocalSys (E : OGraph V) (x s v t : V) (J : Finset V) (Λ : Start V → List V) : Prop where
  arm : ∀ r : Start V, r.1 ∈ E.verts → IsArm E r (Λ r)
  edge : ∀ a b, E.graph.Adj a b → ¬ (crossGraph E (four x s v t) J v).Adj a b →
    (E.starts.filter fun r => UsesEdge (Λ r) a b).card = 2
  none : ∀ r ∈ E.starts, ∀ a b, (crossGraph E (four x s v t) J v).Adj a b → ¬ UsesEdge (Λ r) a b
  term : ∀ a ∈ E.verts, (E.starts.filter fun r => (Λ r).getLast? = some a).card = 2
  free : ∀ j ∈ J, x ∉ Λ (j, false)
  pos : ∀ j ∈ J, j ∉ Λ (x, true)

namespace LocalSys

variable {Λ Λ' : Start V → List V}

theorem head (L : LocalSys E x s v t J Λ) : ∀ r ∈ E.starts, (Λ r).head? = some r.1 := fun r hr =>
  (L.arm r (OGraph.mem_starts.1 hr)).1

theorem paired (L : LocalSys E x s v t J Λ) : Paired fun p : E.Port => (Λ p.1).getLast? :=
  paired_of_term (fun r hr => (L.arm r (OGraph.mem_starts.1 hr)).exists_last (OGraph.mem_starts.1 hr))
    L.term

/-- A local system that closes the matching transported by the `F`-permutation gives a system that
closes the given matching. -/
theorem exists_system (H : PawSetup E x s v t J) (L : LocalSys E x s v t J Λ)
    (S : CrossWords E (four x s v t) J v) (M : PerfMatching E.Port)
    (hc : SysCloses E Λ (M.map S.perm)) : ∃ σ, IsSystem E σ ∧ SysCloses E σ M := by
  refine ⟨spanExtend S Λ, isSystem_spanExtend S L.head L.edge L.none L.term fun r hr => ?_,
    (sysCloses_spanExtend S L.head M).2 hc⟩
  refine isArm_spanExtend S ⟨r, OGraph.mem_starts.1 hr⟩ L.head
    (fun _ => L.arm r (OGraph.mem_starts.1 hr)) fun l a b hw => ?_
  have hab : (crossGraph E (four x s v t) J v).Adj a b :=
    (S.arm ⟨r, OGraph.mem_starts.1 hr⟩).adj_of_usesEdge (by rw [hw]; exact usesEdge_append_pair)
  have key : ∀ p : E.Port, p.1.1 = b → (p.1.2 = true ↔ E.rank b < E.rank a) →
      (Λ p.1).IsChain E.graph.Adj ∧ (Λ p.1).Nodup ∧ ∀ u ∈ (Λ p.1).tail, Btw E a b u := ?_
  · exact key _ (S.eq_origin hw) (S.sign_of_last _ l a b hw)
  rintro ⟨⟨c, ε⟩, hc'⟩ e1 e2
  obtain rfl : c = b := e1
  have harm := L.arm (c, ε) hc'
  refine ⟨harm.isChain, harm.nodup, fun u hu => ?_⟩
  have hsg := harm.sign u hu
  have humem := harm.mem_verts hc' u (List.mem_of_mem_tail hu)
  have r1 := H.xs; have r2 := H.sv; have r3 := H.vt
  simp only at e2
  rcases H.cross hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
  · have r4 := H.tJ c hb
    obtain rfl : ε = false := by
      cases ε
      · rfl
      · have := e2.1 rfl; omega
    have hne : u ≠ a := fun e => L.free c hb (e ▸ List.mem_of_mem_tail hu)
    have : E.rank a < E.rank u := by
      rcases (H.verts u).1 humem with h | h | h | h | h
      · exact absurd h hne
      · rw [h]; omega
      · rw [h]; omega
      · rw [h]; omega
      · have := H.tJ u h; omega
    rw [signOK_false] at hsg
    exact Or.inl ⟨this, hsg⟩
  · have r4 := H.tJ a ha
    obtain rfl : ε = true := e2.2 (by omega)
    have : E.rank u < E.rank a := by
      rcases (H.verts u).1 humem with h | h | h | h | h
      · rw [h]; omega
      · rw [h]; omega
      · rw [h]; omega
      · rw [h]; omega
      · exact absurd (List.mem_of_mem_tail hu) (L.pos u h)
    rw [signOK_true] at hsg
    exact Or.inr ⟨hsg, this⟩

/-- Exchanging the final parts of two arms after a common vertex gives a local system if the two new
words are arms. -/
theorem swap (L : LocalSys E x s v t J Λ) {s₁ s₂ : Start V} {A B C B' : List V} {c : V}
    (h : TailSwap Λ Λ' s₁ s₂ A B C B' c) (h₁ : s₁.1 ∈ E.verts) (h₂ : s₂.1 ∈ E.verts)
    (a₁ : IsArm E s₁ (Λ' s₁)) (a₂ : IsArm E s₂ (Λ' s₂))
    (f₁ : ∀ j ∈ J, s₁ ≠ (j, false) ∧ s₂ ≠ (j, false)) (f₂ : s₁ ≠ (x, true) ∧ s₂ ≠ (x, true)) :
    LocalSys E x s v t J Λ' := by
  have hcard : ∀ {a b : V}, a ≠ b → (E.starts.filter fun r => UsesEdge (Λ' r) a b).card =
      (E.starts.filter fun r => UsesEdge (Λ r) a b).card := fun hab =>
    card_edge_swap h (OGraph.mem_starts.2 h₁) (OGraph.mem_starts.2 h₂) (L.arm _ h₁).nodup
      (L.arm _ h₂).nodup a₁.nodup a₂.nodup hab
  refine ⟨fun r hr => ?_, fun a b hab hF => ?_, fun r hr a b hab hu => ?_, fun a ha => ?_,
    fun j hj => ?_, fun j hj => ?_⟩
  · by_cases e₁ : r = s₁
    · subst e₁; exact a₁
    · by_cases e₂ : r = s₂
      · subst e₂; exact a₂
      · rw [h.other r e₁ e₂]; exact L.arm r hr
  · rw [hcard hab.ne]; exact L.edge a b hab hF
  · have h0 : (E.starts.filter fun r => UsesEdge (Λ r) a b).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun r hr => L.none r hr a b hab
    rw [← hcard hab.ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 hr hu
  · rw [card_last_swap h (OGraph.mem_starts.2 h₁) (OGraph.mem_starts.2 h₂)]; exact L.term a ha
  · rw [h.other _ (f₁ j hj).1.symm (f₁ j hj).2.symm]; exact L.free j hj
  · rw [h.other _ f₂.1.symm f₂.2.symm]; exact L.pos j hj

end LocalSys

/-! ### The first construction -/

/-- The first construction in the proof of `lem:paw`: the arm of `Θ` that ends at `v` is continued by
`vts`, and the ports of the paw have fixed arms. -/
theorem exists_join (H : PawSetup E x s v t J) {θ : Start V → List V} {q : Start V}
    (hθ : IsSystem (E.sub (insert v J) H.greatest.upper) θ) (hq : IsLinkStart E J v θ q)
    (hqv : q ≠ (v, true)) : ∃ Λ, LocalSys E x s v t J Λ ∧
      Λ (x, false) = [x] ∧ Λ (x, true) = [x, v] ∧ Λ (s, false) = [s] ∧ Λ (s, true) = [s, v, t] ∧
      Λ (v, false) = [v, x] ∧ Λ (v, true) = θ (v, true) ∧ Λ (t, false) = [t, s, v] ∧
      Λ (t, true) = [t] ∧ (Λ q).getLast? = some s ∧
      ∀ r : Start V, (r.1 ∈ J ∨ r = (v, true)) → r ≠ q → Λ r = θ r := by
  obtain ⟨ρ, hρ, e1, e2, e3, e4, e5, e6, e7, e8⟩ := H.exists_relaxed
  have G := H.greatest
  have r1 := H.xs; have r2 := H.sv; have r3 := H.vt
  have hxv : x ≠ v := H.axv.ne
  have hsv : s ≠ v := H.asv.ne
  have htv : t ≠ v := H.avt.ne'
  obtain ⟨j, hj, rfl⟩ : ∃ r ∈ J, q = (r, false) :=
    (hq.cases G hθ).resolve_left fun h => hqv h.1
  have hP := PathSys.of_relaxed hρ
  have up : ∀ r : Start V, (r.1 ∈ J ∨ r = (v, true)) → r ≠ (j, false) →
      joinTail v J (j, false) ρ θ r = θ r := fun r hr hn => joinTail_upper hn hr
  have low : ∀ (y : V) (b : Bool), y ∈ four x s v t → ((y, b) : Start V) ≠ (v, true) →
      joinTail v J (j, false) ρ θ (y, b) = ρ (y, b) := fun y b hy hn => joinTail_lower G hq hy hn
  have eq : joinTail v J (j, false) ρ θ (j, false) = θ (j, false) ++ [t, s] := by
    rw [joinTail_q, e6]; rfl
  have l2 := low x true (by simp) (by simp [hxv])
  have hTmem : ∀ r : Start V, r.1 ∈ insert v J → ∀ u ∈ θ r, u ∈ insert v J := fun r hr =>
    (hθ.arm r (OGraph.mem_starts.2 hr)).mem_verts hr
  have hxT : ∀ y ∈ insert v J, E.rank v ≤ E.rank y := fun y hy => G.le_upper hy
  have tJ := H.tJ j hj
  refine ⟨joinTail v J (j, false) ρ θ, ⟨fun r hr => ?_,
    fun a b hab hF => join_edge G hP hθ hq hab hF, fun r hr a b hab => join_cross G hP hθ hq hab hr,
    fun a ha => join_term G hP hθ hq ha, fun i hi hmem => ?_, fun i hi hmem => ?_⟩,
    (low x false (by simp) (by simp)).trans e1, l2.trans e2,
    (low s false (by simp) (by simp)).trans e3, (low s true (by simp) (by simp [hsv])).trans e4,
    (low v false (by simp) (by simp)).trans e5, up _ (Or.inr rfl) (by simp),
    (low t false (by simp) (by simp)).trans e7, (low t true (by simp) (by simp [htv])).trans e8,
    by rw [eq]; exact getLast?_append_pair, fun r hr hn => up r hr hn⟩
  · by_cases h1 : r = (j, false)
    · subst h1
      rw [eq]
      have harm := (hθ.arm (j, false) (OGraph.mem_starts.2 (Finset.mem_insert_of_mem hj))).of_sub
      have hn := hTmem (j, false) (Finset.mem_insert_of_mem hj)
      refine harm.append hq.last ?_ ?_ ?_ ?_
      · simp [H.avt, H.ast.symm]
      · simp [H.ast.ne']
      · intro u hu hu'
        have := hxT u (hn u hu')
        have hut : u ∉ insert v J := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · rw [Finset.mem_insert, not_or]
            exact ⟨htv, fun h => lt_irrefl _ (H.tJ u h)⟩
          · intro _; omega
        exact hut (hn u hu')
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rw [signOK_false]
        rcases hu with rfl | rfl
        · exact tJ
        · exact (r2.trans r3).trans tJ
    · by_cases h2 : r.1 ∈ J ∨ r = (v, true)
      · rw [up r h2 h1]
        refine (hθ.arm r (OGraph.mem_starts.2 ?_)).of_sub
        rcases h2 with h2 | rfl
        · exact Finset.mem_insert_of_mem h2
        · exact Finset.mem_insert_self _ _
      · push Not at h2
        have hW := (G.cases hr).resolve_right h2.1
        obtain ⟨y, b⟩ := r
        rw [low y b hW h2.2]
        exact (hρ.arm (y, b) (OGraph.mem_starts.2 hW) h2.2).of_sub
  · have hxJ : x ∉ insert v J := fun h => by have := hxT x h; omega
    by_cases h1 : i = j
    · subst h1
      rw [eq] at hmem
      rcases List.mem_append.1 hmem with h | h
      · exact hxJ (hTmem _ (Finset.mem_insert_of_mem hi) _ h)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> omega
    · rw [up _ (Or.inl hi) (by simp [h1])] at hmem
      exact hxJ (hTmem _ (Finset.mem_insert_of_mem hi) _ hmem)
  · rw [l2, e2] at hmem
    have := H.tJ i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> omega

end Eppdc.Long
