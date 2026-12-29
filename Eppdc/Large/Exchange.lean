module

public import Eppdc.Joining

/-!
# Exchanges in a set of systems, and transport from a model

* `SysExch D 𝔖 σ u w`: some member of `𝔖` arises from `σ` by an exchange between `u` and `w`.
* `flexibleSet_of_exchange`: Corollary `cor:exchange`.
* `isFlexible_of_injOn`: a flexible order is transported along a map that is injective on the
  vertex set.
-/

@[expose] public section

namespace Eppdc.Large

open SimpleGraph Eppdc.Joining

universe u

section Exchange

variable {V : Type u} [DecidableEq V] {D : OGraph V}

/-- Some member `τ` of `𝔖` arises from `σ` by an exchange between the vertices `u` and `w`: one
start ends at `u` in `σ` and at `w` in `τ`, another one at `w` in `σ` and at `u` in `τ`, and all
other starts keep their terminal vertices. -/
def SysExch (D : OGraph V) (𝔖 : Set (Start V → List V)) (σ : Start V → List V) (u w : V) : Prop :=
  u ≠ w ∧ ∃ τ ∈ 𝔖, ∃ a ∈ D.starts, ∃ b ∈ D.starts,
    (σ a).getLast? = some u ∧ (σ b).getLast? = some w ∧
    (τ a).getLast? = some w ∧ (τ b).getLast? = some u ∧
    ∀ s ∈ D.starts, s ≠ a → s ≠ b → (τ s).getLast? = (σ s).getLast?

/-- **Corollary `cor:exchange` (Exchanges in a set of systems).** -/
theorem flexibleSet_of_exchange {𝔖 : Set (Start V → List V)} (hne : 𝔖.Nonempty)
    (hsys : ∀ σ ∈ 𝔖, IsSystem D σ)
    (h : ∀ σ ∈ 𝔖, ∀ u ∈ D.verts, ∀ w ∈ D.verts,
      Relation.ReflTransGen (SysExch D 𝔖 σ) u w) : FlexibleSet D 𝔖 := by
  rw [flexibleSet_iff hsys]
  obtain ⟨σ₀, hσ₀⟩ := hne
  refine flexible_of_exchange ⟨_, σ₀, hσ₀, rfl⟩ ?_
  rintro _ ⟨σ, hσ, rfl⟩ x y
  have hS := hsys σ hσ
  obtain ⟨u, hu, hxu⟩ := hS.exists_last x
  obtain ⟨w, hw, hyw⟩ := hS.exists_last y
  set 𝒜 := {A : PerfMatching D.Port | ∃ σ, ∃ h : σ ∈ 𝔖, A = (hsys σ h).terminalMatching} with h𝒜
  have same : ∀ {x y : D.Port}, (σ x.1).getLast? = (σ y.1).getLast? →
      Relation.ReflTransGen (fun a b => b = hS.terminalMatching.mate a ∨
        ExchangeAdj 𝒜 hS.terminalMatching a b) x y := by
    intro x y hxy
    rcases hS.getLast?_eq_iff.1 hxy with rfl | h
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl h)
  have key : ∀ y : D.Port, (σ y.1).getLast? = some w →
      Relation.ReflTransGen (fun a b => b = hS.terminalMatching.mate a ∨
        ExchangeAdj 𝒜 hS.terminalMatching a b) x y := by
    clear hyw y
    have := h σ hσ u hu w hw
    clear hw
    induction this with
    | refl => intro y hy; exact same (hxu.trans hy.symm)
    | @tail v w _ hs ih =>
      intro y hy
      obtain ⟨hne, τ, hτ, a, ha, b, hb, h1, h2, h3, h4, h5⟩ := hs
      let a' : D.Port := ⟨a, OGraph.mem_starts.1 ha⟩
      let b' : D.Port := ⟨b, OGraph.mem_starts.1 hb⟩
      have hT := hsys τ hτ
      have hab : b' ≠ a' := by
        intro e
        have : b = a := congrArg Subtype.val e
        rw [this, h1] at h2
        exact hne (Option.some.inj h2)
      have hlast : ∀ z : D.Port, z ≠ a' → z ≠ b' → (τ z.1).getLast? = (σ z.1).getLast? := by
        intro z h1 h2
        exact h5 z.1 (OGraph.mem_starts.2 z.2) (fun e => h1 (Subtype.ext e))
          fun e => h2 (Subtype.ext e)
      have hbm : b' ≠ hS.terminalMatching.mate a' := by
        intro e
        have := (hS.mate_eq_iff.1 e.symm).2
        change (σ b).getLast? = (σ a).getLast? at this
        rw [h1, h2] at this
        exact hne (Option.some.inj this).symm
      have hex : ExchangeAdj 𝒜 hS.terminalMatching a' b' := by
        refine ⟨hab, hbm, hT.terminalMatching, ⟨τ, hτ, rfl⟩, ?_, ?_⟩
        · intro e
          have h6 := hT.getLast?_mate a'
          rw [e] at h6
          have h7 := hS.getLast?_mate a'
          rw [hlast _ (hS.terminalMatching.mate_ne a') (Ne.symm hbm), h7] at h6
          change (σ a).getLast? = (τ a).getLast? at h6
          rw [h1, h3] at h6
          exact hne (Option.some.inj h6)
        · intro z z1 z2 z3 z4
          rw [hT.mate_eq_iff]
          refine ⟨hS.terminalMatching.mate_ne z, ?_⟩
          have q1 : hS.terminalMatching.mate z ≠ a' := fun e => z2 (by
            rw [← e, PerfMatching.mate_mate])
          have q2 : hS.terminalMatching.mate z ≠ b' := fun e => z4 (by
            rw [← e, PerfMatching.mate_mate])
          rw [hlast _ q1 q2, hlast _ z1 z3, hS.getLast?_mate]
      exact ((ih a' h1).tail (Or.inr hex)).trans (same (h2.trans hy.symm))
  exact key y hyw

end Exchange

section Transport

variable {V V' : Type*} [DecidableEq V] [DecidableEq V'] {φ : V → V'}

omit [DecidableEq V] [DecidableEq V'] in
theorem usesEdge_map_injOn {W : Set V} (hφ : Set.InjOn φ W) {w : List V} (hw : ∀ a ∈ w, a ∈ W)
    {u v : V} (hu : u ∈ W) (hv : v ∈ W) :
    UsesEdge (w.map φ) (φ u) (φ v) ↔ UsesEdge w u v := by
  induction w with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      have ha := hw a (by simp)
      have hb := hw b (by simp)
      have ih := ih fun c hc => hw c (List.mem_cons_of_mem _ hc)
      simp only [List.map_cons] at ih ⊢
      rw [usesEdge_cons_cons, usesEdge_cons_cons, ih, hφ.eq_iff hu ha, hφ.eq_iff hv hb,
        hφ.eq_iff hu hb, hφ.eq_iff hv ha]

/-- A flexible order is transported along a map that is injective on the vertex set and is an
isomorphism of the ordered graphs. -/
theorem isFlexible_of_injOn {D : OGraph V} {D' : OGraph V'} (hφ : Set.InjOn φ D.verts)
    (hv : D'.verts = D.verts.image φ)
    (hadj : ∀ u ∈ D.verts, ∀ v ∈ D.verts, D'.graph.Adj (φ u) (φ v) ↔ D.graph.Adj u v)
    (hlt : ∀ u ∈ D.verts, ∀ v ∈ D.verts, D'.rank (φ u) < D'.rank (φ v) ↔ D.rank u < D.rank v)
    (h : IsFlexible D) : IsFlexible D' := by
  let e₀ : D.Port → D'.Port := fun s =>
    ⟨mapStart φ s.1, by rw [hv]; exact Finset.mem_image_of_mem φ s.2⟩
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun x y hxy => ?_, ?_⟩
    · have h1 := congrArg Subtype.val hxy
      exact Subtype.ext (Prod.ext (hφ x.2 y.2 (congrArg (fun s : Start V' => s.1) h1))
        (congrArg (fun s : Start V' => s.2) h1))
    · rintro ⟨⟨v, ε⟩, hx⟩
      have hx' : v ∈ D.verts.image φ := hv ▸ hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx'
      exact ⟨⟨(u, ε), hu⟩, rfl⟩
  let e : D.Port ≃ D'.Port := Equiv.ofBijective e₀ he₀
  intro M
  obtain ⟨σ, hσ, hc⟩ := h (M.map e.symm)
  let τ : Start V' → List V' := fun s =>
    if hs : s.1 ∈ D'.verts then (σ (e.symm ⟨s, hs⟩).1).map φ else []
  have hτ' : ∀ s : D.Port, τ (e s).1 = (σ s.1).map φ := fun s => by
    have : (e s).1.1 ∈ D'.verts := (e s).2
    simp only [τ, dite_eq_left this, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hwv : ∀ s : D.Port, ∀ u ∈ σ s.1, u ∈ D.verts := fun s =>
    (hσ.arm s.1 (OGraph.mem_starts.2 s.2)).mem_verts s.2
  refine ⟨τ, ⟨fun s hs => ?_, fun u v huv => ?_, fun v hv' => ?_⟩, ?_⟩
  · obtain ⟨s, rfl⟩ : ∃ x : D.Port, (e x).1 = s :=
      ⟨e.symm ⟨s, OGraph.mem_starts.1 hs⟩, by rw [Equiv.apply_symm_apply]⟩
    rw [hτ' s]
    have harm := hσ.arm s.1 (OGraph.mem_starts.2 s.2)
    have hw := harm.mem_verts s.2
    refine ⟨by rw [List.head?_map, harm.1]; rfl, ?_, ?_, ?_⟩
    · have key : ∀ w : List V, w.IsChain D.graph.Adj → (∀ u ∈ w, u ∈ D.verts) →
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
      exact key _ harm.isChain hw
    · exact List.Nodup.map_on (fun x hx y hy hxy => hφ (hw x hx) (hw y hy) hxy) harm.nodup
    · intro u hu
      rw [← List.map_tail] at hu
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      have h1 := harm.sign x hx
      have h2 := hw x (List.mem_of_mem_tail hx)
      obtain ⟨⟨v, _ | _⟩, hv⟩ := s
      · exact signOK_false.2 ((hlt x h2 v hv).2 (signOK_false.1 h1))
      · exact signOK_true.2 ((hlt v hv x h2).2 (signOK_true.1 h1))
  · obtain ⟨hu', hv''⟩ := D'.adj_mem huv
    rw [hv] at hu' hv''
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv''
    rw [← hσ.edge_twice x y ((hadj x hx y hy).1 huv), card_starts_filter, card_starts_filter]
    refine (Nat.card_congr (e.subtypeEquiv fun s => ?_)).symm
    rw [hτ' s, usesEdge_map_injOn hφ (hwv s) hx hy]
  · rw [hv] at hv'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv'
    rw [← hσ.term_twice x hx, card_starts_filter, card_starts_filter]
    refine (Nat.card_congr (e.subtypeEquiv fun s => ?_)).symm
    rw [hτ' s, List.getLast?_map]
    obtain ⟨z, hz, hsz⟩ := hσ.exists_last s
    rw [hsz]
    simp only [Option.map_some, Option.some.injEq]
    exact (hφ.eq_iff hz hx).symm
  · rw [sysCloses_iff_famCloses]
    refine (famCloses_map e.symm (t' := fun s : D.Port => ((σ s.1).getLast?).map φ)
      (fun s => ?_) M).1 fun x y => Relation.ReflTransGen.mono (fun a b hab => ?_) x y (hc x y)
    · obtain ⟨s, rfl⟩ := e.surjective s
      rw [Equiv.symm_apply_apply, hτ' s, List.getLast?_map]
    · exact hab.imp_left (congrArg (Option.map φ))

end Transport

end Eppdc.Large
