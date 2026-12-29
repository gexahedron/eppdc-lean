module

public import Eppdc.Pair.Scheme

/-!
# Closing exterior matchings with a scheme

* `IsScheme.exists_closes_of_noCycleOn`: the contraction step in the proof of Lemma
  `pair:combine`, for an arbitrary number of new vertices.
* `Paired2 M s t`: the starts `s` and `t` form a pair of the exterior matching `M`.
* `IsScheme.exists_closes_of_four`: Lemma `pair:combine` (ii).
* `IsScheme.exists_closes_of_flexible`: Lemma `pair:combine` (iii).
-/

@[expose] public section

namespace Eppdc.Pair

open Eppdc SimpleGraph PerfMatching

universe u

variable {V : Type u}

/-- The start `t` is the partner of `s` in the exterior matching `M`. -/
def IsMate {E : OGraph V} (M : PerfMatching E.Port) (s t : Start V) : Prop :=
  ∃ h : s.1 ∈ E.verts, (M.mate ⟨s, h⟩).1 = t

namespace IsMate

variable {E : OGraph V} {M : PerfMatching E.Port} {s t t' : Start V}

theorem symm (h : IsMate M s t) : IsMate M t s := by
  obtain ⟨hs, rfl⟩ := h
  exact ⟨(M.mate ⟨s, hs⟩).2, by simp⟩

theorem comm : IsMate M s t ↔ IsMate M t s := ⟨symm, symm⟩

theorem unique (h : IsMate M s t) (h' : IsMate M s t') : t = t' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

theorem ne (h : IsMate M s t) : s ≠ t := by
  obtain ⟨hs, rfl⟩ := h
  exact fun e => M.mate_ne ⟨s, hs⟩ (Subtype.ext e.symm)

theorem exists_mate (M : PerfMatching E.Port) (hs : s.1 ∈ E.verts) : ∃ t, IsMate M s t :=
  ⟨_, hs, rfl⟩

end IsMate

instance [Finite {v // v ∈ (s : Finset V)}] : Finite {x : Start V // x.1 ∈ s} :=
  Finite.of_injective (fun x : {x : Start V // x.1 ∈ s} => ((⟨x.1.1, x.2⟩ : {v // v ∈ s}), x.1.2))
    fun _ _ h => Subtype.ext (Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2) h))

variable [DecidableEq V] {E : OGraph V} {W₀ : Finset V} {hW₀ : W₀ ⊆ E.verts}
  {free : Set (Start V)} {𝔖 : Set (Start V → List V)}

/-- The terminal vertices of a relaxed system are paired. -/
theorem relaxed_paired {D : OGraph V} {σ : Start V → List V} (hσ : IsRelaxedSystem D free σ) :
    Paired fun s : D.Port => (σ s.1).getLast? := by
  intro s
  have hp := relaxed_isPathFrom hσ (OGraph.mem_starts.2 s.2)
  obtain ⟨v, hv⟩ : ∃ v, (σ s.1).getLast? = some v := by
    cases h : (σ s.1).getLast? with
    | some v => exact ⟨v, rfl⟩
    | none =>
      rw [List.getLast?_eq_none_iff] at h
      have := hp.1
      rw [h] at this
      cases this
  have hvD : v ∈ D.verts := by
    refine mem_verts_of_isChain hp.2.1 (fun x hx => ?_) v (List.mem_of_getLast? hv)
    rw [hp.1] at hx
    obtain rfl : s.1.1 = x := by simpa using hx
    exact s.2
  obtain ⟨a, b, hab, h⟩ := (card_filter_starts_eq_two D _).1 (hσ.term_twice v hvD)
  change ∃! t : D.Port, t ≠ s ∧ (σ t.1).getLast? = (σ s.1).getLast?
  rw [hv]
  rcases (h s).1 hv with rfl | rfl
  · exact ⟨b, ⟨hab.symm, (h b).2 (Or.inr rfl)⟩, fun t ht => ((h t).1 ht.2).resolve_left ht.1⟩
  · exact ⟨a, ⟨hab, (h a).2 (Or.inl rfl)⟩, fun t ht => ((h t).1 ht.2).resolve_right ht.1⟩

namespace IsScheme

variable {W : Scheme V}

/-- The bijection `φ⁻¹` of the proof of Lemma `pair:combine`. -/
theorem back_mem (h : IsScheme E W₀ W) {s : Start V} (hs : s.1 ∈ E.verts)
    (hr : s ∉ W.rest.map Prod.fst) : (W.back s).1 ∈ W₀ := by
  by_cases hf : s ∈ W.fed.map Fed.start
  · obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hf
    rw [h.back_fed hf']
    exact (h.contact_of_fed hf').1
  · have hn : s ∉ W.starts := by simp only [Scheme.starts, List.mem_append]; tauto
    rw [back_other hn]
    rw [h.mem_starts] at hn
    tauto

/-- The bijection `φ⁻¹` of the proof of Lemma `pair:combine`, from the ports outside `S(𝒲)` to
the ports of `D`. -/
theorem exists_backEquiv (h : IsScheme E W₀ W) (hW₀ : W₀ ⊆ E.verts) :
    ∃ ψ : {x : E.Port // x.1 ∉ W.rest.map Prod.fst} ≃ (E.sub W₀ hW₀).Port,
      ∀ x, (ψ x).1 = W.back x.1.1 := by
  let D := E.sub W₀ hW₀
  let P : E.Port → Prop := fun x => x.1 ∉ W.rest.map Prod.fst
  let ψ₀ : {x : E.Port // P x} → D.Port := fun x => ⟨W.back x.1.1, h.back_mem x.1.2 x.2⟩
  have hψ : Function.Bijective ψ₀ := by
    have key : ∀ x y : E.Port, P x → P y → x.1 ∈ W.fed.map Fed.start → W.back x.1 = W.back y.1 →
        x.1 = y.1 := by
      intro x y hx hy hxf e
      obtain ⟨f, hf, ef⟩ := List.mem_map.1 hxf
      rw [← ef, h.back_fed hf] at e
      by_cases hyf : y.1 ∈ W.fed.map Fed.start
      · obtain ⟨g, hg, eg⟩ := List.mem_map.1 hyf
        rw [← eg, h.back_fed hg] at e
        rw [← ef, ← eg, h.fed_eq_of_target hf hg (Prod.mk.inj e).1]
      · have hn : y.1 ∉ W.starts := by
          simp only [Scheme.starts, List.mem_append]
          exact fun h => h.elim hyf hy
        rw [back_other hn] at e
        refine absurd ((h.mem_starts y.1).2 (Or.inl ?_)) hn
        rw [← e]
        exact ⟨rfl, h.contact_of_fed hf⟩
    constructor
    · intro x y e
      have e : W.back x.1.1 = W.back y.1.1 := congrArg Subtype.val e
      refine Subtype.ext (Subtype.ext ?_)
      by_cases hx : x.1.1 ∈ W.fed.map Fed.start
      · exact key _ _ x.2 y.2 hx e
      by_cases hy : y.1.1 ∈ W.fed.map Fed.start
      · exact (key _ _ y.2 x.2 hy e.symm).symm
      have hx' : x.1.1 ∉ W.starts := by
        simp only [Scheme.starts, List.mem_append]
        exact fun h => h.elim hx x.2
      have hy' : y.1.1 ∉ W.starts := by
        simp only [Scheme.starts, List.mem_append]
        exact fun h => h.elim hy y.2
      rwa [back_other hx', back_other hy'] at e
    · rintro ⟨s, hs⟩
      have hs : s.1 ∈ W₀ := hs
      by_cases hc : s ∈ W.fed.map fun f => (f.target, true)
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc
        have hfs : f.start ∈ W.starts := List.mem_append_left _ (List.mem_map_of_mem hf)
        have hv : f.start.1 ∈ E.verts :=
          ((h.mem_starts _).1 hfs).elim (fun h => hW₀ h.2.1) fun h => h.1
        refine ⟨⟨⟨f.start, hv⟩, fun hr => ?_⟩, Subtype.ext (h.back_fed hf)⟩
        obtain ⟨p, hp, e⟩ := List.mem_map.1 hr
        exact h.fed_ne_rest hf hp e.symm
      · have hn : s ∉ W.starts := by
          rw [h.mem_starts]
          rw [h.mem_contactStarts] at hc
          tauto
        exact ⟨⟨⟨s, hW₀ hs⟩, fun hr => hn (List.mem_append_right _ hr)⟩,
          Subtype.ext (back_other hn)⟩
  exact ⟨Equiv.ofBijective ψ₀ hψ, fun _ => rfl⟩

/-- The contraction step of Lemma `pair:combine`: if no component of the multigraph formed by `M`
and the matching `B(𝒲)` lies in `S(𝒲)`, then some member of the flexible set `𝔖` gives a system
that closes `M`. -/
theorem exists_closes_of_noCycleOn (h : IsScheme E W₀ W) (hne : W₀.Nonempty)
    (hfree : ∀ s ∈ free, s ∈ (E.sub W₀ hW₀).starts → s.2 = true ∧ IsContact E W₀ s.1)
    (h𝔖 : RelaxedFlexibleSet (E.sub W₀ hW₀) free 𝔖) (hacc : ∀ σ ∈ 𝔖, Accepts E W σ)
    (M : PerfMatching E.Port)
    (B : PerfMatching {x : E.Port // ¬ x.1 ∉ W.rest.map Prod.fst})
    (hB : ∀ x, ∀ p ∈ W.rest, ∀ q ∈ W.rest, p.1 = x.1.1 → q.1 = (B.mate x).1.1 →
      q.2.getLast? = p.2.getLast?)
    (hn : NoCycleOn M B) :
    ∃ σ, IsSystem E σ ∧ SysCloses E σ M := by
  classical
  let D := E.sub W₀ hW₀
  let P : E.Port → Prop := fun x => x.1 ∉ W.rest.map Prod.fst
  obtain ⟨ψ, hψ⟩ := h.exists_backEquiv hW₀
  have hlast : ∀ σ ∈ 𝔖, ∀ x : {x : E.Port // P x},
      (W.combine σ x.1.1).getLast? = (σ (ψ x).1).getLast? := by
    intro σ hσ x
    rw [hψ]
    by_cases hx : x.1.1 ∈ W.fed.map Fed.start
    · obtain ⟨f, hf, e⟩ := List.mem_map.1 hx
      rw [← e, h.combine_fed σ hf, h.back_fed hf, h.getLast?_combine_fed (h𝔖.1 σ hσ) hf]
    · have hx' : x.1.1 ∉ W.starts := by
        simp only [Scheme.starts, List.mem_append]
        exact fun h => h.elim hx x.2
      rw [combine_other σ hx', back_other hx']
  obtain ⟨σ, hσ, hc⟩ := h𝔖.2 ((M.inducedOn B).map ψ)
  have hsys := h.isSystem_combine hfree (h𝔖.1 σ hσ) (hacc σ hσ)
  have hpair := relaxed_paired (h𝔖.1 σ hσ)
  refine ⟨_, hsys, (hsys.closes_iff M).1 ?_⟩
  have hA : glue (p := P) (hpair.matching.map ψ.symm) B = hsys.terminalMatching := by
    rw [glue_eq_iff]
    constructor
    · intro x
      rw [hsys.mate_eq_iff]
      refine ⟨fun e => ?_, ?_⟩
      · exact (hpair.matching.map ψ.symm).mate_ne x (Subtype.ext e)
      · rw [hlast σ hσ, hlast σ hσ]
        simp only [map_mate, Equiv.symm_symm, Equiv.apply_symm_apply]
        exact hpair.apply_mate (ψ x)
    · intro x
      rw [hsys.mate_eq_iff]
      refine ⟨fun e => B.mate_ne x (Subtype.ext e), ?_⟩
      obtain ⟨p, hp, ep⟩ := List.mem_map.1 (not_not.1 x.2)
      obtain ⟨q, hq, eq⟩ := List.mem_map.1 (not_not.1 (B.mate x).2)
      rw [← ep, ← eq, h.combine_rest σ hp, h.combine_rest σ hq]
      exact hB x p hp q hq ep eq
  rw [← hA, glue_closes_iff]
  · refine ⟨hn, ?_⟩
    have h1 := hpair.closes_iff.2 hc
    rw [← closes_map ψ, map_map_symm]
    exact h1
  · obtain ⟨v, hv⟩ := hne
    let x := ψ.symm ⟨(v, true), hv⟩
    exact ⟨x.1, x.2⟩

omit [DecidableEq V] in
/-- A matching of the positions of the list `rest`, transported to the ports of `S(𝒲)`. -/
theorem exists_portEquiv (E : OGraph V) {n : ℕ} (S : List (Start V)) (hS : S.Nodup)
    (hn : S.length = n) (hv : ∀ s ∈ S, s.1 ∈ E.verts) :
    ∃ e : Fin n ≃ {x : E.Port // ¬ x.1 ∉ S}, ∀ i, (e i).1.1 = S[i.1]'(hn ▸ i.2) := by
  subst hn
  refine ⟨Equiv.ofBijective (fun i => ⟨⟨S[i.1], hv _ (List.getElem_mem _)⟩,
    not_not.2 (List.getElem_mem _)⟩) ⟨fun i j e => ?_, fun x => ?_⟩, fun i => rfl⟩
  · have : S[i.1] = S[j.1] := congrArg (fun z => z.1.1) e
    exact Fin.ext ((List.Nodup.getElem_inj_iff hS).1 this)
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (not_not.1 x.2)
    exact ⟨⟨i, hi⟩, Subtype.ext (Subtype.ext e)⟩

theorem rest_mem_verts (h : IsScheme E W₀ W) (hW₀ : W₀ ⊆ E.verts) :
    ∀ s ∈ W.rest.map Prod.fst, s.1 ∈ E.verts := fun s hs =>
  ((h.mem_starts s).1 (List.mem_append_right _ hs)).elim (fun h => hW₀ h.2.1) fun h => h.1

/-- The contraction step for a matching `β` of the positions of the list `rest`. -/
theorem exists_closes_of_positions (h : IsScheme E W₀ W) (hne : W₀.Nonempty)
    (hfree : ∀ s ∈ free, s ∈ (E.sub W₀ hW₀).starts → s.2 = true ∧ IsContact E W₀ s.1)
    (h𝔖 : RelaxedFlexibleSet (E.sub W₀ hW₀) free 𝔖) (hacc : ∀ σ ∈ 𝔖, Accepts E W σ)
    (M : PerfMatching E.Port) {n : ℕ} (β : PerfMatching (Fin n)) (S : List (Start V))
    (hS : W.rest.map Prod.fst = S) (hSn : S.length = n)
    (hlast : ∀ i : Fin n, ∀ p q, W.rest[i.1]? = some p → W.rest[(β.mate i).1]? = some q →
      q.2.getLast? = p.2.getLast?)
    (e : Fin n ≃ {x : E.Port // ¬ x.1 ∉ S}) (he : ∀ i, (e i).1.1 = S[i.1]'(hSn ▸ i.2))
    (hn : NoCycleOn M (β.map e)) :
    ∃ σ, IsSystem E σ ∧ SysCloses E σ M := by
  subst hS
  refine h.exists_closes_of_noCycleOn hne hfree h𝔖 hacc M (β.map e) ?_ hn
  have key : ∀ i : Fin n, ∀ p ∈ W.rest, p.1 = (e i).1.1 → W.rest[i.1]? = some p := by
    intro i p hp hpi
    have hi : i.1 < W.rest.length := by
      have e1 := hSn
      rw [List.length_map] at e1
      exact e1 ▸ i.2
    rw [he, List.getElem_map] at hpi
    rw [List.getElem?_eq_getElem hi,
      List.inj_on_of_nodup_map h.rest_nodup (List.getElem_mem hi) hp hpi.symm]
  intro x p hp q hq hpx hqx
  obtain ⟨i, rfl⟩ := e.surjective x
  rw [map_mate_apply] at hqx
  exact hlast i p q (key i p hp hpx) (key _ q hq hqx)

/-- **Lemma `pair:combine` (iii)** in the following form.  Let `β t` be matchings of the positions
of a list `S` of starts that form a flexible set, and suppose that for every `t` there is a scheme
that accepts all members of the flexible set `𝔖`, whose words that end in `R` belong to the starts
of `S`, in this order, and end at the same vertex for the pairs of `β t`.  If some pair of `M` has
exactly one port in `S`, then a system of the form `𝒲 * Σ` closes `M`. -/
theorem exists_closes_of_flexible {κ : Type*} [Nonempty κ] {n : ℕ} (β : κ → PerfMatching (Fin n))
    (hβ : Flexible (Set.range β)) (S : List (Start V)) (hSn : S.length = n)
    (𝒲 : κ → Scheme V) (h : ∀ t, IsScheme E W₀ (𝒲 t)) (hS : ∀ t, (𝒲 t).rest.map Prod.fst = S)
    (hlast : ∀ t, ∀ i : Fin n, ∀ p q, (𝒲 t).rest[i.1]? = some p →
      (𝒲 t).rest[((β t).mate i).1]? = some q → q.2.getLast? = p.2.getLast?)
    (hne : W₀.Nonempty)
    (hfree : ∀ s ∈ free, s ∈ (E.sub W₀ hW₀).starts → s.2 = true ∧ IsContact E W₀ s.1)
    (h𝔖 : RelaxedFlexibleSet (E.sub W₀ hW₀) free 𝔖) (hacc : ∀ t, ∀ σ ∈ 𝔖, Accepts E (𝒲 t) σ)
    (M : PerfMatching E.Port) (hopen : ∃ s ∈ S, ∃ t, t ∉ S ∧ IsMate M s t) :
    ∃ σ, IsSystem E σ ∧ SysCloses E σ M := by
  classical
  obtain ⟨s₀, hs₀, t₀, ht₀, hm⟩ := hopen
  obtain ⟨t₁⟩ := (inferInstance : Nonempty κ)
  have hSnd : S.Nodup := hS t₁ ▸ (h t₁).rest_nodup
  have hSv : ∀ s ∈ S, s.1 ∈ E.verts := hS t₁ ▸ (h t₁).rest_mem_verts hW₀
  obtain ⟨e, he⟩ := exists_portEquiv E S hSnd hSn hSv
  obtain ⟨ψ, _⟩ : ∃ ψ : {x : E.Port // x.1 ∉ S} ≃ (E.sub W₀ hW₀).Port, True :=
    ⟨(hS t₁ ▸ (h t₁).exists_backEquiv hW₀).choose, trivial⟩
  have hflexD : Flexible {A : PerfMatching (E.sub W₀ hW₀).Port |
      ∃ σ, ∃ hσ : σ ∈ 𝔖, A = (relaxed_paired (h𝔖.1 σ hσ)).matching} := by
    intro N
    obtain ⟨σ, hσ, hc⟩ := h𝔖.2 N
    exact ⟨_, ⟨σ, hσ, rfl⟩, (relaxed_paired (h𝔖.1 σ hσ)).closes_iff.2 hc⟩
  have hA := (flexible_image_map ψ.symm).2 hflexD
  have hB : Flexible (PerfMatching.map e '' Set.range β) := (flexible_image_map e).2 hβ
  obtain ⟨hs₀v, hm⟩ := hm
  have hopen' : ∃ x : E.Port, x.1 ∉ S ∧ ¬ (M.mate x).1 ∉ S :=
    ⟨M.mate ⟨s₀, hs₀v⟩, hm ▸ ht₀, by simpa using hs₀⟩
  obtain ⟨A, _, B, ⟨_, ⟨t, rfl⟩, rfl⟩, hc⟩ := exists_glue_closes (p := fun x : E.Port => x.1 ∉ S)
    hA hB ⟨_, _, ⟨t₁, rfl⟩, rfl⟩ hopen'
  have hn := ((glue_closes_iff ⟨hopen'.choose, hopen'.choose_spec.1⟩).1 hc).1
  exact (h t).exists_closes_of_positions hne hfree h𝔖 (hacc t) M (β t) S (hS t) hSn (hlast t) e he
    hn

/-- The matching `{0, 1}, {2, 3}` of four positions. -/
def pairs4 : PerfMatching (Fin 4) where
  mate := ![1, 0, 3, 2]
  mate_mate := by decide
  mate_ne := by decide

omit [DecidableEq V] in
/-- A nonempty set of four positions that is closed under the pairs `x₀x₁`, `x₂x₃` and under a
matching without these pairs contains all four. -/
theorem four_closed {P : Type*} (m : P → P) (x₀ x₁ x₂ x₃ : P) (X : Set P)
    (hX : ∀ y ∈ X, y = x₀ ∨ y = x₁ ∨ y = x₂ ∨ y = x₃)
    (h0 : x₀ ∈ X → x₁ ∈ X) (h1 : x₁ ∈ X → x₀ ∈ X) (h2 : x₂ ∈ X → x₃ ∈ X) (h3 : x₃ ∈ X → x₂ ∈ X)
    (hm : ∀ y ∈ X, m y ∈ X) (n0 : m x₀ ≠ x₀) (n01 : m x₀ ≠ x₁) (n2 : m x₂ ≠ x₂) (n23 : m x₂ ≠ x₃)
    (hne : X.Nonempty) : x₀ ∈ X ∧ x₁ ∈ X ∧ x₂ ∈ X ∧ x₃ ∈ X := by
  have a0 : x₀ ∈ X → x₂ ∈ X := fun h => by
    have h' := hm _ h
    rcases hX _ h' with e | e | e | e
    · exact absurd e n0
    · exact absurd e n01
    · exact e ▸ h'
    · exact h3 (e ▸ h')
  have a2 : x₂ ∈ X → x₀ ∈ X := fun h => by
    have h' := hm _ h
    rcases hX _ h' with e | e | e | e
    · exact e ▸ h'
    · exact h1 (e ▸ h')
    · exact absurd e n2
    · exact absurd e n23
  obtain ⟨y, hy⟩ := hne
  have : x₀ ∈ X := by
    rcases hX _ hy with e | e | e | e
    · exact e ▸ hy
    · exact h1 (e ▸ hy)
    · exact a2 (e ▸ hy)
    · exact a2 (h3 (e ▸ hy))
  exact ⟨this, h0 this, a0 this, h2 (a0 this)⟩

/-- **Lemma `pair:combine` (ii)**: the words of the scheme that end in `R` are those at the
starts `s₁, s₂, s₃, s₄`, and `B(𝒲)` consists of the pairs `s₁s₂` and `s₃s₄`.  If neither of them is
a pair of `M` and some pair of `M` has exactly one port in `S(𝒲)`, then a system `𝒲 * Σ`
closes `M`. -/
theorem exists_closes_of_four (h : IsScheme E W₀ W) (hne : W₀.Nonempty)
    (hfree : ∀ s ∈ free, s ∈ (E.sub W₀ hW₀).starts → s.2 = true ∧ IsContact E W₀ s.1)
    (h𝔖 : RelaxedFlexibleSet (E.sub W₀ hW₀) free 𝔖) (hacc : ∀ σ ∈ 𝔖, Accepts E W σ)
    (M : PerfMatching E.Port) {s₁ s₂ s₃ s₄ : Start V} {w₁ w₂ w₃ w₄ : List V}
    (hr : W.rest = [(s₁, w₁), (s₂, w₂), (s₃, w₃), (s₄, w₄)])
    (h₁₂ : w₁.getLast? = w₂.getLast?) (h₃₄ : w₃.getLast? = w₄.getLast?)
    (hM₁ : ¬ IsMate M s₁ s₂) (hM₂ : ¬ IsMate M s₃ s₄)
    (hopen : ∃ s ∈ [s₁, s₂, s₃, s₄], ∃ t, t ∉ [s₁, s₂, s₃, s₄] ∧ IsMate M s t) :
    ∃ σ, IsSystem E σ ∧ SysCloses E σ M := by
  have hS : W.rest.map Prod.fst = [s₁, s₂, s₃, s₄] := by simp [hr]
  have hSnd := h.rest_nodup
  have hSv := h.rest_mem_verts hW₀
  rw [hS] at hSnd hSv
  obtain ⟨e, he⟩ := exists_portEquiv E _ hSnd rfl hSv
  refine h.exists_closes_of_positions hne hfree h𝔖 hacc M pairs4 _ hS rfl ?_ e he ?_
  · intro i p q hp hq
    rw [hr] at hp hq
    fin_cases i <;> simp [pairs4] at hp hq <;> subst hp <;> subst hq <;> simp [h₁₂, h₃₄]
  rw [noCycleOn_iff_closed_sets]
  intro X hX hXM hXB
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hB : ∀ i, (e i).1 ∈ X → (e (pairs4.mate i)).1 ∈ X := fun i hi => by
    have := hXB (e i).1 (e i).2 hi
    rwa [Subtype.coe_eta, map_mate_apply] at this
  have hpos : ∀ y ∈ X, y = (e 0).1 ∨ y = (e 1).1 ∨ y = (e 2).1 ∨ y = (e 3).1 := by
    intro y hy
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hX y hy⟩
    have hi : y = (e i).1 := by rw [hi]
    rw [hi]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have n01 : M.mate (e 0).1 ≠ (e 1).1 := fun hh => hM₁ ⟨hSv _ (by simp), by
    have : (⟨s₁, hSv _ (by simp)⟩ : E.Port) = (e 0).1 := Subtype.ext (he 0).symm
    rw [this, hh]; exact he 1⟩
  have n23 : M.mate (e 2).1 ≠ (e 3).1 := fun hh => hM₂ ⟨hSv _ (by simp), by
    have : (⟨s₃, hSv _ (by simp)⟩ : E.Port) = (e 2).1 := Subtype.ext (he 2).symm
    rw [this, hh]; exact he 3⟩
  have all' := four_closed M.mate (e 0).1 (e 1).1 (e 2).1 (e 3).1 X hpos (hB 0) (hB 1) (hB 2)
    (hB 3) hXM (M.mate_ne _) n01 (M.mate_ne _) n23 ⟨x, hx⟩
  have all : ∀ i, (e i).1 ∈ X := by
    intro j
    fin_cases j
    · exact all'.1
    · exact all'.2.1
    · exact all'.2.2.1
    · exact all'.2.2.2
  obtain ⟨s, hs, t, ht, hsv, hm⟩ := hopen
  obtain ⟨i, hi, hs'⟩ := List.getElem_of_mem hs
  have hei : (e ⟨i, hi⟩).1 = ⟨s, hsv⟩ := Subtype.ext ((he _).trans hs')
  have := hX _ (hXM _ (all ⟨i, hi⟩))
  rw [hei, hm] at this
  exact this ht

end IsScheme

end Eppdc.Pair
