module

public import Eppdc.Relay.Single

/-!
# Relays below other families

* `IsStack`, `exists_stack`: a relay on `K` is placed below a family of paths of which two end at `v`
  and one visits `x`.  This is the common part of Lemmas `cuts:compose` and `cuts:stack`.

Lemmas `cuts:compose` and `cuts:stack` themselves are in `Eppdc/Relay/Stack.lean`.
-/

@[expose] public section

namespace Eppdc.Relay

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {r : V → ℤ} {v x t : V}
  {K K₁ K₂ Q : Finset V}

/-- The combined family `Φ`.  The path `σ g = U U'` of the upper family is cut at `x`; the first part is
continued by the path of the relay at `φ`, and the second part continues the path at `τ = (t, true)`.
The paths at `γ` and `δ`, which end at `v`, are continued by the paths of the relay at `α` and `β`. -/
structure IsStack (v x : V) (K : Finset V) (t : V) (Λ σ Φ : Start V → List V) (g γ δ : Start V)
    (U U' : List V) : Prop where
  cut : σ g = app U U'
  lastU : U.getLast? = some x
  headU : U'.head? = some x
  at_g : Φ g = app U (Λ (x, false))
  at_t : Φ (t, true) = app (Λ (t, true)) U'
  at_γ : Φ γ = app (σ γ) (Λ (v, true))
  at_δ : Φ δ = app (σ δ) (Λ (v, false))
  low : ∀ s : Start V, s.1 ∈ K → s ≠ (t, true) → Φ s = Λ s
  up : ∀ s : Start V, s.1 ∉ K → s ≠ g → s ≠ γ → s ≠ δ → Φ s = σ s
  gγ : g ≠ γ
  gδ : g ≠ δ
  γδ : γ ≠ δ
  gK : g.1 ∉ K
  γK : γ.1 ∉ K
  δK : δ.1 ∉ K
  lastγ : (σ γ).getLast? = some v
  lastδ : (σ δ).getLast? = some v

namespace IsStack

variable {Λ σ Φ : Start V → List V} {g γ δ : Start V} {U U' : List V}

theorem headα (hΛ : IsRelay G r v x K t Λ) (b : Bool) : (Λ (v, b)).head? = some v := (hΛ.dep b).head

/-- The edges used by the combined family. -/
theorem edge (H : IsStack v x K t Λ σ Φ g γ δ U U') (hΛ : IsRelay G r v x K t Λ) (ht : t ∈ K)
    (hv : v ∉ K) (hx : x ∉ insert v K) {S : Finset (Start V)} (hS : ∀ s ∈ S, s.1 ∉ K) (hg : g ∈ S)
    (hγ : γ ∈ S) (hδ : δ ∈ S) (a b : V) :
    ∑ s ∈ st K ∪ S, ec (Φ s) a b = ∑ s ∈ relayIndex v x K, ec (Λ s) a b + ∑ s ∈ S, ec (σ s) a b := by
  have hd : Disjoint (st K) S := Finset.disjoint_left.2 fun s h h' => hS s h' (mem_st.1 h)
  have hxn : ((x, false) : Start V) ∉ st (insert v K) := fun h => hx (mem_st.1 h)
  rw [Finset.sum_union hd, relayIndex, Finset.sum_insert hxn, sum_st_insert hv]
  have h1 : ∀ s ∈ st K, ec (Φ s) a b = ec (Λ s) a b + if s = (t, true) then ec U' a b else 0 := by
    intro s hs
    by_cases h : s = (t, true)
    · rw [ite_eq_left h, h, H.at_t, ec_app hΛ.tau H.headU]
    · rw [ite_eq_right h, H.low s (mem_st.1 hs) h]; rfl
  have h2 : ∀ s ∈ S, ec (Φ s) a b + (if s = g then ec U' a b else 0) = ec (σ s) a b +
      (if s = g then ec (Λ (x, false)) a b else 0) + (if s = γ then ec (Λ (v, true)) a b else 0) +
      (if s = δ then ec (Λ (v, false)) a b else 0) := by
    intro s hs
    by_cases h3 : s = g
    · subst h3
      rw [H.at_g, H.cut, ec_app H.lastU hΛ.phi.head, ec_app H.lastU H.headU]
      simp only [H.gγ, H.gδ, ite_true, ite_false]; omega
    by_cases h4 : s = γ
    · subst h4
      rw [H.at_γ, ec_app H.lastγ (headα hΛ true)]
      simp only [H.gγ.symm, H.γδ, ite_true, ite_false]; omega
    by_cases h5 : s = δ
    · subst h5
      rw [H.at_δ, ec_app H.lastδ (headα hΛ false)]
      simp only [H.gδ.symm, H.γδ.symm, ite_true, ite_false]; omega
    · rw [H.up s (hS s hs) h3 h4 h5]
      simp only [h3, h4, h5, ite_false]
  have h3 := Finset.sum_congr (rfl : S = S) h2
  rw [Finset.sum_congr rfl h1]
  have ht' : ((t, true) : Start V) ∈ st K := mem_st.2 ht
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hg, hγ, hδ, ht', ite_true] at h3 ⊢
  omega

theorem last_g (H : IsStack v x K t Λ σ Φ g γ δ U U') (hΛ : IsRelay G r v x K t Λ) :
    (Φ g).getLast? = (Λ (x, false)).getLast? := by
  rw [H.at_g, app, getLast?_append_tail H.lastU hΛ.phi.head]

theorem last_t (H : IsStack v x K t Λ σ Φ g γ δ U U') (hΛ : IsRelay G r v x K t Λ) :
    (Φ (t, true)).getLast? = (σ g).getLast? := by
  rw [H.at_t, app, getLast?_append_tail hΛ.tau H.headU, H.cut, app,
    getLast?_append_tail H.lastU H.headU]

theorem last_γ (H : IsStack v x K t Λ σ Φ g γ δ U U') (hΛ : IsRelay G r v x K t Λ) :
    (Φ γ).getLast? = (Λ (v, true)).getLast? := by
  rw [H.at_γ, app, getLast?_append_tail H.lastγ (headα hΛ true)]

theorem last_δ (H : IsStack v x K t Λ σ Φ g γ δ U U') (hΛ : IsRelay G r v x K t Λ) :
    (Φ δ).getLast? = (Λ (v, false)).getLast? := by
  rw [H.at_δ, app, getLast?_append_tail H.lastδ (headα hΛ false)]

/-- The terminal vertices of the combined family. -/
theorem term (H : IsStack v x K t Λ σ Φ g γ δ U U') (hΛ : IsRelay G r v x K t Λ) (ht : t ∈ K)
    (hv : v ∉ K) (hx : x ∉ insert v K) {S : Finset (Start V)} (hS : ∀ s ∈ S, s.1 ∉ K) (hg : g ∈ S)
    (hγ : γ ∈ S) (hδ : δ ∈ S) (y : V) :
    ∑ s ∈ st K ∪ S, lc (Φ s) y + 2 * lc [v] y =
      ∑ s ∈ relayPort v x K t, lc (Λ s) y + ∑ s ∈ S, lc (σ s) y := by
  have hd : Disjoint (st K) S := Finset.disjoint_left.2 fun s h h' => hS s h' (mem_st.1 h)
  have hxn : ((x, false) : Start V) ∉ st (insert v K) := fun h => hx (mem_st.1 h)
  have ht' : ((t, true) : Start V) ∈ st K := mem_st.2 ht
  have ht'' : ((t, true) : Start V) ∈ relayIndex v x K :=
    Finset.mem_insert_of_mem (mem_st.2 (Finset.mem_insert_of_mem ht))
  have h0 := Finset.sum_erase_add (relayIndex v x K) (fun s => lc (Λ s) y) ht''
  rw [relayIndex, Finset.sum_insert hxn, sum_st_insert hv] at h0
  rw [Finset.sum_union hd, relayPort, relayIndex]
  have h1 : ∀ s ∈ st K, lc (Φ s) y + (if s = (t, true) then lc (Λ (t, true)) y else 0) =
      lc (Λ s) y + if s = (t, true) then lc (σ g) y else 0 := by
    intro s hs
    by_cases h : s = (t, true)
    · subst h
      simp only [ite_true]
      rw [lc_congr (H.last_t hΛ)]; omega
    · simp only [h, ite_false]
      rw [H.low s (mem_st.1 hs) h]
  have h2 : ∀ s ∈ S, lc (Φ s) y + (if s = g then lc (σ g) y else 0) +
      (if s = γ then lc [v] y else 0) + (if s = δ then lc [v] y else 0) = lc (σ s) y +
      (if s = g then lc (Λ (x, false)) y else 0) + (if s = γ then lc (Λ (v, true)) y else 0) +
      (if s = δ then lc (Λ (v, false)) y else 0) := by
    intro s hs
    by_cases h3 : s = g
    · subst h3
      rw [lc_congr (H.last_g hΛ)]
      simp only [H.gγ, H.gδ, ite_true, ite_false]; omega
    by_cases h4 : s = γ
    · subst h4
      rw [lc_congr (H.last_γ hΛ), lc_congr (q := [v]) (w := σ s) H.lastγ]
      simp only [H.gγ.symm, H.γδ, ite_true, ite_false]; omega
    by_cases h5 : s = δ
    · subst h5
      rw [lc_congr (H.last_δ hΛ), lc_congr (q := [v]) (w := σ s) H.lastδ]
      simp only [H.gδ.symm, H.γδ.symm, ite_true, ite_false]; omega
    · rw [H.up s (hS s hs) h3 h4 h5]
      simp only [h3, h4, h5, ite_false]
  have h3 := Finset.sum_congr (rfl : S = S) h2
  have h4 := Finset.sum_congr (rfl : st K = st K) h1
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hg, hγ, hδ, ht', ite_true] at h3 h4
  omega

end IsStack

omit [DecidableEq V] in
theorem natCard_eq_two_mul (W : Finset V) : (st W).card = W.card * 2 := by
  rw [st, Finset.card_product]; rfl

/-- The starts of a set of vertices have a perfect matching. -/
instance nonempty_perfMatching_st (W : Finset V) : Nonempty (PerfMatching (st W : Finset (Start V))) :=
  PerfMatching.nonempty_of_even (by
    rw [Fintype.card_coe, natCard_eq_two_mul]; exact ⟨W.card, by omega⟩)

theorem nonempty_perfMatching_relayPort (hx : x ∉ insert v K) (ht : t ∈ K) :
    Nonempty (PerfMatching (relayPort v x K t : Finset (Start V))) :=
  PerfMatching.nonempty_of_even (by
    rw [Fintype.card_coe, relayPort, Finset.card_erase_of_mem, relayIndex, Finset.card_insert_of_notMem,
      natCard_eq_two_mul]
    · exact ⟨(insert v K).card, by omega⟩
    · exact fun h => hx (mem_st.1 h)
    · exact Finset.mem_insert_of_mem (mem_st.2 (Finset.mem_insert_of_mem ht)))

/-- **The choice of the paths in `cuts:compose` and `cuts:stack`.**  Let `K` be relayed, and let `𝒯` be a
set of families on a set `S` of ports outside `K` that close every perfect matching, such that in every
member some path ends at `v` and the path at `g ∈ S` does not end at `v` and visits `x`.  Then every
perfect matching of the starts of `K` and of `S` is closed by a combined family. -/
theorem exists_stack {S P : Finset (Start V)} {g : Start V} {R : V → Prop}
    (hv : v ∉ K) (hx : x ∉ insert v K) (ht : t ∈ K)
    (hK : ∀ M : PerfMatching (relayPort v x K t), ∃ Λ, IsRelay G r v x K t Λ ∧ Clo _ Λ M)
    (hP : ∀ s, s ∈ P ↔ s.1 ∈ K ∨ s ∈ S) (hS : ∀ s ∈ S, s.1 ∉ K) (hg : g ∈ S)
    [Nonempty (PerfMatching S)] {𝒯 : Set (Start V → List V)}
    (h1 : ∀ σ ∈ 𝒯, Paired fun s : S => (σ s.1).getLast?)
    (h2 : ∀ σ ∈ 𝒯, ∃ s ∈ S, (σ s).getLast? = some v)
    (h3 : ∀ σ ∈ 𝒯, Arm G R g.1 (σ g) ∧ x ∈ σ g ∧ (σ g).getLast? ≠ some v)
    (h4 : ∀ M : PerfMatching S, ∃ σ ∈ 𝒯, Clo S σ M) (M : PerfMatching P) :
    ∃ Λ, IsRelay G r v x K t Λ ∧ ∃ σ ∈ 𝒯, ∃ Φ γ δ U U', IsStack v x K t Λ σ Φ g γ δ U U' ∧ γ ∈ S ∧
      δ ∈ S ∧ Arm G R g.1 U ∧ Arm G R x U' ∧ (∀ u ∈ U'.tail, u ∉ U) ∧ Clo P Φ M := by
  classical
  let S₁ := (relayPort v x K t : Finset (Start V))
  have hxK : x ∉ K := fun h => hx (Finset.mem_insert_of_mem h)
  have hxv : x ≠ v := fun h => hx (h ▸ Finset.mem_insert_self _ _)
  have hvt : ∀ b, ((v, b) : Start V) ≠ (t, true) := fun b => (startNe (memNe ht hv) _ _).symm
  have hxt : ((x, false) : Start V) ≠ (t, true) := (startNe (memNe ht hxK) _ _).symm
  have m1 : ∀ b, ((v, b) : Start V) ∈ S₁ := fun b => Finset.mem_erase.2 ⟨hvt b,
    Finset.mem_insert_of_mem (mem_st.2 (Finset.mem_insert_self _ _))⟩
  have m2 : ((x, false) : Start V) ∈ S₁ := Finset.mem_erase.2 ⟨hxt, Finset.mem_insert_self _ _⟩
  have m3 : ∀ s : Start V, s.1 ∈ K → s ≠ (t, true) → s ∈ S₁ := fun s hs h => Finset.mem_erase.2 ⟨h,
    Finset.mem_insert_of_mem (mem_st.2 (Finset.mem_insert_of_mem hs))⟩
  let α : S₁ := ⟨(v, true), m1 true⟩
  let β : S₁ := ⟨(v, false), m1 false⟩
  have hαβ : α ≠ β := fun e => by
    have := congrArg (fun s : S₁ => s.1.2) e
    simp [α, β] at this
  -- the renaming of the ports
  have hsub : ∀ s : {s : S₁ // s ≠ α ∧ s ≠ β}, s.1.1 ≠ (x, false) → s.1.1.1 ∈ K ∧ s.1.1 ≠ (t, true) := by
    rintro ⟨⟨s, hs⟩, ha, hb⟩ h
    obtain ⟨hs1, hs2⟩ := Finset.mem_erase.1 hs
    refine ⟨?_, hs1⟩
    have h5 := (Finset.mem_insert.1 hs2).resolve_left h
    refine (Finset.mem_insert.1 (mem_st.1 h5)).resolve_left fun e => ?_
    obtain ⟨u, b⟩ := s
    obtain rfl : u = v := e
    cases b
    · exact hb rfl
    · exact ha rfl
  let d : {s : S₁ // s ≠ α ∧ s ≠ β} ⊕ S → Start V := Sum.elim
    (fun s => if s.1.1 = (x, false) then g else s.1.1) fun s => if s.1 = g then (t, true) else s.1
  have d1 : ∀ s : {s : S₁ // s ≠ α ∧ s ≠ β}, s.1.1 = (x, false) → d (Sum.inl s) = g := fun s h =>
    ite_eq_left h
  have d2 : ∀ s : {s : S₁ // s ≠ α ∧ s ≠ β}, s.1.1 ≠ (x, false) → d (Sum.inl s) = s.1.1 := fun s h =>
    ite_eq_right h
  have d3 : ∀ s : S, s.1 = g → d (Sum.inr s) = (t, true) := fun s h => ite_eq_left h
  have d4 : ∀ s : S, s.1 ≠ g → d (Sum.inr s) = s.1 := fun s h => ite_eq_right h
  have hgK := hS g hg
  have dP : ∀ z, d z ∈ P := by
    rintro (s | s)
    · by_cases h : s.1.1 = (x, false)
      · rw [d1 s h]; exact (hP g).2 (Or.inr hg)
      · rw [d2 s h]; exact (hP _).2 (Or.inl (hsub s h).1)
    · by_cases h : s.1 = g
      · rw [d3 s h]; exact (hP _).2 (Or.inl ht)
      · rw [d4 s h]; exact (hP _).2 (Or.inr s.2)
  have dbij : Function.Bijective fun z => (⟨d z, dP z⟩ : P) := by
    constructor
    · intro z z' e
      have e : d z = d z' := congrArg Subtype.val e
      rcases z with s | s <;> rcases z' with s' | s'
      · by_cases h : s.1.1 = (x, false) <;> by_cases h' : s'.1.1 = (x, false)
        · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (h.trans h'.symm)))
        · rw [d1 s h, d2 s' h'] at e
          exact absurd (e ▸ (hsub s' h').1) hgK
        · rw [d2 s h, d1 s' h'] at e
          exact absurd (e ▸ (hsub s h).1) hgK
        · rw [d2 s h, d2 s' h'] at e
          exact congrArg Sum.inl (Subtype.ext (Subtype.ext e))
      · by_cases h : s.1.1 = (x, false) <;> by_cases h' : s'.1 = g
        · rw [d1 s h, d3 s' h'] at e
          exact absurd (by rw [e]; exact ht) hgK
        · rw [d1 s h, d4 s' h'] at e
          exact absurd e.symm h'
        · rw [d2 s h, d3 s' h'] at e
          exact absurd e (hsub s h).2
        · rw [d2 s h, d4 s' h'] at e
          exact absurd (e ▸ (hsub s h).1) (hS _ s'.2)
      · by_cases h : s.1 = g <;> by_cases h' : s'.1.1 = (x, false)
        · rw [d3 s h, d1 s' h'] at e
          exact absurd (by rw [← e]; exact ht) hgK
        · rw [d3 s h, d2 s' h'] at e
          exact absurd e.symm (hsub s' h').2
        · rw [d4 s h, d1 s' h'] at e
          exact absurd e h
        · rw [d4 s h, d2 s' h'] at e
          exact absurd (e ▸ (hsub s' h').1) (hS _ s.2)
      · by_cases h : s.1 = g <;> by_cases h' : s'.1 = g
        · exact congrArg Sum.inr (Subtype.ext (h.trans h'.symm))
        · rw [d3 s h, d4 s' h'] at e
          exact absurd (by rw [← e]; exact ht) (hS _ s'.2)
        · rw [d4 s h, d3 s' h'] at e
          exact absurd (by rw [e]; exact ht) (hS _ s.2)
        · rw [d4 s h, d4 s' h'] at e
          exact congrArg Sum.inr (Subtype.ext e)
    · rintro ⟨s, hs⟩
      by_cases h : s = g
      · refine ⟨Sum.inl ⟨⟨(x, false), m2⟩, fun e => hxv (congrArg (fun s : S₁ => s.1.1) e),
          fun e => hxv (congrArg (fun s : S₁ => s.1.1) e)⟩, Subtype.ext ?_⟩
        exact (d1 _ rfl).trans h.symm
      by_cases h' : s = (t, true)
      · exact ⟨Sum.inr ⟨g, hg⟩, Subtype.ext ((d3 _ rfl).trans h'.symm)⟩
      rcases (hP s).1 hs with h5 | h5
      · refine ⟨Sum.inl ⟨⟨s, m3 s h5 h'⟩, fun e => ?_, fun e => ?_⟩, Subtype.ext (d2 _ fun e => ?_)⟩
        · exact memNe h5 hv (congrArg (fun s : S₁ => s.1.1) e)
        · exact memNe h5 hv (congrArg (fun s : S₁ => s.1.1) e)
        · exact memNe h5 hxK (congrArg Prod.fst (show s = (x, false) from e))
      · exact ⟨Sum.inr ⟨s, h5⟩, Subtype.ext (d4 _ h)⟩
  let e := Equiv.ofBijective _ dbij
  -- the choice
  obtain ⟨_, ⟨Λ, hΛ, rfl⟩, _, ⟨σ, hσ, rfl⟩, γ, δ, hγδ, hγ, hδ, hc⟩ := exists_link_split hαβ
    (v := some v) (𝒯₁ := {t' | ∃ Λ, IsRelay G r v x K t Λ ∧ t' = fun s : S₁ => (Λ s.1).getLast?})
    (𝒯₂ := {t' | ∃ σ ∈ 𝒯, t' = fun s : S => (σ s.1).getLast?})
    (by rintro _ ⟨Λ, hΛ, rfl⟩; exact hΛ.paired) (by rintro _ ⟨σ, hσ, rfl⟩; exact h1 σ hσ)
    (by rintro _ ⟨σ, hσ, rfl⟩; obtain ⟨s, hs, h⟩ := h2 σ hσ; exact ⟨⟨s, hs⟩, h⟩)
    (fun M => by obtain ⟨Λ, hΛ, h⟩ := hK M; exact ⟨_, ⟨Λ, hΛ, rfl⟩, h⟩)
    (fun M => by obtain ⟨σ, hσ, h⟩ := h4 M; exact ⟨_, ⟨σ, hσ, rfl⟩, h⟩) (M.map e.symm)
  obtain ⟨hR, hxg, hgv⟩ := h3 σ hσ
  obtain ⟨U, U', hU, hlU, hR1, hR2, hdis⟩ := hR.split hxg
  have hgγ : g ≠ γ.1 := fun e => hgv (by rw [e]; exact hγ)
  have hgδ : g ≠ δ.1 := fun e => hgv (by rw [e]; exact hδ)
  have hγδ' : γ.1 ≠ δ.1 := fun e => hγδ (Subtype.ext e)
  have htS : ∀ s ∈ S, s ≠ (t, true) := fun s hs e => hS s hs (by rw [e]; exact ht)
  let Φ : Start V → List V := fun s => if s = g then app U (Λ (x, false)) else
    if s = (t, true) then app (Λ (t, true)) U' else if s = γ.1 then app (σ γ) (Λ (v, true)) else
    if s = δ.1 then app (σ δ) (Λ (v, false)) else if s.1 ∈ K then Λ s else σ s
  have H : IsStack v x K t Λ σ Φ g γ δ U U' := by
    refine ⟨hU, hlU, hR2.head, ite_eq_left rfl, ?_, ?_, ?_, fun s h5 h6 => ?_, fun s h5 h6 h7 h8 => ?_,
      hgγ, hgδ, hγδ', hgK, hS _ γ.2, hS _ δ.2, hγ, hδ⟩
    · simp [Φ, (htS g hg).symm]
    · simp [Φ, hgγ.symm, htS _ γ.2]
    · simp [Φ, hgδ.symm, htS _ δ.2, hγδ'.symm]
    · have n1 : ∀ s' ∈ S, s ≠ s' := fun s' hs' e => hS s' hs' (e ▸ h5)
      simp [Φ, h5, h6, n1 _ hg, n1 _ γ.2, n1 _ δ.2]
    · have n1 : s ≠ (t, true) := fun e => h5 (by rw [e]; exact ht)
      simp [Φ, h5, h6, h7, h8, n1]
  refine ⟨Λ, hΛ, σ, hσ, Φ, γ, δ, U, U', H, γ.2, δ.2, hR1, hR2, hdis, ?_⟩
  refine (famCloses_map e.symm (fun y => ?_) M).1 hc
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [Equiv.symm_apply_apply]
  change _ = (Φ (d z)).getLast?
  rcases z with s | s
  · by_cases h : s.1.1 = (x, false)
    · rw [d1 s h, H.last_g hΛ, ← h]; rfl
    · rw [d2 s h, H.low _ (hsub s h).1 (hsub s h).2]; rfl
  · by_cases h : s.1 = g
    · have n1 : s ≠ γ := fun e => hgγ (by rw [← h, e])
      have n2 : s ≠ δ := fun e => hgδ (by rw [← h, e])
      rw [d3 s h, H.last_t hΛ, ← h]
      simp [splitEnd, n1, n2]
    · rw [d4 s h]
      by_cases h5 : s = γ
      · rw [h5, H.last_γ hΛ]; simp [splitEnd, α]
      by_cases h6 : s = δ
      · rw [h6, H.last_δ hΛ]; simp [splitEnd, hγδ.symm, β]
      · rw [H.up s.1 (hS _ s.2) h (fun e => h5 (Subtype.ext e)) fun e => h6 (Subtype.ext e)]
        simp [splitEnd, h5, h6]

end Eppdc.Relay
