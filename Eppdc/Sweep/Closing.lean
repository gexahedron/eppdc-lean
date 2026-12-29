module

public import Eppdc.Sweep.Edges
public import Eppdc.Star

/-!
# The terminal matching of the family `Φ`

* `links`: the ports of `v, J, x` and the links, as the disjoint union of the starts of `J`, of the
  row of sources and targets, and of the two words that stop at `x`.
* `Setup.sysCloses`: if the matching of `Σ`, the matching of the row and the pair at `x` together
  close `M` and the links, then `Φ` closes `M`.
* `Setup.exists_family`: the reduction to a matching `N` of the first two groups.
-/

@[expose] public section

namespace Eppdc.Sweep

open Eppdc SimpleGraph PerfMatching Joining Branch _root_.Eppdc.Star

universe u

variable {V : Type u} {E : OGraph V} {v x j : V} {J N U : Finset V} {opt : Bool}

/-- The ports of `v, J, x` and the ends of the links `{u⁻, e_u}`, for `u ∈ U`, as the starts of `J`,
the sources and the targets, and the two ports whose words stop at `x`. -/
def nameLinks (J N U : Finset V) (j : V) : Idx J N U j ⊕ ({u // u ∈ U} × Bool) ≃
    (JIdx J N U j ⊕ (({u // u ∈ U} ⊕ Bool) ⊕ {u // u ∈ U})) ⊕ Bool where
  toFun
    | Sum.inl (.chain (some t)) => Sum.inl (Sum.inl (.cn t))
    | Sum.inl (.chain none) => Sum.inr false
    | Sum.inl (.row b) => Sum.inl (Sum.inr (Sum.inl b))
    | Sum.inl .g => Sum.inl (Sum.inl .cg)
    | Sum.inl .xp => Sum.inr true
    | Sum.inl (.kept k) => Sum.inl (Sum.inl (.ck k))
    | Sum.inr (u, false) => Sum.inl (Sum.inl (.cu u))
    | Sum.inr (u, true) => Sum.inl (Sum.inr (Sum.inr u))
  invFun
    | Sum.inl (Sum.inl (.cn t)) => Sum.inl (.chain (some t))
    | Sum.inl (Sum.inl (.cu u)) => Sum.inr (u, false)
    | Sum.inl (Sum.inl .cg) => Sum.inl .g
    | Sum.inl (Sum.inl (.ck k)) => Sum.inl (.kept k)
    | Sum.inl (Sum.inr (Sum.inl b)) => Sum.inl (.row b)
    | Sum.inl (Sum.inr (Sum.inr u)) => Sum.inr (u, true)
    | Sum.inr false => Sum.inl (.chain none)
    | Sum.inr true => Sum.inl .xp
  left_inv := by rintro (((_ | t) | b | _ | _ | k) | ⟨u, _ | _⟩) <;> rfl
  right_inv := by rintro (((t | u | _ | k) | (b | u)) | (_ | _)) <;> rfl

/-- If the two ports of the second group are not paired, then there is no cycle inside this
group. -/
theorem noCycle_bool {S₁ : Type*} {M : PerfMatching (S₁ ⊕ Bool)}
    (h : M.mate (Sum.inr false) ≠ Sum.inr true) : NoCycle M boolMatching := by
  have hS : ∀ b, ∃ x, M.mate (Sum.inr b) = Sum.inl x := by
    intro b
    rcases h' : M.mate (Sum.inr b) with w | c
    · exact ⟨w, rfl⟩
    · have h1 : c ≠ b := fun e => M.mate_ne _ (by rw [h', e])
      cases b <;> cases c <;> simp_all
      exact absurd (M.mate_eq_comm.1 h') h
  intro b
  obtain ⟨x, hx⟩ := hS b
  exact ⟨x, by simpa [hx] using AltConn.mate M boolMatching (Sum.inr b)⟩

namespace Setup

/-- The ports and the links, with the starts of `J` themselves. -/
noncomputable def links (S : Setup E v x j J N U opt) (hJ : J ⊆ E.verts) :
    Idx J N U j ⊕ ({u // u ∈ U} × Bool) ≃
      ((E.sub J hJ).Port ⊕ (({u // u ∈ U} ⊕ Bool) ⊕ {u // u ∈ U})) ⊕ Bool :=
  (nameLinks J N U j).trans
    (Equiv.sumCongr (Equiv.sumCongr (S.jports hJ) (Equiv.refl _)) (Equiv.refl _))

/-- The names of the ports depend only on the chain of positive arms. -/
theorem ports_congr (S : Setup E v x j J N U opt) {c c' : Choice E N U} (h : c.p = c'.p) :
    S.ports c = S.ports c' := by
  refine Equiv.ext fun i => Subtype.ext ?_
  rw [ports_val, ports_val]
  rcases i with a | (u | _ | _) | _ | _ | k <;> simp [startOf, h]

variable [DecidableEq V] (S : Setup E v x j J N U opt) (hJ : J ⊆ E.verts)
  {σ : Start V → List V}

/-- The terminal vertex that belongs to a label of the row. -/
def lab (v : V) (σ : Start V → List V) {U : Finset V} : {u // u ∈ U} ⊕ Unit → Option V :=
  Sum.elim (fun u => (σ (u.1, false)).getLast?) fun _ => some v

include S in
theorem word_row_last (c : Choice E N U) (hσ : IsSystem (E.sub J hJ) σ)
    (b : {u // u ∈ U} ⊕ Bool) :
    (word v x opt c σ (.row b : Idx J N U j)).getLast? = lab v σ (valueLabel (c.ρ b)) := by
  rcases h : c.ρ b with u | ⟨⟨⟩, b'⟩
  · have h1 : σ (u.1, false) ≠ [] := (S.arm hJ hσ (.cu u)).ne_nil
    simp only [word, h, Sum.elim_inl]
    rw [List.getLast?_append_of_ne_nil _ h1]
    rfl
  · simp only [word, h, Sum.elim_inr, List.append_nil, valueLabel_inr, lab]
    rcases b with u | _ | _
    · simp [Q]
    · simp [Q]
    · cases opt <;> simp [Q]

/-- **The terminal matching.**  If the terminal matching of `Σ`, the matching of the row and the pair
of the two words that stop at `x` close `M` and the links, then `Φ` closes `M`. -/
theorem sysCloses (c : Choice E N U) (hσ : IsSystem (E.sub J hJ) σ) (M : PerfMatching E.Port)
    (h : ((hσ.terminalMatching.sum (partialMatching c.ρ)).sum boolMatching).Closes
      (linkMatching (S.links hJ) (M.map (S.ports c).symm) (boolPairs {u // u ∈ U}))) :
    SysCloses E (family (S.ports c) (word v x opt c σ)) M := by
  rw [sysCloses_iff_famCloses, ← map_map_symm (S.ports c) M,
    famCloses_map (S.ports c) (t := fun i => (word v x opt c σ i).getLast?)
      (fun i => by rw [family_apply])]
  have hne := fun k => (S.arm hJ hσ k).ne_nil
  let τ : ((E.sub J hJ).Port ⊕ (({u // u ∈ U} ⊕ Bool) ⊕ {u // u ∈ U})) ⊕ Bool → Option V :=
    Sum.elim (Sum.elim (fun s => (σ s.1).getLast?)
      fun z => lab v σ (portLabel (Equiv.refl _) c.ρ z)) fun _ => some x
  refine famCloses_of_links (S.links hJ) h (τ := τ) ?_ ?_ ?_
  · rintro ((s | z) | b)
    · exact hσ.getLast?_mate s
    · exact congrArg (lab v σ) (portLabel_mate (Equiv.refl _) c.ρ z)
    · rfl
  · rintro ⟨u, _ | _⟩ <;> rfl
  · rintro ((_ | t) | b | _ | _ | k)
    · change (word v x opt c σ (.chain none : Idx J N U j)).getLast? = some x
      simp [word]
    · change (hd v (c.p (some t)) :: x :: σ (t.1, true)).getLast? = (σ (t.1, true)).getLast?
      have h1 : σ (t.1, true) ≠ [] := hne (.cn t)
      exact List.getLast?_append_of_ne_nil [hd v (c.p (some t)), x] h1
    · exact S.word_row_last hJ c hσ b
    · change (word v x opt c σ (.g : Idx J N U j)).getLast? = (σ (j, false)).getLast?
      have h1 : σ (j, false) ≠ [] := hne .cg
      cases opt
      · exact List.getLast?_append_of_ne_nil [v, x] h1
      · exact List.getLast?_append_of_ne_nil [v] h1
    · rfl
    · rfl

/-- **Exterior matchings.**  Let `M` not pair the two ports whose words stop at `x`.  If for every
matching `N` of the starts of `J`, the sources and the targets that contains the pairs `{u⁻, e_u}`
there are a system on `J` and an admissible bijection `ρ` whose matchings close `N`, then there is a
member of the family that closes `M`. -/
theorem exists_family (c₀ : Choice E N U) (M : PerfMatching E.Port)
    (hM : M.mate (S.ports c₀ (.chain none)) ≠ S.ports c₀ .xp)
    (hN : ∀ N' : PerfMatching ((E.sub J hJ).Port ⊕ (({u // u ∈ U} ⊕ Bool) ⊕ {u // u ∈ U})),
      (∀ u : {u // u ∈ U}, N'.mate (Sum.inl ⟨(u.1, false), S.U_sub u.2⟩) = Sum.inr (Sum.inr u)) →
      ∃ (σ : Start V → List V) (hσ : IsSystem (E.sub J hJ) σ)
        (ρ : {u // u ∈ U} ⊕ Bool ≃ {u // u ∈ U} ⊕ (Unit × Bool)),
        (∀ u m, ρ (Sum.inl u) = Sum.inl m → E.rank m.1 < E.rank u.1) ∧
        (hσ.terminalMatching.sum (partialMatching ρ)).Closes N') :
    ∃ (c : Choice E N U) (σ : Start V → List V), IsSystem (E.sub J hJ) σ ∧
      SysCloses E (family (S.ports c) (word v x opt c σ)) M := by
  set L := linkMatching (S.links hJ) (M.map (S.ports c₀).symm) (boolPairs {u // u ∈ U}) with hL
  have h1 : L.mate (Sum.inr false) ≠ Sum.inr true := by
    intro h
    have h2 : L.mate (Sum.inr false) =
        S.links hJ (Sum.inl ((M.map (S.ports c₀).symm).mate (.chain none))) :=
      linkMatching_inl (S.links hJ) (M.map (S.ports c₀).symm) (boolPairs {u // u ∈ U}) (.chain none)
    have h3 : (M.map (S.ports c₀).symm).mate (.chain none) = .xp :=
      Sum.inl_injective ((S.links hJ).injective (h2.symm.trans h))
    rw [map_mate, Equiv.symm_symm, Equiv.symm_apply_eq] at h3
    exact hM h3
  have hn := noCycle_bool h1
  obtain ⟨σ, hσ, ρ, hρ, hc⟩ := hN (L.induced boolMatching) fun u =>
    induced_mate_of_inl _ (linkMatching_inr (S.links hJ) _ (boolPairs {u // u ∈ U}) (u, false))
  have hne : Nonempty ((E.sub J hJ).Port ⊕ (({u // u ∈ U} ⊕ Bool) ⊕ {u // u ∈ U})) :=
    ⟨Sum.inr (Sum.inl (Sum.inr true))⟩
  let c : Choice E N U := ⟨c₀.p, ρ, c₀.p_lt, hρ⟩
  refine ⟨c, σ, hσ, S.sysCloses hJ c hσ M ?_⟩
  rw [S.ports_congr (c := c) (c' := c₀) rfl]
  exact sum_closes_iff.2 ⟨hn, hc⟩

end Setup

end Eppdc.Sweep
