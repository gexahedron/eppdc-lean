module

public import Eppdc.Long.PawLocal

/-!
# A triangle beside the root (Lemma `lem:paw`)

* `paw_regular`: the exterior matchings for which two systems on `P` and `T` can be combined.
* `paw_exceptional`: the exterior matchings with the pairs `ag`, `bc`, `eh`.
* `isFlexible_paw`: Lemma `lem:paw`.
-/

@[expose] public section

namespace Eppdc.Long

open SimpleGraph Joining PerfMatching

universe u

/-- Two groups, where the first one is flexible up to each of two pairs `{d, f}` and `{a, g}`: if
`f` is paired with a port of the second group and `{a, g}` is not a pair of `M`, then `M` is
closed. -/
theorem exists_closes_of_two {S₁ S₂ : Type*} [Finite S₁] [Finite S₂] [Nonempty (PerfMatching S₂)]
    (hS : 4 ≤ Nat.card S₁) {a g d f : S₁} {𝒜₁ : Set (PerfMatching S₁)} {𝒜₂ : Set (PerfMatching S₂)}
    (h₁ : Branch.FlexibleUpTo d f 𝒜₁) (h₀ : Branch.FlexibleUpTo a g 𝒜₁) (h₂ : Flexible 𝒜₂)
    {M : PerfMatching (S₁ ⊕ S₂)} (hdf : d ≠ f) (hf : ∃ y, M.mate (Sum.inl f) = Sum.inr y)
    (had : a ≠ d) (haf : a ≠ f) (hag : M.mate (Sum.inl a) ≠ Sum.inl g) :
    ∃ A₁ ∈ 𝒜₁, ∃ A₂ ∈ 𝒜₂, (A₁.sum A₂).Closes M := by
  by_cases h : ∃ j, j ≠ d ∧ j ≠ f ∧ ∃ y, M.mate (Sum.inl j) = Sum.inr y
  · obtain ⟨j, h1, h2, h3⟩ := h
    exact Branch.exists_sum_closes_of_upTo hS hdf h1 h2 h₁ h₂ hf h3
  · push Not at h
    obtain ⟨B, hB⟩ := h₂.nonempty
    obtain ⟨k, hk⟩ : ∃ k, M.mate (Sum.inl a) = Sum.inl k := by
      cases hk : M.mate (Sum.inl a) with
      | inl k => exact ⟨k, rfl⟩
      | inr y => exact absurd hk (h a had haf y)
    obtain ⟨A₁, hA₁, hc⟩ := h₀ (M.induced B) (by
      rw [induced_mate_of_inl B hk]; rintro rfl; exact hag hk)
    obtain ⟨y, hy⟩ := hf
    obtain ⟨A₂, hA₂, hc'⟩ := exists_right_closes hc h₂ ⟨f, y, hy⟩
    exact ⟨A₁, hA₁, A₂, hA₂, hc'⟩

variable {V : Type u} [DecidableEq V] {E : OGraph V} {x s v t : V} {J : Finset V}

namespace PawSetup

variable (H : PawSetup E x s v t J)

set_option linter.unusedSectionVars false in
include H in
theorem mem_four (i : Fin 4) : ![x, s, v, t] i ∈ four x s v t := by
  fin_cases i <;> simp

/-- The starts of the paw as starts of `G*`. -/
def port (i : Fin 4) (b : Bool) : E.Port :=
  ⟨(![x, s, v, t] i, b), H.greatest.lower (H.mem_four i)⟩

/-- The starts of `T` as starts of `G*`, where the artificial port `v⁻` is sent to `s⁺`. -/
def incl (z : (E.sub (insert v J) H.greatest.upper).Port) : E.Port :=
  if z.1 = (v, false) then H.port 1 true else ⟨z.1, H.greatest.upper z.2⟩

theorem incl_o (z : (E.sub (insert v J) H.greatest.upper).Port) (hz : z.1 = (v, false)) :
    H.incl z = H.port 1 true := ite_eq_left hz

theorem incl_ne (z : (E.sub (insert v J) H.greatest.upper).Port) (hz : z.1 ≠ (v, false)) :
    H.incl z = ⟨z.1, H.greatest.upper z.2⟩ := ite_eq_right hz

include H in
theorem notMem_upper : s ∉ insert v J := fun h => by
  have := H.greatest.le_upper h; have := H.sv; omega

theorem incl_injective : Function.Injective H.incl := by
  intro z w hzw
  by_cases h1 : z.1 = (v, false) <;> by_cases h2 : w.1 = (v, false)
  · exact Subtype.ext (h1.trans h2.symm)
  · rw [H.incl_o z h1, H.incl_ne w h2] at hzw
    have e : s = w.1.1 := congrArg (fun p : E.Port => p.1.1) hzw
    exact absurd (e ▸ w.2) H.notMem_upper
  · rw [H.incl_ne z h1, H.incl_o w h2] at hzw
    have e : z.1.1 = s := congrArg (fun p : E.Port => p.1.1) hzw
    exact absurd (e ▸ z.2) H.notMem_upper
  · rw [H.incl_ne z h1, H.incl_ne w h2] at hzw
    exact Subtype.ext (congrArg (fun p : E.Port => p.1) hzw)

/-- Every start of `G*` is one of six starts of the paw or belongs to `T`. -/
theorem port_cases (p : E.Port) : (∃ z, H.incl z = p) ∨ p = H.port 0 false ∨ p = H.port 0 true ∨
    p = H.port 1 false ∨ p = H.port 2 false ∨ p = H.port 3 false ∨ p = H.port 3 true := by
  obtain ⟨⟨y, b⟩, hy⟩ := p
  have hJ : y ∈ J → ∃ z, H.incl z = ⟨(y, b), hy⟩ := fun h => by
    refine ⟨⟨(y, b), Finset.mem_insert_of_mem h⟩, H.incl_ne _ fun e => ?_⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj e
    have := H.vt.trans (H.tJ y h); omega
  rcases (H.verts y).1 hy with rfl | rfl | rfl | rfl | h
  · cases b
    · right; left; rfl
    · right; right; left; rfl
  · cases b
    · right; right; right; left; rfl
    · exact Or.inl ⟨⟨(v, false), Finset.mem_insert_self _ _⟩, H.incl_o _ rfl⟩
  · cases b
    · right; right; right; right; left; rfl
    · exact Or.inl ⟨⟨(y, true), Finset.mem_insert_self _ _⟩, H.incl_ne _ (by simp)⟩
  · cases b
    · right; right; right; right; right; left; rfl
    · right; right; right; right; right; right; rfl
  · exact Or.inl (hJ h)

theorem incl_ne_port (z) : H.incl z ≠ H.port 0 false ∧ H.incl z ≠ H.port 0 true ∧
    H.incl z ≠ H.port 1 false ∧ H.incl z ≠ H.port 2 false ∧ H.incl z ≠ H.port 3 false ∧
    H.incl z ≠ H.port 3 true := by
  have key : ∀ i b, H.incl z = H.port i b → (i = 1 ∧ b = true) ∨ (i = 2 ∧ b = true) := by
    intro i b h
    by_cases h1 : z.1 = (v, false)
    · rw [H.incl_o z h1] at h
      have h2 := congrArg (fun p : E.Port => p.1) h
      obtain ⟨e1, e2⟩ := Prod.mk.inj h2
      exact Or.inl ⟨(H.four_injective e1).symm, e2.symm⟩
    · rw [H.incl_ne z h1] at h
      have h2 : z.1 = (![x, s, v, t] i, b) := congrArg (fun p : E.Port => p.1) h
      have h3 : ![x, s, v, t] i ∈ insert v J := by
        have := z.2; rw [h2] at this; exact this
      have h4 := (Finset.mem_insert.1 h3).resolve_right (H.greatest.notMem (H.mem_four i))
      have h5 : i = 2 := H.four_injective h4
      subst h5
      refine Or.inr ⟨rfl, ?_⟩
      cases b
      · exact absurd h2 h1
      · rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have := key _ _ h; revert this; decide

/-- The matching `M_T` of the starts of `T` in the exceptional case. -/
theorem exists_matching (N : PerfMatching E.Port) (n1 : N.mate (H.port 0 false) = H.port 3 false)
    (n2 : N.mate (H.port 0 true) = H.port 1 false) (n3 : N.mate (H.port 2 false) = H.port 3 true) :
    ∃ M' : PerfMatching (E.sub (insert v J) H.greatest.upper).Port,
      ∀ z, H.incl (M'.mate z) = N.mate (H.incl z) := by
  have key : ∀ z, ∃ w, H.incl w = N.mate (H.incl z) := by
    intro z
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H.incl_ne_port z
    rcases H.port_cases (N.mate (H.incl z)) with h | h | h | h | h | h | h
    · exact h
    · rw [N.mate_eq_comm, n1] at h; exact absurd h.symm h5
    · rw [N.mate_eq_comm, n2] at h; exact absurd h.symm h3
    · rw [N.mate_eq_comm, N.mate_eq_comm.1 n2] at h; exact absurd h.symm h2
    · rw [N.mate_eq_comm, n3] at h; exact absurd h.symm h6
    · rw [N.mate_eq_comm, N.mate_eq_comm.1 n1] at h; exact absurd h.symm h1
    · rw [N.mate_eq_comm, N.mate_eq_comm.1 n3] at h; exact absurd h.symm h4
  choose m hm using key
  exact ⟨⟨m, fun z => H.incl_injective (by rw [hm, hm, N.mate_mate]),
    fun z h => N.mate_ne (H.incl z) (by rw [← hm, h])⟩, hm⟩

/-- **Case 1 and the first half of Case 2 of the proof of `lem:paw`**: `M` does not contain all three
pairs `ag`, `bc`, `eh` after the transport along the `F`-words. -/
theorem regular (hT : IsFlexible (E.sub (insert v J) H.greatest.upper))
    (S : CrossWords E (four x s v t) J v) (M : PerfMatching E.Port)
    (hne : ¬ ((M.map S.perm).mate (H.port 0 false) = H.port 3 false ∧
      (M.map S.perm).mate (H.port 0 true) = H.port 1 false ∧
      (M.map S.perm).mate (H.port 2 false) = H.port 3 true)) :
    ∃ σ, IsSystem E σ ∧ SysCloses E σ M := by
  have G := H.greatest
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = (M.map S.perm).map (linkEquiv G).symm := ⟨_, rfl⟩
  let P := E.sub (four x s v t) G.lower
  let pp : Fin 4 → Bool → P.Port := fun i b => H.iso.port (natPort pawFour (i, b))
  have hpp : ∀ i b, (pp i b).1 = (![x, s, v, t] i, b) := fun _ _ => rfl
  have ppne : ∀ i b i' b', (i, b) ≠ (i', b') → pp i b ≠ pp i' b' := fun i b i' b' h e => h (by
    have := congrArg Subtype.val e
    rw [hpp, hpp] at this
    obtain ⟨e1, e2⟩ := Prod.mk.inj this
    exact Prod.ext (H.four_injective e1) e2)
  have h2 := Eppdc.isFlexible_iff.1 hT
  have up : ∀ i b i' b', Compute.FlexibleUpTo (natOrder pawFour) (natPort pawFour (i, b))
      (natPort pawFour (i', b')) → Branch.FlexibleUpTo (pp i b) (pp i' b')
      {A : PerfMatching P.Port | ∃ σ, ∃ h : IsSystem P σ, A = h.terminalMatching} :=
    fun i b i' b' h => Branch.orderUpTo_iff.1 (H.iso.flexibleUpTo_mp h)
  have h4 : 4 ≤ Nat.card P.Port := Branch.four_le_card_port (K := P) (a := x) (b := s)
    (by change x ∈ four x s v t; simp) (by change s ∈ four x s v t; simp)
    (by rintro rfl; exact lt_irrefl _ H.xs)
  obtain ⟨M', hM'⟩ : ∃ M', M' = (addLink M₀).map (Equiv.sumComm _ _) := ⟨_, rfl⟩
  have hf : ∃ y, M'.mate (Sum.inl (pp 2 true)) = Sum.inr y := by
    refine ⟨⟨(v, false), Finset.mem_insert_self _ _⟩, ?_⟩
    rw [hM', map_mate]
    exact congrArg (Equiv.sumComm _ _) (addLink_mate_right M₀)
  -- a pair of `M'` inside the paw is a pair of the transported matching
  have hpair : ∀ i b i' b', (i, b) ≠ (2, true) → (i', b') ≠ (2, true) →
      M'.mate (Sum.inl (pp i b)) = Sum.inl (pp i' b') →
      (M.map S.perm).mate (H.port i b) = H.port i' b' := by
    intro i b i' b' n1 n2 h
    have h5 : (addLink M₀).mate (Sum.inr (pp i b)) = Sum.inr (pp i' b') := by
      rw [hM', map_mate] at h
      exact (Equiv.sumComm _ _).injective h
    have h6 := addLink_mate_incl M₀ (Sum.inr ⟨pp i b, ppne i b 2 true n1⟩)
    have h7 : LinkPorts.incl (M₀.mate (Sum.inr ⟨pp i b, ppne i b 2 true n1⟩)) =
        LinkPorts.incl (p₁ := (⟨(v, false), Finset.mem_insert_self _ _⟩ :
          (E.sub (insert v J) G.upper).Port)) (Sum.inr ⟨pp i' b', ppne i' b' 2 true n2⟩) :=
      h6.symm.trans h5
    have h8 := LinkPorts.incl_injective h7
    rw [hM₀] at h8
    exact (linkEquiv G).symm_apply_eq.1 h8
  have main : ∃ A₁ ∈ {A : PerfMatching P.Port | ∃ σ, ∃ h : IsSystem P σ, A = h.terminalMatching},
      ∃ A₂ ∈ {A | ∃ σ, ∃ h : IsSystem (E.sub (insert v J) G.upper) σ, A = h.terminalMatching},
        (A₁.sum A₂).Closes M' := by
    have hdf := up _ _ _ _ paw_upTo_df
    by_cases c1 : (M.map S.perm).mate (H.port 0 false) = H.port 3 false
    · by_cases c2 : (M.map S.perm).mate (H.port 0 true) = H.port 1 false
      · have c3 : (M.map S.perm).mate (H.port 2 false) ≠ H.port 3 true := fun c3 =>
          hne ⟨c1, c2, c3⟩
        exact exists_closes_of_two h4 hdf (up _ _ _ _ paw_upTo_eh) h2 (ppne _ _ _ _ (by decide)) hf
          (ppne _ _ _ _ (by decide)) (ppne _ _ _ _ (by decide))
          fun e => c3 (hpair _ _ _ _ (by decide) (by decide) e)
      · exact exists_closes_of_two h4 hdf (up _ _ _ _ paw_upTo_bc) h2 (ppne _ _ _ _ (by decide)) hf
          (ppne _ _ _ _ (by decide)) (ppne _ _ _ _ (by decide))
          fun e => c2 (hpair _ _ _ _ (by decide) (by decide) e)
    · exact exists_closes_of_two h4 hdf (up _ _ _ _ paw_upTo_ag) h2 (ppne _ _ _ _ (by decide)) hf
        (ppne _ _ _ _ (by decide)) (ppne _ _ _ _ (by decide))
        fun e => c1 (hpair _ _ _ _ (by decide) (by decide) e)
  obtain ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨θ, hθ, rfl⟩, hc⟩ := main
  obtain ⟨q, hq⟩ := exists_linkStart G hθ
  refine ⟨greatestJoin S q σ θ, isSystem_greatestJoin G hσ hθ hq S,
    (sysCloses_greatestJoin G hσ hθ hq S M).2 ?_⟩
  rw [hM', ← sum_map_sumComm, closes_map, hM₀] at hc
  exact hc

/-- The steps of the first construction: every step on `T` is replaced by steps on `G*`, and the
starts of the paw are joined to `s⁺`. -/
theorem join_steps {θ Λ : Start V → List V} {q : Start V}
    (hθ : IsSystem (E.sub (insert v J) H.greatest.upper) θ) (hq : IsLinkStart E J v θ q)
    {N : PerfMatching E.Port} (n1 : N.mate (H.port 0 false) = H.port 3 false)
    (n2 : N.mate (H.port 0 true) = H.port 1 false) (n3 : N.mate (H.port 2 false) = H.port 3 true)
    {M' : PerfMatching (E.sub (insert v J) H.greatest.upper).Port}
    (hM' : ∀ z, H.incl (M'.mate z) = N.mate (H.incl z))
    (e1 : Λ (x, false) = [x]) (e2 : Λ (x, true) = [x, v]) (e3 : Λ (s, false) = [s])
    (e4 : Λ (s, true) = [s, v, t]) (e5 : Λ (v, false) = [v, x]) (e7 : Λ (t, false) = [t, s, v])
    (e8 : Λ (t, true) = [t]) (e9 : (Λ q).getLast? = some s)
    (e10 : ∀ r : Start V, (r.1 ∈ J ∨ r = (v, true)) → r ≠ q → Λ r = θ r) :
    (∀ z w, Joined (fun p : (E.sub (insert v J) H.greatest.upper).Port => (θ p.1).getLast?) M' z w →
      Joined (fun p : E.Port => (Λ p.1).getLast?) N (H.incl z) (H.incl w)) ∧
    ∀ p : E.Port, Joined (fun p : E.Port => (Λ p.1).getLast?) N p (H.port 1 true) ∨
      ∃ z, H.incl z = p := by
  let T := E.sub (insert v J) H.greatest.upper
  let o : T.Port := ⟨(v, false), Finset.mem_insert_self _ _⟩
  let q' : T.Port := ⟨q, hq.mem⟩
  have L : ∀ (i j : Fin 4) (b c : Bool), (Λ (![x, s, v, t] i, b)).getLast? =
      (Λ (![x, s, v, t] j, c)).getLast? →
      Joined (fun p : E.Port => (Λ p.1).getLast?) N (H.port i b) (H.port j c) :=
    fun i j b c h => Joined.last h
  have a1 := L 3 1 true true (by change (Λ (t, true)).getLast? = (Λ (s, true)).getLast?; rw [e8, e4]; rfl)
  have a2 := (Joined.pair (t := fun p : E.Port => (Λ p.1).getLast?) n3).trans a1
  have a3 := (L 0 2 false false
    (by change (Λ (x, false)).getLast? = (Λ (v, false)).getLast?; rw [e1, e5]; rfl)).trans a2
  have a4 := (Joined.pair (t := fun p : E.Port => (Λ p.1).getLast?) n1).symm.trans a3
  have a5 := (L 0 3 true false
    (by change (Λ (x, true)).getLast? = (Λ (t, false)).getLast?; rw [e2, e7]; rfl)).trans a4
  have a6 := (Joined.pair (t := fun p : E.Port => (Λ p.1).getLast?) n2).symm.trans a5
  have inq : H.incl q' = ⟨q, H.greatest.upper hq.mem⟩ := H.incl_ne q' hq.ne
  have a7 : Joined (fun p : E.Port => (Λ p.1).getLast?) N (H.incl q') (H.port 1 true) := by
    rw [inq]
    refine Relation.ReflTransGen.trans (Joined.last ?_) a6
    change (Λ q).getLast? = (Λ (s, false)).getLast?
    rw [e9, e3]; rfl
  have a8 : Joined (fun p : E.Port => (Λ p.1).getLast?) N (H.incl o) (H.port 1 true) := by
    rw [H.incl_o o rfl]
  have lo : (θ o.1).getLast? = some v := by
    change (θ (v, false)).getLast? = some v
    rw [upper_arm_h H.greatest hθ]; rfl
  have hoq : o ≠ q' := fun e => hq.ne (congrArg Subtype.val e).symm
  have lv : ∀ z : T.Port, (θ z.1).getLast? = some v → z = o ∨ z = q' := by
    intro z hz
    have h1 := (hθ.getLast?_eq_iff (s := o) (t := z)).1 (lo.trans hz.symm)
    rwa [(hθ.mate_eq_iff (t := q')).2 ⟨hoq.symm, hq.last.trans lo.symm⟩] at h1
  have keep : ∀ z : T.Port, z ≠ o → z ≠ q' → Λ (H.incl z).1 = θ z.1 := by
    intro z h1 h2
    have h3 : z.1 ≠ (v, false) := fun e => h1 (Subtype.ext e)
    rw [H.incl_ne z h3]
    refine e10 z.1 ?_ fun e => h2 (Subtype.ext e)
    rcases Finset.mem_insert.1 z.2 with h | h
    · right
      obtain ⟨⟨y, b⟩, hy⟩ := z
      obtain rfl : y = v := h
      cases b
      · exact absurd rfl h3
      · rfl
    · exact Or.inl h
  refine ⟨fun z w h => ?_, fun p => ?_⟩
  · induction h with
    | refl => exact .refl
    | @tail b c _ h ih =>
      refine ih.trans ?_
      rcases h with h | h
      · have h : (θ b.1).getLast? = (θ c.1).getLast? := h
        by_cases hb : b = o ∨ b = q'
        · have hbv : (θ b.1).getLast? = some v := by
            rcases hb with rfl | rfl
            · exact lo
            · exact hq.last
          have k : ∀ z : T.Port, z = o ∨ z = q' →
              Joined (fun p : E.Port => (Λ p.1).getLast?) N (H.incl z) (H.port 1 true) := by
            rintro z (rfl | rfl)
            · exact a8
            · exact a7
          exact (k b hb).trans (k c (lv c (h.symm.trans hbv))).symm
        · have hc : ¬ (c = o ∨ c = q') := fun hc => hb (lv b (h.trans (by
            rcases hc with rfl | rfl
            · exact lo
            · exact hq.last)))
          push Not at hb hc
          refine Joined.last ?_
          rw [keep b hb.1 hb.2, keep c hc.1 hc.2, h]
      · exact Joined.pair (by rw [h, hM'])
  · rcases H.port_cases p with h | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr h
    · exact Or.inl a3
    · exact Or.inl a5
    · exact Or.inl a6
    · exact Or.inl a2
    · exact Or.inl a4
    · exact Or.inl a1

/-- **The exceptional matching in the proof of `lem:paw`**: `M` contains the pairs `ag`, `bc`, `eh`
after the transport along the `F`-words. -/
theorem exceptional (hT : IsFlexible (E.sub (insert v J) H.greatest.upper))
    (hv : ∃ j ∈ J, E.graph.Adj v j) (S : CrossWords E (four x s v t) J v) (M : PerfMatching E.Port)
    (n1 : (M.map S.perm).mate (H.port 0 false) = H.port 3 false)
    (n2 : (M.map S.perm).mate (H.port 0 true) = H.port 1 false)
    (n3 : (M.map S.perm).mate (H.port 2 false) = H.port 3 true) :
    ∃ σ, IsSystem E σ ∧ SysCloses E σ M := by
  let T := E.sub (insert v J) H.greatest.upper
  let o : T.Port := ⟨(v, false), Finset.mem_insert_self _ _⟩
  obtain ⟨M', hM'⟩ := H.exists_matching (M.map S.perm) n1 n2 n3
  obtain ⟨θ, hθ, hc⟩ := hT M'
  obtain ⟨q, hq⟩ := exists_linkStart H.greatest hθ
  by_cases hqv : q ≠ (v, true)
  · -- the first construction
    obtain ⟨Λ, L, e1, e2, e3, e4, e5, -, e7, e8, e9, e10⟩ := exists_join H hθ hq hqv
    obtain ⟨k1, k2⟩ := H.join_steps hθ hq n1 n2 n3 hM' e1 e2 e3 e4 e5 e7 e8 e9 e10
    have key : ∀ p : E.Port, Joined (fun p : E.Port => (Λ p.1).getLast?) (M.map S.perm) p
        (H.port 1 true) := fun p => by
      rcases k2 p with h | ⟨z, rfl⟩
      · exact h
      · rw [← H.incl_o o rfl]; exact k1 z o (hc z o)
    exact L.exists_system H S M fun p r => (key p).trans (key r).symm
  -- the second construction
  push Not at hqv
  subst hqv
  have t0 : θ (v, true) = [v] := by
    rcases hq.cases H.greatest hθ with h | ⟨r, -, h⟩
    · exact h.2
    · cases (Prod.mk.inj h).2
  have t1 : θ (v, false) = [v] := upper_arm_h H.greatest hθ
  let p₀ : T.Port := ⟨(v, true), Finset.mem_insert_self _ _⟩
  have lv : ∀ z : T.Port, (θ z.1).getLast? = some v → z = o ∨ z = p₀ := by
    intro z hz
    have h1 := (hθ.getLast?_eq_iff (s := o) (t := z)).1 (by
      rw [hz]; change (θ (v, false)).getLast? = _; rw [t1]; rfl)
    rwa [(hθ.mate_eq_iff (t := p₀)).2 ⟨fun e => absurd
      (congrArg (fun p : T.Port => p.1.2) e) (by simp [p₀, o]), by
      change (θ (v, true)).getLast? = (θ (v, false)).getLast?; rw [t0, t1]⟩] at h1
  -- an arm with `v` as inner vertex
  obtain ⟨j, hj, hvj⟩ := hv
  have h2 := hθ.edge_twice v j ⟨hvj, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hj⟩
  obtain ⟨q₁, hq₁⟩ := Finset.card_pos.1 (by rw [h2]; decide)
  obtain ⟨hq₁T, hu⟩ := Finset.mem_filter.1 hq₁
  have m1 : q₁.1 ∈ insert v J := OGraph.mem_starts.1 hq₁T
  have ne1 : q₁ ≠ (v, true) := by rintro rfl; rw [t0] at hu; simp at hu
  have ne2 : q₁ ≠ (v, false) := by rintro rfl; rw [t1] at hu; simp at hu
  have harm := hθ.arm q₁ hq₁T
  obtain ⟨Q, R, hQR⟩ := List.append_of_mem hu.mem.1
  have hQ : Q ≠ [] := by
    rintro rfl
    have := harm.1
    rw [hQR] at this
    have e : v = q₁.1 := by simpa using this
    obtain ⟨y, b⟩ := q₁
    obtain rfl : v = y := e
    cases b
    · exact ne2 rfl
    · exact ne1 rfl
  have hq₁v : (θ q₁).getLast? ≠ some v := fun h => by
    rcases lv ⟨q₁, m1⟩ h with e | e
    · exact ne2 (congrArg Subtype.val e)
    · exact ne1 (congrArg Subtype.val e)
  obtain ⟨θ', hθ'd⟩ : ∃ θ' : Start V → List V, θ' = fun r =>
      if r = q₁ then Q ++ [v] else if r = (v, true) then v :: R else θ r := ⟨_, rfl⟩
  have f1 : θ' q₁ = Q ++ [v] := by rw [hθ'd]; exact ite_eq_left rfl
  have f2 : θ' (v, true) = v :: R := by
    rw [hθ'd]; exact (ite_eq_right ne1.symm).trans (ite_eq_left rfl)
  have f3 : ∀ r, r ≠ q₁ → r ≠ (v, true) → θ' r = θ r := fun r h h' => by
    rw [hθ'd]; exact (ite_eq_right h).trans (ite_eq_right h')
  have hsw : TailSwap θ θ' q₁ (v, true) Q R [] [] v :=
    ⟨ne1, hQR, t0, f1, f2, f3⟩
  have hsuf : (v :: R).IsChain T.graph.Adj ∧ (v :: R).Nodup := by
    have h3 := harm.isChain
    have h4 := harm.nodup
    rw [hQR] at h3 h4
    exact ⟨h3.right_of_append, (List.nodup_append.1 h4).2.1⟩
  have hRT : ∀ u ∈ R, u ∈ insert v J := fun u hu => harm.mem_verts m1 u (by
    rw [hQR]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hu))
  have hRlt : ∀ u ∈ R, E.rank v < E.rank u := fun u hu => by
    refine lt_of_le_of_ne (H.greatest.le_upper (hRT u hu)) fun e => ?_
    have := E.rank_injOn (H.greatest.upper (Finset.mem_insert_self _ _))
      (H.greatest.upper (hRT u hu)) e
    subst this
    exact (List.nodup_cons.1 hsuf.2).1 hu
  have arm1 : IsArm T q₁ (θ' q₁) := by
    rw [f1]
    refine IsArm.of_append (q := R) ?_ (by simp)
    have := harm; rw [hQR] at this; simpa using this
  have arm2 : IsArm T (v, true) (θ' (v, true)) := by
    rw [f2]
    exact ⟨rfl, hsuf.1, hsuf.2, fun u hu => signOK_true.2 (hRlt u hu)⟩
  have mv : ((v, true) : Start V) ∈ T.starts := OGraph.mem_starts.2 (Finset.mem_insert_self _ _)
  have hθ' : IsSystem T θ' := by
    refine ⟨fun r hr => ?_, fun a b hab => ?_, fun a ha => ?_⟩
    · by_cases h3 : r = q₁
      · subst h3; exact arm1
      · by_cases h4 : r = (v, true)
        · subst h4; exact arm2
        · rw [f3 r h3 h4]; exact hθ.arm r hr
    · rw [card_edge_swap hsw hq₁T mv harm.nodup (hθ.arm _ mv).nodup arm1.nodup arm2.nodup hab.ne]
      exact hθ.edge_twice a b hab
    · rw [card_last_swap hsw hq₁T mv]
      exact hθ.term_twice a ha
  have hq' : IsLinkStart E J v θ' q₁ := ⟨m1, ne2, by rw [f1]; simp⟩
  have t1' : θ' (v, false) = [v] := (f3 _ ne2.symm (by simp)).trans t1
  -- every start of `T` is joined to `v⁻` or to `v⁺` with respect to `θ'`
  have hor : ∀ z : T.Port, Joined (fun p : T.Port => (θ' p.1).getLast?) M' z o ∨
      Joined (fun p : T.Port => (θ' p.1).getLast?) M' z p₀ := by
    intro z
    have hz : Joined (fun p : T.Port => (θ p.1).getLast?) M' o z := hc o z
    induction hz with
    | refl => exact Or.inl .refl
    | @tail b c _ h ih =>
      rcases h with h | h
      · have h : (θ b.1).getLast? = (θ c.1).getLast? := h
        by_cases c1 : c = o
        · exact Or.inl (c1 ▸ .refl)
        by_cases c2 : c = p₀
        · exact Or.inr (c2 ▸ .refl)
        have b1 : b ≠ o := fun e => by
          rcases lv c (by
            rw [← h, e]; change (θ (v, false)).getLast? = _; rw [t1]; rfl) with e | e
          · exact c1 e
          · exact c2 e
        have b2 : b ≠ p₀ := fun e => by
          rcases lv c (by
            rw [← h, e]; change (θ (v, true)).getLast? = _; rw [t0]; rfl) with e | e
          · exact c1 e
          · exact c2 e
        have b2' : b.1 ≠ (v, true) := fun e => b2 (Subtype.ext e)
        have c2' : c.1 ≠ (v, true) := fun e => c2 (Subtype.ext e)
        by_cases c3 : c.1 = q₁
        · left
          refine Joined.last ?_
          change (θ' c.1).getLast? = (θ' (v, false)).getLast?
          rw [c3, f1, t1']; simp
        by_cases b3 : b.1 = q₁
        · right
          refine Joined.last ?_
          change (θ' c.1).getLast? = (θ' (v, true)).getLast?
          rw [f3 _ c3 c2', ← h, b3, f2, hQR, getLast?_cut]
        · have h5 : Joined (fun p : T.Port => (θ' p.1).getLast?) M' c b := by
            refine Joined.last ?_
            rw [f3 _ c3 c2', f3 _ b3 b2', h]
          exact ih.imp h5.trans h5.trans
      · have h5 : Joined (fun p : T.Port => (θ' p.1).getLast?) M' c b := (Joined.pair h.symm).symm
        exact ih.imp h5.trans h5.trans
  obtain ⟨Λ, L, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := exists_join H hθ' hq' ne1
  obtain ⟨k1, k2⟩ := H.join_steps hθ' hq' n1 n2 n3 hM' e1 e2 e3 e4 e5 e7 e8 e9 e10
  have inp : H.incl p₀ = H.port 2 true := H.incl_ne p₀ (by simp [p₀])
  have hall : ∀ p : E.Port, Joined (fun p : E.Port => (Λ p.1).getLast?) (M.map S.perm) p
      (H.port 1 true) ∨ Joined (fun p : E.Port => (Λ p.1).getLast?) (M.map S.perm) p
      (H.port 2 true) := fun p => by
    rcases k2 p with h | ⟨z, rfl⟩
    · exact Or.inl h
    · rw [← H.incl_o o rfl, ← inp]
      exact (hor z).imp (k1 z o) (k1 z p₀)
  by_cases hj' : Joined (fun p : E.Port => (Λ p.1).getLast?) (M.map S.perm) (H.port 1 true)
      (H.port 2 true)
  · -- possibility (I)
    have key : ∀ p : E.Port, Joined (fun p : E.Port => (Λ p.1).getLast?) (M.map S.perm) p
        (H.port 2 true) := fun p => (hall p).elim (fun h => h.trans hj') id
    exact L.exists_system H S M fun p r => (key p).trans (key r).symm
  · -- possibility (II)
    have hsv : s ≠ v := H.asv.ne
    have ne3 : ((s, true) : Start V) ≠ (v, true) := by simp [hsv]
    obtain ⟨Λ', hΛ'd⟩ : ∃ Λ' : Start V → List V, Λ' = fun r =>
        if r = (s, true) then [s] ++ v :: R else if r = (v, true) then [] ++ v :: [t] else Λ r :=
      ⟨_, rfl⟩
    have g1 : Λ' (s, true) = [s] ++ v :: R := by rw [hΛ'd]; exact ite_eq_left rfl
    have g2 : Λ' (v, true) = [] ++ v :: [t] := by
      rw [hΛ'd]; exact (ite_eq_right ne3.symm).trans (ite_eq_left rfl)
    have g3 : ∀ r, r ≠ (s, true) → r ≠ (v, true) → Λ' r = Λ r := fun r h h' => by
      rw [hΛ'd]; exact (ite_eq_right h).trans (ite_eq_right h')
    have ms : s ∈ E.verts := (H.verts s).2 (by simp)
    have mv' : v ∈ E.verts := (H.verts v).2 (by simp)
    have L' : LocalSys E x s v t J Λ' := by
      refine L.swap (s₁ := (s, true)) (s₂ := (v, true)) (A := [s]) (B := [t]) (C := []) (B' := R)
        (c := v) ⟨ne3, e4, e6.trans f2, g1, g2, g3⟩ ms mv' ?_ ?_ (fun j _ => by simp) ?_
      · rw [g1]
        have hs' : ∀ u ∈ v :: R, u ∈ insert v J := by
          intro u hu
          rcases List.mem_cons.1 hu with rfl | hu
          · exact Finset.mem_insert_self _ _
          · exact hRT u hu
        refine ⟨rfl, ?_, ?_, fun u hu => ?_⟩
        · exact List.isChain_cons_cons.2 ⟨H.asv, hsuf.1.imp fun a b h => h.1⟩
        · exact List.nodup_cons.2 ⟨fun h => H.notMem_upper (hs' s h), hsuf.2⟩
        · have := H.greatest.le_upper (hs' u hu)
          have := H.sv
          rw [signOK_true]; omega
      · rw [g2]
        exact (isArm_pair (s := (v, true))).2 ⟨H.avt, signOK_true.2 H.vt⟩
      · have hxv := H.axv.ne
        have hxs : x ≠ s := by rintro rfl; exact lt_irrefl _ H.xs
        exact ⟨by simp [hxs.symm], by simp [hxv.symm]⟩
    refine L'.exists_system H S M (reach_of_swap_last L.paired (a := H.port 1 true)
      (b := H.port 2 true) ?_ ?_ (fun p h h' => ?_) hall hj')
    · change (Λ' (s, true)).getLast? = (Λ (v, true)).getLast?
      rw [g1, e6, f2, getLast?_cut]
    · change (Λ' (v, true)).getLast? = (Λ (s, true)).getLast?
      rw [g2, e4]; rfl
    · rw [g3 p.1 (fun e => h (Subtype.ext e)) fun e => h' (Subtype.ext e)]

/-- **Lemma `lem:paw` (A triangle beside the root).**  Let `T` be the ordered graph induced on
`v + J`, with smallest vertex `v`, let its order be flexible, and let `v` have a neighbour in `J`.
The graph `G*` arises by adding `x, s, t`, the triangle `vst`, the edge `xv` and edges from `x` to
an arbitrary subset of `J`.  Then the order `x, s, v, t, J` is flexible. -/
theorem isFlexible_paw (hT : IsFlexible (E.sub (insert v J) H.greatest.upper))
    (hv : ∃ j ∈ J, E.graph.Adj v j) : IsFlexible E := fun M => by
  obtain ⟨S⟩ := exists_spanWords
    (E.restrict (crossGraph E (four x s v t) J v) crossGraph_le)
  by_cases h : (M.map S.perm).mate (H.port 0 false) = H.port 3 false ∧
      (M.map S.perm).mate (H.port 0 true) = H.port 1 false ∧
      (M.map S.perm).mate (H.port 2 false) = H.port 3 true
  · exact H.exceptional hT hv S M h.1 h.2.1 h.2.2
  · exact H.regular hT S M h

end PawSetup

end Eppdc.Long
