module

public import Eppdc.Sweep.Closing
public import Eppdc.Compute
public import Eppdc.CutsStatements
public import Mathlib.Data.Fintype.Sort

/-!
# Lemma `cuts:sweep` (Two sweeps)

* `exists_enum`, `exists_chain`: the contacts of `x` in increasing order.
* `flexible_row`: the matchings of the row of sources and targets form a flexible set
  (Lemmas `lem:lists` and `lem:rows`).
* `exists_upTo`: the excluded pair of `lem:four` in case (ii).
* `sweep`: Lemma `cuts:sweep`.
-/

@[expose] public section

namespace Eppdc.Sweep

open Eppdc SimpleGraph PerfMatching Joining Branch _root_.Eppdc.Star

universe u

variable {V : Type u} {E : OGraph V} {v x j : V} {J N U : Finset V}

/-! ### The two rows -/

/-- An enumeration of a set of vertices in increasing order. -/
theorem exists_enum (E : OGraph V) (A : Finset V) (hA : A ⊆ E.verts) :
    ∃ (n : ℕ) (f : Fin n ≃ {t // t ∈ A}), ∀ i k, i < k → E.rank (f i).1 < E.rank (f k).1 := by
  classical
  let _ : LinearOrder {t // t ∈ A} := LinearOrder.lift' (fun t => E.rank t.1) fun a b h =>
    Subtype.ext (E.rank_injOn (hA a.2) (hA b.2) h)
  let f := monoEquivOfFin {t // t ∈ A} rfl
  exact ⟨_, f.toEquiv, fun i k h => f.strictMono h⟩

/-- The chain of the contacts of `x`: every contact is fed by the preceding one, the smallest contact
is fed by the port `F`, and the arm at the greatest contact stops at `x`. -/
theorem exists_chain (E : OGraph V) (A : Finset V) (hA : A ⊆ E.verts) :
    ∃ p : Option {t // t ∈ A} ≃ Option {t // t ∈ A},
      ∀ t t', p (some t) = some t' → E.rank t'.1 < E.rank t.1 := by
  obtain ⟨n, f, hf⟩ := exists_enum E A hA
  refine ⟨(Equiv.optionCongr f.symm).trans ((finSuccEquivLast.symm.trans (finSuccEquiv n)).trans
    (Equiv.optionCongr f)), fun t t' h => ?_⟩
  obtain ⟨i, rfl⟩ := f.surjective t
  obtain ⟨k, rfl⟩ := f.surjective t'
  refine hf k i ?_
  have h1 : finSuccEquiv n i.castSucc = some k := by
    have h2 : (finSuccEquiv n i.castSucc).map f = some (f k) := by
      change Option.map f (finSuccEquiv n (finSuccEquivLast.symm
        (Option.map f.symm (some (f i))))) = some (f k) at h
      rwa [Option.map_some, f.symm_apply_apply, finSuccEquivLast_symm_some] at h
    obtain ⟨k', h3, h4⟩ := Option.map_eq_some_iff.1 h2
    rw [h3, f.injective h4]
  rw [← Equiv.eq_symm_apply, finSuccEquiv_symm_some] at h1
  have h2 := congrArg Fin.val h1
  simp only [Fin.val_castSucc, Fin.val_succ] at h2
  exact Fin.lt_def.2 (by omega)

/-- **The row of `cuts:row`.**  The matchings of the bijections with `cuts:row` contain the matchings
of a row with nested lists. -/
theorem flexible_row (E : OGraph V) (A : Finset V) (hA : A ⊆ E.verts) :
    Flexible (partialMatching (St := Unit) '' {ρ : {u // u ∈ A} ⊕ Bool ≃ {u // u ∈ A} ⊕ (Unit × Bool) |
      ∀ u m, ρ (Sum.inl u) = Sum.inl m → E.rank m.1 < E.rank u.1}) ∧
    ({ρ : {u // u ∈ A} ⊕ Bool ≃ {u // u ∈ A} ⊕ (Unit × Bool) |
      ∀ u m, ρ (Sum.inl u) = Sum.inl m → E.rank m.1 < E.rank u.1}).Nonempty := by
  obtain ⟨n, f, hf⟩ := exists_enum E A hA
  let e : {u // u ∈ A} ⊕ Bool ≃ Fin (n + 2) :=
    (Equiv.sumCongr f.symm finTwoEquiv.symm).trans finSumFinEquiv
  let e' : {u // u ∈ A} ⊕ (Unit × Bool) ≃ Fin (n + 2) :=
    (((Equiv.sumCongr f.symm ((Equiv.punitProd Bool).trans finTwoEquiv.symm)).trans
      (Equiv.sumComm _ _)).trans finSumFinEquiv).trans (finCongr (Nat.add_comm 2 n))
  have he : ∀ i, (e (Sum.inl (f i)) : ℕ) = i := fun i => by simp [e]
  have he' : ∀ i, (e' (Sum.inl (f i)) : ℕ) = 2 + i := fun i => by simp [e', Nat.add_comm]
  have hsub : nestedListsOn e e' ⊆ {ρ | ∀ u m, ρ (Sum.inl u) = Sum.inl m →
      E.rank m.1 < E.rank u.1} := by
    intro ρ hρ u m h
    obtain ⟨i, rfl⟩ := f.surjective u
    obtain ⟨k, rfl⟩ := f.surjective m
    have h1 := hρ (Sum.inl (f i))
    rw [h, he, he'] at h1
    exact hf k i (Fin.lt_def.2 (by omega))
  exact ⟨(flexible_row_nestedLists (Equiv.refl _) e e').mono (Set.image_mono hsub),
    (nestedListsOn_nonempty e e').mono hsub⟩

/-! ### Case (ii) -/

/-- The excluded pair in case (ii): the systems on `J` close every matching that does not contain the
pair `{i, d}`, where `d = u⁻` for a contact `u ≠ j`, and a further start `k = u'⁻` of this kind lies
outside the pair. -/
theorem exists_upTo [DecidableEq V] (hfour : FourStatement) (hJ : J ⊆ E.verts)
    (hmax : ∀ y ∈ J, E.rank y ≤ E.rank j) (h : IsFourOrder E J) :
    ∃ i d k : (E.sub J hJ).Port, i ≠ d ∧ k ≠ i ∧ k ≠ d ∧ (d.1.1 ≠ j ∧ d.1.2 = false) ∧
      (k.1.1 ≠ j ∧ k.1.2 = false) ∧ OrderUpTo (E.sub J hJ) i d := by
  obtain ⟨H, e, hH, hlt, hmem, hadj⟩ := h
  have hinj : Function.Injective e := by
    intro a b hab
    rcases lt_trichotomy a b with h | h | h
    · have := hlt a b h; rw [hab] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := hlt b a h; rw [hab] at this; exact absurd this (lt_irrefl _)
  have hne : ∀ a : Fin 4, a ≠ 3 → e a ≠ j := fun a ha hab => by
    have h1 := hlt a 3 (by clear hab; revert ha; revert a; decide)
    have h2 := hmax _ ((hmem _).2 ⟨3, rfl⟩)
    rw [hab] at h1
    exact absurd h1 (not_lt.2 h2)
  have hJe : ∀ a, e a ∈ J := fun a => (hmem _).2 ⟨a, rfl⟩
  let I : Compute.OGraph.Iso (natOrder H) (E.sub J hJ) :=
    Compute.finIso H (E.sub J hJ) ⟨e, hinj⟩
      (by ext y; simp [hmem])
      (fun a b => by
        change _ ↔ (E.sub J hJ).graph.Adj (e a) (e b)
        rw [sub_adj, hadj]
        exact ⟨fun h => ⟨h, hJe a, hJe b⟩, fun h => h.1⟩) hlt
  have key : ∀ (a d k : Fin 4), a ≠ d → k ≠ a → k ≠ d → d ≠ 3 → k ≠ 3 →
      OrderFlexibleUpTo (natOrder H) (natPort H (a, false)) (natPort H (d, false)) →
      ∃ i d k : (E.sub J hJ).Port, i ≠ d ∧ k ≠ i ∧ k ≠ d ∧ (d.1.1 ≠ j ∧ d.1.2 = false) ∧
        (k.1.1 ≠ j ∧ k.1.2 = false) ∧ OrderUpTo (E.sub J hJ) i d := by
    intro a d k h1 h2 h3 h4 h5 h6
    have hp : ∀ {a b : Fin 4}, a ≠ b →
        (⟨(e a, false), hJe a⟩ : (E.sub J hJ).Port) ≠ ⟨(e b, false), hJe b⟩ := fun h h' =>
      h (hinj (congrArg (fun s : (E.sub J hJ).Port => s.1.1) h'))
    exact ⟨⟨(e a, false), hJe a⟩, ⟨(e d, false), hJe d⟩, ⟨(e k, false), hJe k⟩, hp h1, hp h2, hp h3,
      ⟨hne d h4, rfl⟩, ⟨hne k h5, rfl⟩, I.flexibleUpTo_mp h6⟩
  obtain ⟨f1, f2, f3⟩ := hfour
  rcases hH with rfl | rfl | rfl
  · exact key 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) f1
  · exact key 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (OrderUpTo.symm f2)
  · exact key 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) f3

/-! ### The lemma -/

/-- The choice of a system on `J` and of a bijection `ρ` for a matching `N'` of the first and the
third group. -/
theorem exists_choice [DecidableEq V] {opt : Bool} (hfour : FourStatement)
    (S : Setup E v x j J N U opt) (hJ : J ⊆ E.verts) (hU : U.Nonempty)
    (h : IsFlexible (E.sub J hJ) ∨ (IsFourOrder E J ∧ ∀ y ∈ J, E.graph.Adj v y))
    (N' : PerfMatching ((E.sub J hJ).Port ⊕ (({u // u ∈ U} ⊕ Bool) ⊕ {u // u ∈ U})))
    (hN : ∀ u : {u // u ∈ U},
      N'.mate (Sum.inl ⟨(u.1, false), S.U_sub u.2⟩) = Sum.inr (Sum.inr u)) :
    ∃ (σ : Start V → List V) (hσ : IsSystem (E.sub J hJ) σ)
      (ρ : {u // u ∈ U} ⊕ Bool ≃ {u // u ∈ U} ⊕ (Unit × Bool)),
      (∀ u m, ρ (Sum.inl u) = Sum.inl m → E.rank m.1 < E.rank u.1) ∧
      (hσ.terminalMatching.sum (partialMatching ρ)).Closes N' := by
  obtain ⟨h1, h2⟩ := flexible_row E U fun _ h => S.J_mem (S.U_sub h)
  have h3 := h2.image (partialMatching (St := Unit))
  rcases h with h | ⟨h, hv⟩
  · obtain ⟨u, hu⟩ := hU
    obtain ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨ρ, hρ, rfl⟩, hc⟩ :=
      exists_sum_closes (isFlexible_iff.1 h) h1 h3 ⟨_, _, hN ⟨u, hu⟩⟩
    exact ⟨σ, hσ, ρ, hρ, hc⟩
  · obtain ⟨i, d, k, e1, e2, e3, hd, hk, hup⟩ := exists_upTo hfour hJ S.le_j h
    have hy : ∀ d : (E.sub J hJ).Port, d.1.1 ≠ j ∧ d.1.2 = false →
        ∃ y, N'.mate (Sum.inl d) = Sum.inr y := by
      rintro ⟨⟨y, b⟩, hy⟩ ⟨h4, h5⟩
      obtain rfl : b = false := h5
      exact ⟨_, hN ⟨y, (S.mem_U y).2 ⟨hy, h4, hv y hy⟩⟩⟩
    have : Nonempty (PerfMatching (({u // u ∈ U} ⊕ Bool) ⊕ {u // u ∈ U})) := ⟨h3.some⟩
    obtain ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨ρ, hρ, rfl⟩, hc⟩ := exists_sum_closes_of_upTo
      (four_le_card_port (K := E.sub J hJ) d.2 S.j_mem hd.1) e1 e2 e3 (orderUpTo_iff.1 hup) h1
      (hy d hd) (hy k hk)
    exact ⟨σ, hσ, ρ, hρ, hc⟩

/-- **Lemma `cuts:sweep` (Two sweeps).** -/
theorem sweep (hfour : FourStatement) : SweepStatement.{u} := by
  classical
  intro V _ E v x j J hJ hV hvJ hxJ hvx hlt hj hmax avx avj axj hcv _ hcase
  let U := J.filter fun y => y ≠ j ∧ E.graph.Adj v y
  let N : Bool → Finset V := fun opt => J.filter fun y => E.graph.Adj x y ∧ (opt = true ∨ y ≠ j)
  have S : ∀ opt, Setup E v x j J (N opt) U opt := fun opt =>
    ⟨hV, hvJ, hxJ, hvx, fun y hy => (hlt y hy).1, fun y hy => (hlt y hy).2, hj, hmax, avx, avj, axj,
      fun y => Finset.mem_filter, fun y => Finset.mem_filter⟩
  have hU : U.Nonempty := by
    obtain ⟨y, h1, h2, h3⟩ := hcv
    exact ⟨y, Finset.mem_filter.2 ⟨h1, h2, h3⟩⟩
  -- an initial choice for each option
  have hc₀ : ∀ opt, Nonempty (Choice E (N opt) U) := fun opt => by
    obtain ⟨p, hp⟩ := exists_chain E (N opt) fun _ h => (S opt).J_mem ((S opt).N_sub h)
    obtain ⟨ρ, hρ⟩ := (flexible_row E U fun _ h => (S opt).J_mem ((S opt).U_sub h)).2
    exact ⟨⟨p, ρ, hp, hρ⟩⟩
  let 𝔖 : Set (Start V → List V) := {τ | IsRelaxedSystem E {(v, false)} τ ∧
    2 ≤ (τ (v, false)).length ∧ ∃ w, τ (v, true) = v :: x :: w}
  have hmem : ∀ opt (c : Choice E (N opt) U) σ, IsSystem (E.sub J hJ) σ →
      family ((S opt).ports c) (word v x opt c σ) ∈ 𝔖 := by
    intro opt c σ hσ
    have h1 := family_apply ((S opt).ports c) (word v x opt c σ) (.chain (c.p.symm none))
    have h2 := family_apply ((S opt).ports c) (word v x opt c σ) .g
    rw [Setup.ports_val] at h1 h2
    refine ⟨(S opt).isRelaxedSystem c hJ hσ, ?_, ?_⟩
    · change 2 ≤ (family _ _ (startOf v x c (.g : Idx J (N opt) U j))).length
      rw [h2]
      have h3 : σ (j, false) ≠ [] := ((S opt).arm hJ hσ .cg).ne_nil
      have h4 := List.length_pos_iff.2 h3
      cases opt
      · simp only [word, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · simp only [word, ite_true, List.length_cons]; omega
    · have h3 : startOf v x c (.chain (c.p.symm none) : Idx J (N opt) U j) = (v, true) := by
        simp [startOf]
      rw [h3] at h1
      rw [h1]
      exact ⟨_, by simp only [word, Equiv.apply_symm_apply, hd_none]; rfl⟩
  refine ⟨𝔖, ⟨(S true).v_mem, fun u hu => ?_, ⟨fun τ h => h.1, fun M => ?_⟩, fun τ h => ?_⟩,
    fun τ h => ?_⟩
  · rcases (hV u).1 hu with rfl | rfl | hu
    · exact le_rfl
    · exact (S true).v_lt_x.le
    · exact (hlt u hu).1.le
  · -- the option for which `M` does not pair the two ports whose words stop at `x`
    obtain ⟨opt, c₀, hM⟩ : ∃ opt, ∃ c₀ : Choice E (N opt) U,
        M.mate ((S opt).ports c₀ (.chain none)) ≠ (S opt).ports c₀ .xp := by
      obtain ⟨cA⟩ := hc₀ true
      obtain ⟨cB⟩ := hc₀ false
      by_contra hno
      push Not at hno
      have hA := hno true cA
      have hB := hno false cB
      have h1 : ((S true).ports cA .xp) = (S false).ports cB .xp := Subtype.ext rfl
      have h2 := congrArg Subtype.val (M.injective (hA.trans (h1.trans hB.symm)))
      have h2 : hd v (cA.p none) = hd v (cB.p none) := congrArg Prod.fst h2
      have hjA : j ∈ N true := Finset.mem_filter.2 ⟨hj, axj, Or.inl rfl⟩
      have h3 : cA.p none = some ⟨j, hjA⟩ := by
        rw [← Equiv.eq_symm_apply]
        rcases h : cA.p.symm (some ⟨j, hjA⟩) with _ | t
        · rfl
        · have h4 := cA.p_lt t ⟨j, hjA⟩ (by rw [← h, Equiv.apply_symm_apply])
          exact absurd h4 (not_lt.2 (hmax _ ((S true).N_sub t.2)))
      rw [h3, hd_some] at h2
      rcases h : cB.p none with _ | t <;> rw [h] at h2
      · exact hvJ (by rw [← show j = v from h2]; exact hj)
      · have h4 := (Finset.mem_filter.1 t.2).2.2
        rcases h4 with h4 | h4
        · cases h4
        · exact h4 h2.symm
    obtain ⟨c, σ, hσ, hcl⟩ := (S opt).exists_family hJ c₀ M hM
      (exists_choice hfour (S opt) hJ hU (hcase.imp id fun h => ⟨h.1, fun y hy => (h.2 y hy).1⟩))
    exact ⟨_, hmem opt c σ hσ, hcl⟩
  · obtain ⟨-, h1, w, h2⟩ := h
    exact ⟨by rw [h2]; simp, h1⟩
  · obtain ⟨-, -, w, h2⟩ := h
    rw [h2]; rfl

end Eppdc.Sweep
