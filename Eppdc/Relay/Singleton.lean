module

public import Eppdc.Relay.TwoMarks

/-!
# A single vertex on top of a relay

* `Relayed.dbl_top`: Lemma `cuts:singleton` (A single vertex on top).
-/

@[expose] public section

namespace Eppdc.Relay

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {r : V → ℤ} {v x j t : V} {K : Finset V}

/-- The two matchings of the group `T_μ`: `inl true` is `τ`, `inl false` is `μ`, `inr true` is `x⁺`
and `inr false` is `j⁺`.  Option `A` is `o = true`. -/
def topMatching (o : Bool) : PerfMatching (Bool ⊕ Bool) where
  mate s := match o, s with
    | true, Sum.inl c => Sum.inl (!c)
    | true, Sum.inr c => Sum.inr (!c)
    | false, Sum.inl c => Sum.inr c
    | false, Sum.inr c => Sum.inl c
  mate_mate := by revert o; decide
  mate_ne := by revert o; decide

theorem flexible_topMatching : Flexible {A | ∃ o, A = topMatching o} :=
  flexible_of_card_four (by decide) ⟨true, rfl⟩ ⟨false, rfl⟩ fun e => by
    have := congrArg (fun A : PerfMatching (Bool ⊕ Bool) => A.mate (Sum.inl true)) e
    revert this; decide

/-- The family of `cuts:singleton` with `λ = (v, l)`, `μ = (v, !l)`; option `A` is `o = true`. -/
structure IsTopFam (v x j t : V) (K : Finset V) (Λ Φ : Start V → List V) (l o : Bool) : Prop where
  at_l : Φ (v, l) = v :: Λ (x, false)
  jm : Φ (j, false) = j :: Λ (v, false)
  xp : Φ (x, true) = [x]
  at_t : Φ (t, true) = if o then app (Λ (t, true)) [x, j] else Λ (t, true)
  jp : Φ (j, true) = if o then [j, x] else [j]
  at_m : Φ (v, !l) = if o then [v, j] else [v, x, j]
  xm : Φ (x, false) = if o then x :: Λ (v, true) else x :: j :: Λ (v, true)
  other : ∀ s : Start V, s.1 ∈ K → s ≠ (t, true) → Φ s = Λ s

theorem top_arith {y : V} {o : Bool} {a b c T T' : ℕ} (hvj : v ≠ j) (hvx : v ≠ x) (hjx : j ≠ x)
    (hvK : v ∉ K) (hjK : j ∉ K) (hxK : x ∉ K)
    (s1 : T' + (if y = x then 1 else 0) = T + if y = (if o then j else x) then 1 else 0)
    (s4 : (if y ∈ insert v K then 2 else 0) + (if y = x then 1 else 0) = a + (b + c + T)) :
    a + (if y = j then 1 else 0) + ((if y = (if o then x else j) then 1 else 0) + c +
      ((if y = x then 1 else 0) + b + T')) = if y ∈ insert v (insert j (insert x K)) then 2 else 0 := by
  simp only [Finset.mem_insert] at s4 ⊢
  by_cases e1 : y = v
  · subst e1
    cases o <;> simp only [hvj, hvx, ite_true, ite_false, true_or, Bool.false_eq_true] at * <;> omega
  by_cases e2 : y = j
  · subst e2
    cases o <;> simp only [hjx, e1, hjK, ite_true, ite_false, or_true, or_false,
      Bool.false_eq_true] at * <;> omega
  by_cases e3 : y = x
  · subst e3
    cases o <;> simp only [e1, e2, hxK, ite_true, ite_false, or_true, or_false,
      Bool.false_eq_true] at * <;> omega
  · cases o <;> simp only [e1, e2, e3, ite_true, ite_false, false_or, Bool.false_eq_true] at * <;>
      omega

set_option maxHeartbeats 1000000 in
/-- **Lemma `cuts:singleton` (A single vertex on top).**  Let `vjx` be a triangle and let `K` be a
relayed ordered graph with respect to `v, x`, disjoint from `{v, j, x}`, such that `j` has no
neighbours in `K`.  Then the order `v, K, j, x` is strongly double. -/
theorem Relayed.dbl_top (h : Relayed G r v x K) (hvj : G.Adj v j) (hvx : G.Adj v x) (hjx : G.Adj j x)
    (hvK : v ∉ K) (hjK : j ∉ K) (hxK : x ∉ K) (hno : ∀ y ∈ K, ¬ G.Adj j y) (h1 : ∀ y ∈ K, r y < r j)
    (h2 : r j < r x) : Dbl G r v (insert j (insert x K)) := by
  classical
  obtain ⟨t, T, hK⟩ := h
  have ht := T.mem
  intro M
  let Q := insert j (insert x K)
  have iK : ∀ {u}, u ∈ K → u ∈ Q := fun h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have ij : j ∈ Q := Finset.mem_insert_self _ _
  have ix : x ∈ Q := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hjQ : j ∉ insert x K := by rw [Finset.mem_insert]; exact fun h => h.elim hjx.ne hjK
  have hvQ : v ∉ Q := by
    rw [Finset.mem_insert, Finset.mem_insert]
    exact fun h => h.elim hvj.ne fun h => h.elim hvx.ne hvK
  have hxv : x ∉ insert v K := by rw [Finset.mem_insert]; exact fun h => h.elim hvx.ne.symm hxK
  let P := (st (insert v Q) : Finset (Start V))
  let S := (relayPort v x K t : Finset (Start V))
  have pP : ∀ {u : V}, u = v ∨ u ∈ Q → ∀ c, ((u, c) : Start V) ∈ P := fun h c =>
    mem_st.2 (Finset.mem_insert.2 h)
  have ntv := memNe ht hvK
  have ntx := memNe ht hxK
  have ntj := memNe ht hjK
  have mv : ∀ b, ((v, b) : Start V) ∈ S := fun b => Finset.mem_erase.2 ⟨startNe ntv.symm _ _,
    Finset.mem_insert_of_mem (mem_st.2 (Finset.mem_insert_self _ _))⟩
  have mx : ((x, false) : Start V) ∈ S :=
    Finset.mem_erase.2 ⟨startNe ntx.symm _ _, Finset.mem_insert_self _ _⟩
  have mK : ∀ s : Start V, s.1 ∈ K → s ≠ (t, true) → s ∈ S := fun s hs h => Finset.mem_erase.2 ⟨h,
    Finset.mem_insert_of_mem (mem_st.2 (Finset.mem_insert_of_mem hs))⟩
  have hS : ∀ s ∈ S, s = (x, false) ∨ s = (v, true) ∨ s = (v, false) ∨ (s.1 ∈ K ∧ s ≠ (t, true)) := by
    rintro ⟨u, b⟩ hs
    obtain ⟨hs1, hs2⟩ := Finset.mem_erase.1 hs
    rcases Finset.mem_insert.1 hs2 with h5 | h5
    · exact Or.inl h5
    rcases Finset.mem_insert.1 (mem_st.1 h5) with e | h5
    · obtain rfl : u = v := e
      cases b
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨h5, hs1⟩))
  -- the choice of `λ` and `μ`
  obtain ⟨l, p, hp, hq⟩ : ∃ l, ∃ p : P, (p.1 = (t, true) ∨ p.1 = (v, !l) ∨ p.1 = (x, true) ∨
      p.1 = (j, true)) ∧ ¬ ((M.mate p).1 = (t, true) ∨ (M.mate p).1 = (v, !l) ∨
      (M.mate p).1 = (x, true) ∨ (M.mate p).1 = (j, true)) := by
    let F : P := ⟨(v, true), pP (Or.inl rfl) _⟩
    have hF : ∀ {u : V} {c : Bool}, u ≠ v → F.1 ≠ (u, c) := fun h => startNe h.symm _ _
    by_cases h5 : (M.mate F).1 = (t, true) ∨ (M.mate F).1 = (x, true) ∨ (M.mate F).1 = (j, true)
    · refine ⟨true, M.mate F, by tauto, ?_⟩
      rw [M.mate_mate]
      rintro (h | h | h | h)
      · exact hF ntv h
      · cases h
      · exact hF hvx.ne.symm h
      · exact hF hvj.ne.symm h
    · refine ⟨false, F, Or.inr (Or.inl rfl), ?_⟩
      have h6 : (M.mate F).1 ≠ (v, true) := fun e => M.mate_ne F (Subtype.ext e)
      rintro (h | h | h | h)
      · exact h5 (Or.inl h)
      · exact h6 h
      · exact h5 (Or.inr (Or.inl h))
      · exact h5 (Or.inr (Or.inr h))
  -- the names of the ports
  let d₀ : Start V → Start V := fun s => if s = (x, false) then (v, l) else
    if s = (v, true) then (x, false) else if s = (v, false) then (j, false) else s
  have dx : d₀ (x, false) = (v, l) := ite_eq_left rfl
  have da : d₀ (v, true) = (x, false) := by simp [d₀, hvx.ne]
  have db : d₀ (v, false) = (j, false) := by simp [d₀, hvx.ne]
  have dK : ∀ s : Start V, s.1 ∈ K → d₀ s = s := fun s hs => by
    have n1 : ∀ c, s ≠ (x, c) := fun c e => hxK (by rw [e] at hs; exact hs)
    have n2 : ∀ c, s ≠ (v, c) := fun c e => hvK (by rw [e] at hs; exact hs)
    simp [d₀, n1, n2]
  have dP : ∀ s : S, d₀ s.1 ∈ P := by
    rintro ⟨s, hs⟩
    rcases hS s hs with rfl | rfl | rfl | ⟨h5, h6⟩
    · rw [dx]; exact pP (Or.inl rfl) _
    · rw [da]; exact pP (Or.inr ix) _
    · rw [db]; exact pP (Or.inr ij) _
    · rw [dK _ h5]; exact mem_st.2 (Finset.mem_insert_of_mem (iK h5))
  let d : S ⊕ (Bool ⊕ Bool) → P
    | Sum.inl s => ⟨d₀ s.1, dP s⟩
    | Sum.inr (Sum.inl true) => ⟨(t, true), pP (Or.inr (iK ht)) _⟩
    | Sum.inr (Sum.inl false) => ⟨(v, !l), pP (Or.inl rfl) _⟩
    | Sum.inr (Sum.inr true) => ⟨(x, true), pP (Or.inr ix) _⟩
    | Sum.inr (Sum.inr false) => ⟨(j, true), pP (Or.inr ij) _⟩
  have dsurj' : ∀ q : P, (∃ s, d (Sum.inl s) = q) ∨ (q.1 = (t, true) ∨ q.1 = (v, !l) ∨
      q.1 = (x, true) ∨ q.1 = (j, true)) := by
    rintro ⟨⟨u, c⟩, hu⟩
    rcases Finset.mem_insert.1 (mem_st.1 hu) with e | hu'
    · obtain rfl : u = v := e
      rcases Bool.eq_or_eq_not c l with rfl | rfl
      · exact Or.inl ⟨⟨_, mx⟩, Subtype.ext dx⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
    rcases Finset.mem_insert.1 hu' with e | hu'
    · obtain rfl : u = j := e
      cases c
      · exact Or.inl ⟨⟨_, mv false⟩, Subtype.ext db⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases Finset.mem_insert.1 hu' with e | hu'
    · obtain rfl : u = x := e
      cases c
      · exact Or.inl ⟨⟨_, mv true⟩, Subtype.ext da⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · by_cases h5 : ((u, c) : Start V) = (t, true)
      · exact Or.inr (Or.inl h5)
      · exact Or.inl ⟨⟨(u, c), mK _ hu' h5⟩, Subtype.ext (dK (u, c) hu')⟩
  have dright : ∀ q : P, (q.1 = (t, true) ∨ q.1 = (v, !l) ∨ q.1 = (x, true) ∨ q.1 = (j, true)) →
      ∃ z, d (Sum.inr z) = q := by
    rintro q (h | h | h | h)
    · exact ⟨Sum.inl true, Subtype.ext h.symm⟩
    · exact ⟨Sum.inl false, Subtype.ext h.symm⟩
    · exact ⟨Sum.inr true, Subtype.ext h.symm⟩
    · exact ⟨Sum.inr false, Subtype.ext h.symm⟩
  have dsurj : Function.Surjective d := fun q => (dsurj' q).elim (fun ⟨s, h⟩ => ⟨Sum.inl s, h⟩)
    fun h => let ⟨z, h⟩ := dright q h; ⟨Sum.inr z, h⟩
  have hti : ((t, true) : Start V) ∈ relayIndex v x K :=
    Finset.mem_insert_of_mem (mem_st.2 (Finset.mem_insert_of_mem ht))
  have dcard : Fintype.card (S ⊕ (Bool ⊕ Bool)) = Fintype.card P := by
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool, S, P]
    rw [relayPort, Finset.card_erase_of_mem hti, relayIndex, Finset.card_insert_of_notMem fun h => hxv (mem_st.1 h),
      natCard_eq_two_mul, natCard_eq_two_mul, Finset.card_insert_of_notMem hvQ,
      Finset.card_insert_of_notMem hvK, Finset.card_insert_of_notMem hjQ,
      Finset.card_insert_of_notMem hxK]
    omega
  let e := Equiv.ofBijective d ((Fintype.bijective_iff_surjective_and_card d).2 ⟨dsurj, dcard⟩)
  have ed : ∀ z, e.symm (d z) = z := fun z => e.symm_apply_apply z
  -- the choice of the option and of the relay
  have hpair : ∀ t' ∈ {t' | ∃ Λ, IsRelay G r v x K t Λ ∧ t' = fun s : S => (Λ s.1).getLast?},
      Paired t' := by
    rintro _ ⟨Λ, hΛ, rfl⟩; exact hΛ.paired
  have f₁ := flexible_matchings hpair fun M => by
    obtain ⟨Λ, h1, h2⟩ := hK M
    exact ⟨_, ⟨Λ, h1, rfl⟩, h2⟩
  have hcross : ∃ a b, (M.map e.symm).mate (Sum.inl a) = Sum.inr b := by
    obtain ⟨b, hb⟩ := dright p hp
    obtain ⟨a, ha⟩ := (dsurj' (M.mate p)).resolve_right hq
    refine ⟨a, b, ?_⟩
    have h5 : (M.map e.symm).mate (e.symm (M.mate p)) = e.symm (M.mate (M.mate p)) := by simp
    rw [M.mate_mate, ← ha, ← hb, ed (Sum.inl a), ed (Sum.inr b)] at h5
    exact h5
  obtain ⟨A, ⟨t', ht', rfl⟩, C, ⟨o, rfl⟩, hc⟩ := exists_sum_closes
    (M := M.map e.symm) f₁ flexible_topMatching ⟨_, true, rfl⟩ hcross
  have hmate := (hpair t' ht').apply_mate
  generalize (hpair t' ht').matching = A at hc hmate
  obtain ⟨Λ, hΛ, rfl⟩ := ht'
  -- the family
  have hKne : ∀ {s : Start V}, s.1 ∈ K → ∀ c, s ≠ (v, c) ∧ s ≠ (x, c) ∧ s ≠ (j, c) := fun hs c =>
    ⟨fun e => hvK (by rw [e] at hs; exact hs), fun e => hxK (by rw [e] at hs; exact hs),
      fun e => hjK (by rw [e] at hs; exact hs)⟩
  obtain ⟨Φ, H⟩ : ∃ Φ, IsTopFam v x j t K Λ Φ l o := by
    refine ⟨fun s => if s = (v, l) then v :: Λ (x, false) else if s = (j, false) then
      j :: Λ (v, false) else if s = (x, true) then [x] else if s = (t, true) then
      (if o then app (Λ (t, true)) [x, j] else Λ (t, true)) else if s = (j, true) then
      (if o then [j, x] else [j]) else if s = (v, !l) then (if o then [v, j] else [v, x, j]) else
      if s = (x, false) then (if o then x :: Λ (v, true) else x :: j :: Λ (v, true)) else Λ s, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun s hs hs' => ?_⟩
    · simp
    · simp [hvj.ne.symm]
    · simp [hvx.ne.symm, hjx.ne.symm]
    · simp [ntv, ntx, ntj]
    · simp [hvj.ne.symm, hjx.ne, ntj.symm]
    · simp [hvj.ne, hvx.ne, ntv.symm]
    · simp [hvx.ne.symm, hjx.ne.symm, ntx.symm]
    · simp [(hKne hs _).1, (hKne hs _).2.1, (hKne hs _).2.2, hs']
  have aφ := hΛ.phi
  have aα := hΛ.dep true
  have aβ := hΛ.dep false
  have lcons : ∀ {P : V → Prop} {c : V} {w : List V} (y : V), Arm G P c w →
      (y :: w).getLast? = w.getLast? := fun y h => by rw [h.eq_cons]; simp
  have nφ : v ∉ Λ (x, false) := fun h => (aφ.mem h).elim hvx.ne hvK
  have nβ : j ∉ Λ (v, false) := fun h => (aβ.mem h).elim hvj.ne.symm hjK
  have nα : j ∉ Λ (v, true) := fun h => (aα.mem h).elim hvj.ne.symm hjK
  have nα' : x ∉ Λ (v, true) := fun h => (aα.mem h).elim hvx.ne.symm hxK
  have hxlt : ∀ y ∈ K, r y < r x := fun y hy => (h1 y hy).trans h2
  -- terminal vertices of the special arms
  have Lt : (Φ (t, true)).getLast? = some (if o then j else x) := by
    rw [H.at_t]
    cases o
    · exact hΛ.tau
    · exact getLast?_append_tail hΛ.tau rfl
  have Lj : (Φ (j, true)).getLast? = some (if o then x else j) := by
    rw [H.jp]; cases o <;> rfl
  have Lm : (Φ (v, !l)).getLast? = some j := by
    rw [H.at_m]; cases o <;> rfl
  have Lx : (Φ (x, false)).getLast? = (Λ (v, true)).getLast? := by
    rw [H.xm]
    cases o
    · exact (lcons (P := fun _ => True) (c := j) x ⟨rfl, by
        rw [aα.eq_cons]; exact List.isChain_cons_cons.2 ⟨hvj.symm, by rw [← aα.eq_cons]; exact aα.2.1⟩,
        List.nodup_cons.2 ⟨nα, aα.2.2.1⟩, fun _ _ => trivial⟩).trans (lcons j aα)
    · exact lcons x aα
  have Ll : (Φ (v, l)).getLast? = (Λ (x, false)).getLast? := by rw [H.at_l]; exact lcons v aφ
  have Lb : (Φ (j, false)).getLast? = (Λ (v, false)).getLast? := by rw [H.jm]; exact lcons j aβ
  have m1 : ∀ {P : V → Prop} {y z w : V}, G.Adj y z → G.Adj z w → y ≠ w → P z → P w →
      Arm G P y [y, z, w] := fun h3 h4 h5 h6 h7 => by
    simp [Arm, h3, h4, h3.ne, h4.ne, h5, h6, h7]
  have htK : ((t, true) : Start V) ∈ st K := mem_st.2 ht
  refine ⟨Φ, ⟨fun u hu => ?_, fun u hu => ?_, fun c => ?_, fun y z => ?_, fun y => ?_⟩, fun c => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hu with e | hu
    · rw [e, H.jp]
      cases o
      · exact Arm.trivial _ _ _
      · exact Arm.pair hjx ⟨ix, h2⟩
    rcases Finset.mem_insert.1 hu with e | hu
    · rw [e, H.xp]; exact Arm.trivial _ _ _
    · have hA := (hΛ.pos u hu).imp (Q := fun y => y ∈ Q ∧ r u < r y) fun y hy => by
        rcases hy with e | hy
        · rw [e]; exact ⟨ix, hxlt u hu⟩
        · exact ⟨iK hy.1, hy.2⟩
      by_cases h3 : u = t
      · subst h3
        rw [H.at_t]
        cases o
        · exact hA
        · refine hA.app hΛ.tau (Arm.pair (P := fun y => y = j) hjx.symm rfl) ?_ ?_
          · rintro y hy hy'
            have ey : y = j := by simpa using hy
            rw [ey] at hy'
            rcases (hΛ.pos u hu).mem hy' with e | e | e
            · exact ntj e.symm
            · exact hjx.ne e
            · exact hjK e.1
          · rintro y hy
            have ey : y = j := by simpa using hy
            rw [ey]; exact ⟨ij, h1 u hu⟩
      · rw [H.other (u, true) hu (startNe h3 _ _)]; exact hA
  · rcases Finset.mem_insert.1 hu with e | hu
    · rw [e, H.jm]
      exact aβ.cons hvj.symm nβ (Or.inl rfl) fun y _ hy => Or.inr ⟨iK hy, h1 y hy⟩
    rcases Finset.mem_insert.1 hu with e | hu
    · rw [e, H.xm]
      have hv' := aα.cons (Q := fun y => y = v ∨ (y ∈ Q ∧ r y < r x)) hvj.symm nα (Or.inl rfl)
        fun y _ hy => Or.inr ⟨iK hy, hxlt y hy⟩
      cases o
      · refine hv'.cons hjx.symm ?_ (Or.inr ⟨ij, h2⟩) fun _ _ h => h
        exact fun h => (List.mem_cons.1 h).elim hjx.ne.symm nα'
      · exact aα.cons hvx.symm nα' (Or.inl rfl) fun y _ hy => Or.inr ⟨iK hy, hxlt y hy⟩
    · rw [H.other (u, false) hu (by simp)]
      exact (hΛ.neg u hu).imp fun y hy => hy.imp id fun hy => ⟨iK hy.1, hy.2⟩
  · rcases Bool.eq_or_eq_not c l with rfl | rfl
    · rw [H.at_l]
      exact aφ.cons hvx nφ ix fun y _ hy => iK hy
    · rw [H.at_m]
      cases o
      · exact m1 hvx hjx.symm hvj.ne ix ij
      · exact Arm.pair hvj ij
  · -- the edges
    have s1 : ∑ s ∈ st K, ec (Φ s) y z = ∑ s ∈ st K, ec (Λ s) y z + if o then ec [x, j] y z else 0 := by
      have : ∀ s ∈ st K, ec (Φ s) y z = ec (Λ s) y z +
          if s = (t, true) then (if o then ec [x, j] y z else 0) else 0 := by
        intro s hs
        by_cases h3 : s = (t, true)
        · rw [ite_eq_left h3, h3, H.at_t]
          cases o
          · rfl
          · exact ec_app hΛ.tau rfl
        · rw [ite_eq_right h3, H.other s (mem_st.1 hs) h3]; rfl
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left htK]
    have s2 := hΛ.edge y z
    rw [relayIndex, Finset.sum_insert fun h => hxv (mem_st.1 h), sum_st_insert hvK] at s2
    have s3 : ec (Φ (v, true)) y z + ec (Φ (v, false)) y z = ec (Φ (v, l)) y z + ec (Φ (v, !l)) y z := by
      cases l
      · exact add_comm _ _
      · rfl
    have hjW : j ∉ insert x (insert v K) := by
      rw [Finset.mem_insert, Finset.mem_insert]
      exact fun h => h.elim hjx.ne fun h => h.elim hvj.ne.symm hjK
    have k1 := star_add (G := G) (N := {v, x}) hjW (fun y => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hvj.symm⟩
        · exact ⟨Or.inl rfl, hjx⟩
      · rintro ⟨h3 | h3 | h3, h4⟩
        · exact Or.inr h3
        · exact Or.inl h3
        · exact absurd h4 (hno y h3)) y z
    have k2 : (if G.Adj y z ∧ y ∈ insert x (insert v K) ∧ z ∈ insert x (insert v K) ∧
        ¬ ((y = v ∧ z = x) ∨ (y = x ∧ z = v)) then 2 else 0) + 2 * ec [v, x] y z =
        if G.Adj y z ∧ y ∈ insert x (insert v K) ∧ z ∈ insert x (insert v K) then 2 else 0 := by
      have e1 : ec [v, x] y z = if (y = v ∧ z = x) ∨ (y = x ∧ z = v) then 1 else 0 := by
        rw [ec_pair]
        refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
        rw [Sym2.eq_iff]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
      rw [e1]
      refine two_add ?_ fun h => h.1.2.2.2 h.2
      constructor
      · rintro ⟨h3, h4, h5⟩
        by_cases h6 : (y = v ∧ z = x) ∨ (y = x ∧ z = v)
        · exact Or.inr h6
        · exact Or.inl ⟨h3, h4, h5, h6⟩
      · rintro (h3 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨h3.1, h3.2.1, h3.2.2.1⟩
        · exact ⟨hvx, by simp, by simp⟩
        · exact ⟨hvx.symm, by simp, by simp⟩
    have hW : insert j (insert x (insert v K)) = insert v Q := by
      ext u; simp only [Q, Finset.mem_insert]; tauto
    rw [hW] at k1
    rw [← k1, ← k2, ← s2, Finset.sum_pair hvx.ne]
    change ∑ s ∈ st (insert v (insert j (insert x K))), _ = _
    rw [sum_st_insert hvQ, sum_st_insert hjQ, sum_st_insert hxK, s1, s3, H.at_l, H.jm, H.xp, H.jp,
      H.at_m, H.xm, ec_cons aφ.head, ec_cons aβ.head]
    have t1 := ec_swap x j y z
    have t2 := ec_swap x v y z
    have t3 := ec_swap j v y z
    have t4 : ec [x] y z = 0 := rfl
    have t5 : ec [j] y z = 0 := rfl
    cases o
    · simp only [Bool.false_eq_true, ite_false]
      rw [ec_cons (x := x) (q := j :: Λ (v, true)) (y := j) rfl, ec_cons (x := j) aα.head, ec_three]
      omega
    · simp only [ite_true]
      rw [ec_cons aα.head]
      omega
  · -- the terminal vertices
    have s1 : ∑ s ∈ st K, lc (Φ s) y + lc [x] y = ∑ s ∈ st K, lc (Λ s) y +
        lc [if o then j else x] y := by
      have : ∀ s ∈ st K, lc (Φ s) y + (if s = (t, true) then lc [x] y else 0) = lc (Λ s) y +
          if s = (t, true) then lc [if o then j else x] y else 0 := by
        intro s hs
        by_cases h3 : s = (t, true)
        · rw [ite_eq_left h3, ite_eq_left h3, h3, lc_congr (q := [if o then j else x]) Lt,
            lc_congr (q := [x]) (w := Λ (t, true)) hΛ.tau]
          omega
        · rw [ite_eq_right h3, ite_eq_right h3, H.other s (mem_st.1 hs) h3]
      have := Finset.sum_congr rfl this
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left htK, ite_eq_left htK] at this
      exact this
    have s2 := hΛ.term y
    have s4 := Finset.sum_erase_add (relayIndex v x K) (fun s => lc (Λ s) y) hti
    rw [show (relayIndex v x K).erase (t, true) = relayPort v x K t from rfl, s2, relayIndex,
      Finset.sum_insert fun h => hxv (mem_st.1 h), sum_st_insert hvK,
      lc_congr (q := [x]) (w := Λ (t, true)) hΛ.tau] at s4
    have s3 : lc (Φ (v, true)) y + lc (Φ (v, false)) y = lc (Φ (v, l)) y + lc (Φ (v, !l)) y := by
      cases l
      · exact add_comm _ _
      · rfl
    change ∑ s ∈ st (insert v (insert j (insert x K))), _ = _
    rw [sum_st_insert hvQ, sum_st_insert hjQ, sum_st_insert hxK, s3, lc_congr Ll, lc_congr Lb,
      lc_congr Lx, lc_congr (q := [j]) Lm, lc_congr (q := [if o then x else j]) Lj, H.xp]
    simp only [lc_single] at s1 s4 ⊢
    exact top_arith hvj.ne hvx.ne hjx.ne hvK hjK hxK s1 s4
  · rcases Bool.eq_or_eq_not c l with rfl | rfl
    · rw [Ll]; exact fun e => (aφ.last e).elim hvx.ne hvK
    · rw [Lm]; exact fun e => hvj.ne (Option.some_injective _ e).symm
  · -- the terminal matching
    refine (famCloses_map e.symm (t' := fun z => (Φ (d z).1).getLast?) (fun q => ?_) M).1
      (famCloses_of_closes ?_ hc)
    · change (Φ (e (e.symm q)).1).getLast? = _
      rw [Equiv.apply_symm_apply]
    · have hl : ∀ s : S, (Φ (d (Sum.inl s)).1).getLast? = (Λ s.1).getLast? := by
        rintro ⟨s, hs⟩
        change (Φ (d₀ s)).getLast? = (Λ s).getLast?
        rcases hS s hs with rfl | rfl | rfl | ⟨h5, h6⟩
        · rw [dx, Ll]
        · rw [da, Lx]
        · rw [db, Lb]
        · rw [dK _ h5, H.other _ h5 h6]
      have r1 : (Φ (d (Sum.inr (Sum.inl true))).1).getLast? = _ := Lt
      have r2 : (Φ (d (Sum.inr (Sum.inl false))).1).getLast? = _ := Lm
      have r3 : (Φ (d (Sum.inr (Sum.inr true))).1).getLast? = some x := by
        change (Φ (x, true)).getLast? = _
        rw [H.xp]; rfl
      have r4 : (Φ (d (Sum.inr (Sum.inr false))).1).getLast? = _ := Lj
      rintro (s | (_ | _) | (_ | _))
      · rw [sum_mate_inl, hl, hl]; exact hmate s
      all_goals
        rw [sum_mate_inr]
        cases o <;> simp only [topMatching, Bool.not_true, Bool.not_false, r1, r2, r3, r4, ite_true,
          Bool.false_eq_true, ite_false]

end Eppdc.Relay
