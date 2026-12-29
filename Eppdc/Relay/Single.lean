module

public import Eppdc.Relay.Convert
public import Eppdc.Compute.Transport

/-!
# Relays on one piece

* `twoFlex_of_flexible`: the two-fold families in case (a) of Lemma `cuts:single`.
* `twoFlex_of_flexible_insert`, `twoFlex_of_upTo`: cases (b) and (c).
* `relayed_of_twoFlex`: the arms that visit `x`, common to all cases.
* `relayed_a`, `relayed_b`, `relayed_c`, `relayed_d`: Lemma `cuts:single`.
-/

@[expose] public section

namespace Eppdc.Relay

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

/-! ### Adding a pair of ports -/

/-- A family closes `M` if two of its ports `a, b` have the same terminal vertex, are not paired in
`M`, and the other ports close the matching that arises by contracting the pair `{a, b}`. -/
theorem famCloses_of_joinPairs {S U : Type*} {t : S → U} {M : PerfMatching S} {a b : S} (hab : a ≠ b)
    (hM : M.mate a ≠ b) (ht : t a = t b)
    (h : FamCloses (fun s : {s // s ≠ a ∧ s ≠ b} => t s.1) (M.joinPairs a b hab hM)) :
    FamCloses t M := by
  let R : S → S → Prop := Relation.ReflTransGen fun x y => t x = t y ∨ y = M.mate x
  have hmate : ∀ x, R x (M.mate x) := fun x => Relation.ReflTransGen.single (Or.inr rfl)
  have hterm : ∀ {x y}, t x = t y → R x y := fun h => Relation.ReflTransGen.single (Or.inl h)
  have hM' : M.mate b ≠ a := fun e => hM (M.mate_eq_comm.1 e)
  have hstep : ∀ x : {s // s ≠ a ∧ s ≠ b}, R x.1 ((M.joinPairs a b hab hM).mate x).1 := by
    intro x
    by_cases h1 : M.mate x.1 = a
    · have h2 : x = ⟨M.mate a, M.mate_ne a, hM⟩ := Subtype.ext (M.mate_eq_iff.1 h1)
      rw [h2, joinPairs_mate_left]
      have h3 := hmate (M.mate a)
      rw [M.mate_mate] at h3
      exact h3.trans ((hterm ht).trans (hmate b))
    by_cases h2 : M.mate x.1 = b
    · have h3 : x = ⟨M.mate b, fun e => hM (M.mate_eq_comm.1 e), M.mate_ne b⟩ :=
        Subtype.ext (M.mate_eq_iff.1 h2)
      rw [h3, joinPairs_mate_right]
      have h4 := hmate (M.mate b)
      rw [M.mate_mate] at h4
      exact h4.trans ((hterm ht.symm).trans (hmate a))
    · rw [joinPairs_mate_of_ne _ _ _ _ h1 h2]; exact hmate _
  have hsub : ∀ x y : {s // s ≠ a ∧ s ≠ b}, R x.1 y.1 := fun x y => by
    have := h x y
    induction this with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h1 ih =>
      rcases h1 with h1 | rfl
      · exact ih.trans (hterm h1)
      · exact ih.trans (hstep _)
  -- every port is joined in both directions to a port other than `a, b`
  have hall : ∀ x, ∃ y : {s // s ≠ a ∧ s ≠ b}, R x y.1 ∧ R y.1 x := by
    intro x
    by_cases h1 : x = a
    · subst h1
      have h3 := hmate (M.mate x)
      rw [M.mate_mate] at h3
      exact ⟨⟨M.mate x, M.mate_ne x, hM⟩, hmate x, h3⟩
    by_cases h2 : x = b
    · subst h2
      have h3 := hmate (M.mate x)
      rw [M.mate_mate] at h3
      exact ⟨⟨M.mate x, hM', M.mate_ne x⟩, hmate x, h3⟩
    · exact ⟨⟨x, h1, h2⟩, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  intro x y
  obtain ⟨x', hx, -⟩ := hall x
  obtain ⟨y', -, hy⟩ := hall y
  exact hx.trans ((hsub x' y').trans hy)

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {g r : V → ℤ} {v x : V} {D Q : Finset V}
  {mark : (Start V → List V) → Prop}

theorem two_add {A B C : Prop} [Decidable A] [Decidable B] [Decidable C] (h : C ↔ A ∨ B)
    (h' : ¬ (A ∧ B)) : (if A then 2 else 0) + 2 * (if B then 1 else 0) = if C then 2 else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> simp_all

/-! ### The two-fold families -/

/-- **Lemma `cuts:single` (a)**, the negative starts and `α, β`: if the order of `D` is flexible and `v`
has a contact in `D`, then the two-fold families on `v, D` (one of the two paths at `v` is trivial)
form a flexible set. -/
theorem twoFlex_of_flexible {hg : Set.InjOn g D} (h : IsFlexible (OGraph.induce G D g hg))
    (hv : v ∉ D) (hc : ∃ y ∈ D, G.Adj v y) : TwoFlex G g v D fun _ => True := by
  classical
  intro M
  let T := D.filter fun y => G.Adj v y
  have hT : ∀ t, t ∈ T ↔ t ∈ D ∧ G.Adj v t := fun t => Finset.mem_filter
  obtain ⟨i, hi, hi'⟩ := T.exists_min_image g (let ⟨y, h1, h2⟩ := hc; ⟨y, (hT y).2 ⟨h1, h2⟩⟩)
  have hiD := ((hT i).1 hi).1
  have hvS : ∀ b, ((v, b) : Start V) ∈ st (insert v D) := fun b => mem_st.2 (Finset.mem_insert_self _ _)
  have hTS : ∀ b, ∀ t ∈ T, ((t, b) : Start V) ∈ st (insert v D) := fun b t ht =>
    mem_st.2 (Finset.mem_insert_of_mem ((hT t).1 ht).1)
  have hne : ∀ b b', ((i, b) : Start V) ≠ (v, b') := fun b b' =>
    startNe (memNe hiD hv) _ _
  -- the choice of the nontrivial path at `v`
  obtain ⟨l, hl⟩ : ∃ l : Bool, (M.mate ⟨(v, !l), hvS _⟩).1 ≠ (i, false) := by
    by_cases h1 : (M.mate ⟨(v, true), hvS _⟩).1 = (i, false)
    · refine ⟨true, fun h2 => ?_⟩
      have := M.injective (Subtype.ext (h1.trans h2.symm))
      simp at this
    · exact ⟨false, h1⟩
  have hal : ((i, false) : Start V) ≠ (v, l) := hne _ _
  have hbl : ((v, !l) : Start V) ≠ (v, l) := by simp
  -- the sweep
  obtain ⟨π, hπ⟩ := exists_sweep (G := G) (ρ := fun y => -g y) (K := D) (ε := false) (p := (v, l)) hv
    rfl (fun a ha b hb e => hg ha hb (neg_injective e)) T (fun t ht => ((hT t).1 ht).1)
    fun t ht => ((hT t).1 ht).2.symm
  have key : ∀ σ, IsSystem (OGraph.induce G D g hg) σ → ∃ f',
      IsSweep G (fun y => -g y) D v false (v, l) (fun s => if s.1 = v then [v] else σ s) T f' π := by
    intro σ hσ
    refine hπ _ (fun u hu => ?_) (ite_eq_left rfl)
    have hu' : ((u, false) : Start V).1 ≠ v := fun e => hv (by rw [← e]; exact hu)
    rw [ite_eq_right hu']
    refine (arm_of_isArm hu (hσ.arm (u, false) (mem_st.2 hu))).imp fun y hy => ⟨hy.1, ?_⟩
    exact neg_lt_neg (signOK_false.1 hy.2)
  obtain ⟨f₀, H₀⟩ := hπ (fun s => [s.1]) (fun u _ => Arm.trivial _ _ _) rfl
  have hmem := H₀.mem_iff (hvS l) (hTS false)
  have hπi : π (i, false) = (v, l) := (H₀.top i hi fun y hy => neg_le_neg (hi' y hy)).2
  have hπv : π (v, !l) = (v, !l) := (H₀.same _ hbl fun _ h => hv ((hT v).1 h).1).2
  -- the renaming of the ports
  let e : (st (insert v D) : Finset (Start V)) ≃ (st (insert v D) : Finset (Start V)) :=
    π.subtypeEquiv fun s => (hmem s).symm
  let a : (st (insert v D) : Finset (Start V)) := ⟨(v, !l), hvS _⟩
  let b : (st (insert v D) : Finset (Start V)) := ⟨(v, l), hvS _⟩
  have hab : a ≠ b := fun h => hbl (congrArg Subtype.val h)
  have hea : e a = a := Subtype.ext hπv
  have hM : (M.map e).mate a ≠ b := by
    intro h
    rw [← hea, map_mate_apply] at h
    have h1 : π (M.mate a).1 = π (i, false) := (congrArg Subtype.val h).trans hπi.symm
    exact hl (π.injective h1)
  have hD : ∀ s : {s : (st (insert v D) : Finset (Start V)) // s ≠ a ∧ s ≠ b}, s.1.1.1 ∈ D := by
    rintro ⟨⟨⟨u, c⟩, hu⟩, h1, h2⟩
    refine (Finset.mem_insert.1 (mem_st.1 hu)).resolve_left ?_
    rintro rfl
    rcases Bool.eq_or_eq_not c l with rfl | rfl
    · exact h2 rfl
    · exact h1 rfl
  have hD' : ∀ s : Start V, s.1 ∈ D → s ≠ (v, !l) ∧ s ≠ (v, l) := fun s hs =>
    ⟨fun e => hv (by rw [e] at hs; exact hs), fun e => hv (by rw [e] at hs; exact hs)⟩
  let e' : {s : (st (insert v D) : Finset (Start V)) // s ≠ a ∧ s ≠ b} ≃
      (OGraph.induce G D g hg).Port :=
    { toFun := fun s => ⟨s.1.1, hD s⟩
      invFun := fun s => ⟨⟨s.1, mem_st.2 (Finset.mem_insert_of_mem s.2)⟩,
        fun e => (hD' s.1 s.2).1 (congrArg Subtype.val e), fun e => (hD' s.1 s.2).2 (congrArg Subtype.val e)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨σ, hσ, hc⟩ := h (((M.map e).joinPairs a b hab hM).map e')
  obtain ⟨f', H⟩ := key σ hσ
  set f : Start V → List V := fun s => if s.1 = v then [v] else σ s with hf
  have hfv : ∀ b, f (v, b) = [v] := fun b => ite_eq_left rfl
  have hfD : ∀ s : Start V, s.1 ∈ D → f s = σ s := fun s hs =>
    ite_eq_right (memNe hs hv)
  obtain ⟨h1, h2, h3⟩ := sums_of_isRelaxedSystem (free := ∅) (hg := hg)
    ⟨fun s hs _ => hσ.arm s hs, fun s _ hs => absurd hs (Set.notMem_empty s), hσ.edge_twice, hσ.term_twice⟩
  refine ⟨f', ⟨fun u hu => ?_, fun u hu =>
    (H.arm u hu).imp fun y hy => hy.imp id fun hy => ⟨hy.1, neg_lt_neg_iff.1 hy.2⟩, fun c => ?_, fun y z => ?_, fun y => ?_⟩, trivial, ?_⟩
  · rw [(H.same (u, true) (startNe (memNe hu hv) _ _) (by simp)).1,
      hfD (u, true) hu]
    exact (arm_of_isArm hu (hσ.arm (u, true) (mem_st.2 hu))).imp fun y hy => ⟨hy.1, signOK_true.1 hy.2⟩
  · rcases Bool.eq_or_eq_not c l with rfl | rfl
    · exact H.dep.imp fun y hy => hy.1
    · rw [(H.same (v, !l) hbl fun _ h => hv ((hT v).1 h).1).1, hfv]
      exact Arm.trivial _ _ _
  · rw [H.edge _ (hvS l) (hTS false) y z, sum_st_insert hv, hfv, hfv, sum_star fun h => hv ((hT v).1 h).1,
      Finset.sum_congr rfl fun s hs => by rw [hfD s (mem_st.1 hs)], h2]
    simp only [ec_singleton, zero_add]
    refine two_add ?_ ?_
    · simp only [Finset.mem_insert, hT]
      constructor
      · rintro ⟨h4, rfl | h5, rfl | h6⟩
        · exact absurd rfl h4.ne
        · exact Or.inr (Or.inr ⟨⟨h6, h4⟩, rfl⟩)
        · exact Or.inr (Or.inl ⟨⟨h5, h4.symm⟩, rfl⟩)
        · exact Or.inl ⟨h4, h5, h6⟩
      · rintro (⟨h4, h5, h6⟩ | ⟨⟨h5, h4⟩, rfl⟩ | ⟨⟨h5, h4⟩, rfl⟩)
        · exact ⟨h4, Or.inr h5, Or.inr h6⟩
        · exact ⟨h4.symm, Or.inr h5, Or.inl rfl⟩
        · exact ⟨h4, Or.inl rfl, Or.inr h5⟩
    · rintro ⟨⟨-, h5, h6⟩, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · exact hv h6
      · exact hv h5
  · rw [H.sum_last (hvS l) (hTS false), sum_st_insert hv, hfv, hfv,
      Finset.sum_congr rfl fun s hs => by rw [hfD s (mem_st.1 hs)], h3]
    by_cases hy : y = v
    · subst hy; simp [lc, hv]
    · simp [lc, hy, Ne.symm hy]
  · refine (famCloses_map e (t' := fun s => (f s.1).getLast?) (fun s => (H.last s.1).symm) M).1 ?_
    refine famCloses_of_joinPairs hab hM (by rw [hfv, hfv]) ?_
    refine (famCloses_map e' (fun s => ?_) _).1 hc
    exact congrArg List.getLast? (hfD s.1.1 (hD s)).symm

/-- **Lemma `cuts:single` (b)**, the negative starts and `α, β`. -/
theorem twoFlex_of_flexible_insert {hg : Set.InjOn g (insert v Q : Finset V)}
    (hmin : ∀ u ∈ Q, g v < g u) (h : IsFlexible (OGraph.induce G (insert v Q) g hg)) :
    TwoFlex G g v Q fun _ => True := fun M => by
  obtain ⟨σ, hσ, hc⟩ := h (M.map (portSt (G := G) (g := g) (hg := hg)).symm)
  exact ⟨σ, isTwo_of_isSystem hmin hσ, trivial, clo_iff_sysCloses.2 hc⟩

/-- **Lemma `cuts:single` (c)**, the negative starts and `α, β`: it is enough that the systems on
`v, Q` close every perfect matching that does not contain `{c⁺, v⁺}` for some `c ∈ Q`. -/
theorem twoFlex_of_upTo {hg : Set.InjOn g (insert v Q : Finset V)}
    (hmin : ∀ u ∈ Q, g v < g u) {c : V} (hc : c ∈ Q)
    (h : OrderFlexibleUpTo (OGraph.induce G (insert v Q) g hg)
      ⟨(c, true), Finset.mem_insert_of_mem hc⟩ ⟨(v, true), Finset.mem_insert_self _ _⟩) :
    TwoFlex G g v Q fun _ => True := fun M => by
  have hv : v ∉ Q := fun hv => lt_irrefl _ (hmin v hv)
  have hcv : c ≠ v := fun e => hv (e ▸ hc)
  let S := (st (insert v Q) : Finset (Start V))
  let p : S := ⟨(c, true), mem_st.2 (Finset.mem_insert_of_mem hc)⟩
  let q : Bool → S := fun b => ⟨(v, b), mem_st.2 (Finset.mem_insert_self _ _)⟩
  have hex : ∀ N : PerfMatching S, N.mate p ≠ q true → ∃ σ, IsTwo G g v Q σ ∧ Clo S σ N := by
    intro N hN
    obtain ⟨σ, hσ, hcl⟩ := h (N.map (portSt (G := G) (g := g) (hg := hg)).symm) fun e =>
      hN (portSt.symm.injective (by rw [← map_mate_apply]; exact e))
    exact ⟨σ, isTwo_of_isSystem hmin hσ, clo_iff_sysCloses.2 hcl⟩
  by_cases h1 : M.mate p = q true
  · let e : S ≃ S := Equiv.swap (q true) (q false)
    have hpt : p ≠ q true := fun e => hcv (congrArg (fun s : S => s.1.1) e)
    have hpf : p ≠ q false := fun e => hcv (congrArg (fun s : S => s.1.1) e)
    have hqq : q false ≠ q true := fun e => by
      have := congrArg (fun s : S => s.1.2) e
      simp [q] at this
    have hep : e p = p := Equiv.swap_apply_of_ne_of_ne hpt hpf
    obtain ⟨σ, h2, h3⟩ := hex (M.map e) (by
      rw [← hep, map_mate_apply, h1]
      rw [Equiv.swap_apply_left]; exact hqq)
    refine ⟨_, h2.swap hv, trivial, (famCloses_map e (fun s => ?_) M).1 h3⟩
    have h4 : (e s).1 = Equiv.swap (v, true) (v, false) s.1 := by
      by_cases h5 : s = q true
      · rw [h5, Equiv.swap_apply_left]; exact (Equiv.swap_apply_left _ _).symm
      by_cases h6 : s = q false
      · rw [h6, Equiv.swap_apply_right]; exact (Equiv.swap_apply_right _ _).symm
      · rw [Equiv.swap_apply_of_ne_of_ne h5 h6]
        exact (Equiv.swap_apply_of_ne_of_ne (fun e => h5 (Subtype.ext e)) fun e => h6 (Subtype.ext e)).symm
    rw [h4]; rfl
  · obtain ⟨σ, h2, h3⟩ := hex M h1
    exact ⟨σ, h2, trivial, h3⟩

/-! ### The arms that visit `x` -/

/-- The part of the proof of **Lemma `cuts:single`** that is common to all cases: the paths at `φ` and
at the positive starts of the contacts of `x`. -/
theorem relayed_of_twoFlex (h : TwoFlex G r v D mark) (hr : Set.InjOn r D) (hv : v ∉ D)
    (hx : x ∉ insert v D) (hc : ∃ y ∈ D, G.Adj x y) : Relayed G r v x D := by
  classical
  let T := D.filter fun y => G.Adj x y
  have hT : ∀ t, t ∈ T ↔ t ∈ D ∧ G.Adj x t := fun t => Finset.mem_filter
  obtain ⟨t, ht, ht'⟩ := T.exists_max_image r (let ⟨y, h1, h2⟩ := hc; ⟨y, (hT y).2 ⟨h1, h2⟩⟩)
  have htD := ((hT t).1 ht).1
  have hxD : x ∉ D := fun h => hx (Finset.mem_insert_of_mem h)
  have hxv : x ≠ v := fun h => hx (h ▸ Finset.mem_insert_self _ _)
  refine ⟨t, ⟨htD, ((hT t).1 ht).2, fun y hy hy' => ht' y ((hT y).2 ⟨hy, hy'⟩)⟩, fun M => ?_⟩
  obtain ⟨π, hπ⟩ := exists_sweep (G := G) (ρ := r) (K := D) (ε := true) (p := (x, false)) hxD
    rfl hr T (fun t ht => ((hT t).1 ht).1) fun t ht => ((hT t).1 ht).2.symm
  have hpS : ((x, false) : Start V) ∈ relayIndex v x D := Finset.mem_insert_self _ _
  have hTS : ∀ y ∈ T, ((y, true) : Start V) ∈ relayIndex v x D := fun y hy =>
    Finset.mem_insert_of_mem (mem_st.2 (Finset.mem_insert_of_mem ((hT y).1 hy).1))
  have hpn : ((x, false) : Start V) ∉ st (insert v D) := fun h => hx (mem_st.1 h)
  have key : ∀ σ, IsTwo G r v D σ → ∃ f',
      IsSweep G r D x true (x, false) (fun s => if s = (x, false) then [x] else σ s) T f' π := by
    intro σ hσ
    refine hπ _ (fun u hu => ?_) (ite_eq_left rfl)
    rw [ite_eq_right (by simp)]
    exact hσ.pos u hu
  obtain ⟨f₀, H₀⟩ := hπ (fun s => [s.1]) (fun u _ => Arm.trivial _ _ _) rfl
  have hmem := H₀.mem_iff hpS hTS
  have hπt : π (t, true) = (x, false) := (H₀.top t ht ht').2
  have hport : ∀ s, s ∈ relayPort v x D t ↔ π s ∈ st (insert v D) := by
    intro s
    have h1 : π s ∈ st (insert v D) ↔ π s ≠ (x, false) ∧ π s ∈ relayIndex v x D := by
      rw [relayIndex, Finset.mem_insert]
      constructor
      · exact fun h => ⟨fun e => hpn (e ▸ h), Or.inr h⟩
      · exact fun h => h.2.resolve_left h.1
    rw [h1, hmem, relayPort, Finset.mem_erase, ← hπt, π.injective.ne_iff]
  let e : (relayPort v x D t : Finset (Start V)) ≃ (st (insert v D) : Finset (Start V)) :=
    π.subtypeEquiv hport
  obtain ⟨σ, hσ, -, hc⟩ := h (M.map e)
  obtain ⟨f', H⟩ := key σ hσ
  set f : Start V → List V := fun s => if s = (x, false) then [x] else σ s with hf
  have hfx : f (x, false) = [x] := ite_eq_left rfl
  have hfD : ∀ s ∈ st (insert v D), f s = σ s := fun s hs =>
    ite_eq_right fun (e : s = (x, false)) => hpn (e ▸ hs)
  have hsame : ∀ s : Start V, s ∈ st (insert v D) → (s.2 = true → s.1 = v) → f' s = σ s := by
    intro s hs h1
    rw [(H.same s (fun e => hpn (e ▸ hs)) fun h2 h3 => hv (by
      rw [← h1 h2]; exact ((hT _).1 h3).1)).1, hfD s hs]
  have hvS : ∀ b, ((v, b) : Start V) ∈ st (insert v D) := fun b =>
    mem_st.2 (Finset.mem_insert_self _ _)
  have hDS : ∀ u ∈ D, ∀ b, ((u, b) : Start V) ∈ st (insert v D) := fun u hu b =>
    mem_st.2 (Finset.mem_insert_of_mem hu)
  refine ⟨f', ⟨H.arm, fun u hu => ?_, fun b => ?_, H.dep.imp fun y hy => hy.1, ?_, fun a b => ?_,
    fun y => ?_⟩, ?_⟩
  · rw [hsame (u, false) (hDS u hu _) (by simp)]; exact hσ.neg u hu
  · rw [hsame (v, b) (hvS b) fun _ => rfl]; exact hσ.dep b
  · rw [(H.top t ht ht').1]; rfl
  · rw [H.edge _ hpS hTS, relayIndex, Finset.sum_insert hpn, hfx,
      Finset.sum_congr rfl fun s hs => by rw [hfD s hs], hσ.edge, sum_star fun h => hxD ((hT x).1 h).1]
    simp only [ec_singleton, zero_add]
    refine two_add ?_ ?_
    · simp only [Finset.mem_insert, hT]
      constructor
      · rintro ⟨h1, rfl | h2, h3, h4⟩
        · right; right
          rcases h3 with rfl | rfl | h3
          · exact absurd rfl h1.ne
          · exact absurd (Or.inr ⟨rfl, rfl⟩) h4
          · exact ⟨⟨h3, h1⟩, rfl⟩
        · rcases h3 with rfl | h3
          · right; left
            rcases h2 with rfl | h2
            · exact absurd (Or.inl ⟨rfl, rfl⟩) h4
            · exact ⟨⟨h2, h1.symm⟩, rfl⟩
          · exact Or.inl ⟨h1, h2, h3⟩
      · have hn : ∀ {y}, y ∈ D → y ≠ v := fun hy e => hv (e ▸ hy)
        have hn' : ∀ {y}, y = v ∨ y ∈ D → y ≠ x := fun hy e => hx (Finset.mem_insert.2 (e ▸ hy))
        rintro (⟨h1, h2, h3⟩ | ⟨⟨h2, h1⟩, rfl⟩ | ⟨⟨h2, h1⟩, rfl⟩)
        · refine ⟨h1, Or.inr h2, Or.inr h3, ?_⟩
          rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact hn' h3 h
          · exact hn' h2 h
        · refine ⟨h1.symm, Or.inr (Or.inr h2), Or.inl rfl, ?_⟩
          rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact hn h2 h
          · exact hxv h
        · refine ⟨h1, Or.inl rfl, Or.inr (Or.inr h2), ?_⟩
          rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact hxv h
          · exact hn h2 h
    · rintro ⟨⟨-, h2, h3⟩, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · exact hx h3
      · exact hx h2
  · rw [← hσ.term y]
    refine Finset.sum_equiv π hport fun s hs => lc_congr ?_
    rw [H.last, hfD _ ((hport s).1 hs)]
  · refine (famCloses_map e (fun s => ?_) M).1 hc
    change (σ (π s.1)).getLast? = _
    rw [H.last, hfD _ ((hport s.1).1 s.2)]

/-! ### Lemma `cuts:single` -/

section Cases

variable (hr : Set.InjOn r D) (hv : v ∉ D) (hx : x ∉ insert v D) (hc : ∃ y ∈ D, G.Adj x y)
include hv hx hc

/-- **Lemma `cuts:single` (a) (Relays on one piece)**: the order of `D` is flexible. -/
theorem relayed_a (hc' : ∃ y ∈ D, G.Adj v y) (h : IsFlexible (OGraph.induce G D r hr)) :
    Relayed G r v x D :=
  relayed_of_twoFlex (twoFlex_of_flexible h hv hc') hr hv hx hc

/-- **Lemma `cuts:single` (b) (Relays on one piece)**: the order `v, D` is flexible. -/
theorem relayed_b {hr' : Set.InjOn r (insert v D : Finset V)} (hmin : ∀ u ∈ D, r v < r u)
    (h : IsFlexible (OGraph.induce G (insert v D) r hr')) : Relayed G r v x D :=
  relayed_of_twoFlex (twoFlex_of_flexible_insert hmin h)
    (hr'.mono (by exact_mod_cast Finset.subset_insert v D)) hv hx hc

include hr in
/-- **Lemma `cuts:single` (d) (Relays on one piece)**: the order `v, D` is strongly double. -/
theorem relayed_d (h : Dbl G r v D) : Relayed G r v x D := relayed_of_twoFlex h hr hv hx hc

end Cases

omit [DecidableEq V] in
/-- An ordered graph that is given by explicit vertices is isomorphic to its model on `Fin n`. -/
theorem exists_natIso {n : ℕ} [NeZero n] {H : SimpleGraph (Fin n)} {φ : Fin n → V} {W : Finset V}
    {hg : Set.InjOn g W} (hφ : Function.Injective φ) (hW : ∀ y, y ∈ W ↔ ∃ i, φ i = y)
    (hadj : ∀ i j, G.Adj (φ i) (φ j) ↔ H.Adj i j) (hlt : ∀ i j, i < j → g (φ i) < g (φ j)) :
    ∃ e : Compute.OGraph.Iso (natOrder H) (OGraph.induce G W g hg), ∀ i, e.fwd i = φ i := by
  have : Nonempty (Fin n) := ⟨0⟩
  have hl := Function.leftInverse_invFun hφ
  refine ⟨⟨φ, Function.invFun φ, fun i _ => (hW _).2 ⟨i, rfl⟩, fun _ _ => Finset.mem_univ _,
    fun i _ => hl i, fun y hy => ?_, fun i j h => ⟨(hadj i j).2 h, (hW _).2 ⟨i, rfl⟩, (hW _).2 ⟨j, rfl⟩⟩,
    ?_, fun i _ j _ => ?_⟩, fun _ => rfl⟩
  · obtain ⟨i, rfl⟩ := (hW y).1 hy
    rw [hl i]
  · rintro a b ⟨h, ha, hb⟩
    obtain ⟨i, rfl⟩ := (hW a).1 ha
    obtain ⟨j, rfl⟩ := (hW b).1 hb
    rw [hl i, hl j]
    exact (hadj i j).1 h
  · change ((i.1 : ℤ) < (j.1 : ℤ)) ↔ g (φ i) < g (φ j)
    constructor
    · exact fun h => hlt i j (by exact_mod_cast h)
    · intro h
      by_contra h'
      rcases lt_or_eq_of_le (not_lt.1 (show ¬ i < j from fun h => h' (by exact_mod_cast h))) with h1 | h1
      · exact absurd (hlt j i h1) (not_lt.2 h.le)
      · subst h1; exact lt_irrefl _ h

/-- A rank with a new smallest vertex. -/
theorem exists_rank_first {r : V → ℤ} (hr : Set.InjOn r D) (hv : v ∉ D) :
    ∃ r' : V → ℤ, Set.InjOn r' (insert v D : Finset V) ∧ (∀ u ∈ D, r' u = r u) ∧
      ∀ u ∈ D, r' v < r' u := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ u ∈ D, m < r u := by
    refine ⟨-(∑ u ∈ D, |r u|) - 1, fun u hu => ?_⟩
    have h1 := Finset.single_le_sum (f := fun u => |r u|) (fun u _ => abs_nonneg _) hu
    have h2 := neg_abs_le (r u)
    change |r u| ≤ _ at h1
    omega
  have h1 : ∀ u ∈ D, u ≠ v := fun u hu e => hv (e ▸ hu)
  have h2 : ∀ u ∈ D, (if u = v then m else r u) = r u := fun u hu => ite_eq_right (h1 u hu)
  refine ⟨fun u => if u = v then m else r u, ?_, h2, fun u hu => ?_⟩
  · intro a ha₀ b hb₀ hab
    dsimp only at hab
    have ha := Finset.mem_insert.1 (Finset.mem_coe.1 ha₀)
    have hb := Finset.mem_insert.1 (Finset.mem_coe.1 hb₀)
    clear ha₀ hb₀
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · rw [ite_eq_left rfl, h2 b hb] at hab
      exact absurd hab (hm b hb).ne
    · rw [ite_eq_left rfl, h2 a ha] at hab
      exact absurd hab (hm a ha).ne'
    · rw [h2 a ha, h2 b hb] at hab
      exact hr ha hb hab
  · dsimp only
    rw [ite_eq_left rfl, h2 u hu]; exact hm u hu

/-- **Lemma `cuts:single` (c) (Relays on one piece)**: `D` is a triangle `c < a < b`, and its smallest
vertex `c` is the only contact of `v`. -/
theorem relayed_c (htl : TriangleLeafStatement) {a b c : V} (hca : G.Adj c a) (hcb : G.Adj c b)
    (hab : G.Adj a b) (h1 : r c < r a) (h2 : r a < r b) (hvc : G.Adj v c) (hva : ¬ G.Adj v a)
    (hvb : ¬ G.Adj v b) (nva : v ≠ a) (nvb : v ≠ b) (hx : x ∉ insert v ({c, a, b} : Finset V))
    (hc : ∃ y ∈ ({c, a, b} : Finset V), G.Adj x y) : Relayed G r v x {c, a, b} := by
  have hr : Set.InjOn r ({c, a, b} : Finset V) := by
    intro y hy z hz e
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hz
    rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> first | rfl | omega
  have hv : v ∉ ({c, a, b} : Finset V) := by simp [hvc.ne, nva, nvb]
  obtain ⟨g, hg, hgr, hmin⟩ := exists_rank_first hr hv
  have gc := hgr c (by simp)
  have ga := hgr a (by simp)
  have gb := hgr b (by simp)
  have gv := hmin c (by simp)
  obtain ⟨e, he⟩ := exists_natIso (G := G) (g := g) (H := triangleLeafFour) (φ := ![v, c, a, b])
    (W := insert v {c, a, b}) (hg := hg) (injective_four hvc.ne nva nvb hca.ne hcb.ne hab.ne)
    (fun y => by simp [Fin.exists_fin_succ, eq_comm]) (fun i j => by
      refine adj_iff_of_lt (fun i j hij => ?_) i j
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [triangleLeafFour, *]) (fun i j hij => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | (simp; omega))
  have h3 := e.flexibleUpTo_mp htl
  have h4 : TwoFlex G g v {c, a, b} fun _ => True := by
    refine twoFlex_of_upTo (hg := hg) hmin (c := c) (by simp) ?_
    have e1 : e.port (natPort triangleLeafFour (1, true)) =
        ⟨(c, true), by change c ∈ insert v ({c, a, b} : Finset V); simp⟩ :=
      Subtype.ext (Prod.ext (he 1) rfl)
    have e2 : e.port (natPort triangleLeafFour (0, true)) =
        ⟨(v, true), Finset.mem_insert_self _ _⟩ :=
      Subtype.ext (Prod.ext (he 0) rfl)
    rw [e1, e2] at h3
    exact h3
  exact relayed_of_twoFlex (h4.congr fun a ha b hb h => by rwa [← hgr a ha, ← hgr b hb]) hr hv hx hc

end Eppdc.Relay
