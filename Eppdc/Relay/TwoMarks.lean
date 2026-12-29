module

public import Eppdc.Relay.Stack

/-!
# Inserting an edge

* `DblTwo.insert_edge`: Lemma `cuts:twomarks` (Inserting an edge).
-/

@[expose] public section

namespace Eppdc.Relay

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {r : V → ℤ} {v x : V} {Q W N : Finset V}

/-- The matchings of a set of paired families that closes every perfect matching. -/
theorem flexible_matchings {S U : Type*} {𝒯 : Set (S → U)} (p : ∀ t ∈ 𝒯, Paired t)
    (h : ∀ M, ∃ t ∈ 𝒯, FamCloses t M) :
    Flexible {A | ∃ t, ∃ h : t ∈ 𝒯, A = (p t h).matching} := fun M => by
  obtain ⟨t, ht, h⟩ := h M
  exact ⟨_, ⟨t, ht, rfl⟩, (p t ht).closes_iff.2 h⟩

open Classical in
/-- The edges of the graph on `W + b`, where `N` is the set of the neighbours of `b` in `W`. -/
theorem star_add {b : V} (hb : b ∉ W) (hN : ∀ y, y ∈ N ↔ y ∈ W ∧ G.Adj b y) (y z : V) :
    (if G.Adj y z ∧ y ∈ W ∧ z ∈ W then 2 else 0) + 2 * ∑ t ∈ N, ec [t, b] y z =
      if G.Adj y z ∧ y ∈ insert b W ∧ z ∈ insert b W then 2 else 0 := by
  rw [sum_star fun h => hb ((hN b).1 h).1]
  refine two_add ?_ ?_
  · simp only [Finset.mem_insert, hN]
    constructor
    · rintro ⟨h, rfl | h1, rfl | h2⟩
      · exact absurd rfl h.ne
      · exact Or.inr (Or.inr ⟨⟨h2, h⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨⟨h1, h.symm⟩, rfl⟩)
      · exact Or.inl ⟨h, h1, h2⟩
    · rintro (⟨h, h1, h2⟩ | ⟨⟨h1, h⟩, rfl⟩ | ⟨⟨h1, h⟩, rfl⟩)
      · exact ⟨h, Or.inr h1, Or.inr h2⟩
      · exact ⟨h.symm, Or.inr h1, Or.inl rfl⟩
      · exact ⟨h, Or.inl rfl, Or.inr h1⟩
  · rintro ⟨⟨-, h1, h2⟩, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact hb h2
    · exact hb h1

theorem ec_swap (a b y z : V) : ec [a, b] y z = ec [b, a] y z := by
  rw [ec_pair, ec_pair, Sym2.eq_swap]

theorem ec_three (a b c y z : V) : ec [a, b, c] y z = ec [a, b] y z + ec [b, c] y z :=
  ec_cons (q := [b, c]) rfl

/-- The second group of ports in the proof of `cuts:twomarks`: `inl c` are the ports `F, G`,
`inr (inl true)` and `inr (inl false)` are `a⁺` and `b⁺`, and `inr (inr c)` are `f, g`. -/
abbrev EdgeGroup := Bool ⊕ Bool ⊕ Bool

/-- The matching of the second group for `λ = inl l` and `o = inr (inr o)`. -/
def edgeMatching (l o : Bool) : PerfMatching EdgeGroup where
  mate
    | Sum.inl c => if c = l then Sum.inr (Sum.inl true) else Sum.inr (Sum.inr o)
    | Sum.inr (Sum.inl true) => Sum.inl l
    | Sum.inr (Sum.inl false) => Sum.inr (Sum.inr (!o))
    | Sum.inr (Sum.inr c) => if c = o then Sum.inl (!l) else Sum.inr (Sum.inl false)
  mate_mate := by revert l o; decide
  mate_ne := by revert l o; decide

theorem flexible_edgeMatching : Flexible {A | ∃ l o, A = edgeMatching l o} := by
  have h : ∀ {l o l' o' : Bool} (s : EdgeGroup), (edgeMatching l o).mate s ≠ (edgeMatching l' o').mate s →
      edgeMatching l o ≠ edgeMatching l' o' := fun s h e => h (by rw [e])
  refine (flexible_of_card_six (by decide) (h (Sum.inl true) (by decide))
    (h (Sum.inl true) (by decide)) (c := Sum.inr (Sum.inl false)) (A₁ := edgeMatching true true)
    (A₂ := edgeMatching false true) (A₃ := edgeMatching true false) (A₄ := edgeMatching false false)
    (by decide) (by decide) (by decide)).mono ?_
  rintro A (rfl | rfl | rfl | rfl)
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- The family of `cuts:twomarks`. -/
structure IsEdgeFam (v x a b : V) (Q : Finset V) (σ Φ : Start V → List V) (γ δ : Start V)
    (l o : Bool) : Prop where
  at_l : Φ (v, l) = [v, x, a, b]
  at_m : Φ (v, !l) = σ (v, o)
  ap : Φ (a, true) = [a, x, b]
  am : Φ (a, false) = [a, v]
  bp : Φ (b, true) = b :: (σ (v, !o)).tail
  bm : Φ (b, false) = [b, v, a]
  at_γ : Φ γ = app (σ γ) [v, b, a]
  other : ∀ s : Start V, s.1 ∈ Q → s ≠ γ → Φ s = σ s

/-- **Lemma `cuts:twomarks` (Inserting an edge).**  Let `v, Q` be a strongly double order with two
marks at `x ∈ Q`.  Let `ab` be an edge such that `v` and `x` are adjacent to both `a` and `b` and no
other vertex of `Q` is adjacent to `a` or `b`.  Then the order `v, a, b, Q` is strongly double with two
marks. -/
theorem DblTwo.insert_edge (h : DblTwo G r v x Q) {a b : V} (hxQ : x ∈ Q) (hvQ : v ∉ Q) (haQ : a ∉ Q)
    (hbQ : b ∉ Q) (hab : G.Adj a b) (hva : G.Adj v a) (hvb : G.Adj v b) (hxa : G.Adj x a)
    (hxb : G.Adj x b) (hno : ∀ y ∈ Q, y ≠ x → ¬ G.Adj y a ∧ ¬ G.Adj y b) (h1 : r a < r b)
    (h2 : ∀ y ∈ Q, r b < r y) : DblTwo G r v x (insert a (insert b Q)) := by
  classical
  intro M
  have hx2 := h2 x hxQ
  let W := insert a (insert b Q)
  have iQ : ∀ {u}, u ∈ Q → u ∈ W := fun h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have ia : a ∈ W := Finset.mem_insert_self _ _
  have ib : b ∈ W := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have haW : a ∉ insert b Q := by rw [Finset.mem_insert]; exact fun h => h.elim hab.ne haQ
  have hvW : v ∉ W := by
    rw [Finset.mem_insert, Finset.mem_insert]
    exact fun h => h.elim hva.ne fun h => h.elim hvb.ne hvQ
  let S := (st (insert v Q) : Finset (Start V))
  let P := (st (insert v W) : Finset (Start V))
  have pP : ∀ {u : V}, u = v ∨ u ∈ W → ∀ c, ((u, c) : Start V) ∈ P := fun h c =>
    mem_st.2 (Finset.mem_insert.2 h)
  have pS : ∀ c, ((v, c) : Start V) ∈ S := fun c => mem_st.2 (Finset.mem_insert_self _ _)
  -- the names of the ports
  let d : (S ⊕ Bool) ⊕ EdgeGroup → P ⊕ (Bool × Bool)
    | Sum.inl (Sum.inl s) => if h : s.1.1 ∈ Q then Sum.inl ⟨s.1, mem_st.2 (Finset.mem_insert_of_mem (iQ h))⟩
        else Sum.inr (s.1.2, true)
    | Sum.inl (Sum.inr true) => Sum.inl ⟨(a, false), pP (Or.inr ia) _⟩
    | Sum.inl (Sum.inr false) => Sum.inl ⟨(b, false), pP (Or.inr ib) _⟩
    | Sum.inr (Sum.inl c) => Sum.inl ⟨(v, c), pP (Or.inl rfl) _⟩
    | Sum.inr (Sum.inr (Sum.inl true)) => Sum.inl ⟨(a, true), pP (Or.inr ia) _⟩
    | Sum.inr (Sum.inr (Sum.inl false)) => Sum.inl ⟨(b, true), pP (Or.inr ib) _⟩
    | Sum.inr (Sum.inr (Sum.inr c)) => Sum.inr (c, false)
  have dQ : ∀ s : S, ∀ h : s.1.1 ∈ Q, d (Sum.inl (Sum.inl s)) =
      Sum.inl ⟨s.1, mem_st.2 (Finset.mem_insert_of_mem (iQ h))⟩ := fun s h => dite_eq_left h
  have dv : ∀ c, d (Sum.inl (Sum.inl ⟨(v, c), pS c⟩)) = Sum.inr (c, true) := fun c => dite_eq_right hvQ
  have dsurj : Function.Surjective d := by
    rintro (⟨⟨u, c⟩, hu⟩ | ⟨c, _ | _⟩)
    · have hu' := Finset.mem_insert.1 (mem_st.1 hu)
      by_cases e1 : u = v
      · subst e1; exact ⟨Sum.inr (Sum.inl c), rfl⟩
      by_cases e2 : u = a
      · subst e2
        cases c
        · exact ⟨Sum.inl (Sum.inr true), rfl⟩
        · exact ⟨Sum.inr (Sum.inr (Sum.inl true)), rfl⟩
      by_cases e3 : u = b
      · subst e3
        cases c
        · exact ⟨Sum.inl (Sum.inr false), rfl⟩
        · exact ⟨Sum.inr (Sum.inr (Sum.inl false)), rfl⟩
      have hQ : u ∈ Q := ((Finset.mem_insert.1 (hu'.resolve_left e1)).resolve_left e2 |>
        Finset.mem_insert.1).resolve_left e3
      exact ⟨Sum.inl (Sum.inl ⟨(u, c), mem_st.2 (Finset.mem_insert_of_mem hQ)⟩), dQ _ hQ⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr c)), rfl⟩
    · exact ⟨Sum.inl (Sum.inl ⟨(v, c), pS c⟩), dv c⟩
  have dcard : Fintype.card ((S ⊕ Bool) ⊕ EdgeGroup) = Fintype.card (P ⊕ (Bool × Bool)) := by
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool, Fintype.card_prod, S, P,
      natCard_eq_two_mul]
    rw [Finset.card_insert_of_notMem hvQ, Finset.card_insert_of_notMem hvW,
      Finset.card_insert_of_notMem haW, Finset.card_insert_of_notMem hbQ]
    omega
  let e := (Equiv.ofBijective d ((Fintype.bijective_iff_surjective_and_card d).2 ⟨dsurj, dcard⟩)).symm
  have ed : ∀ z, e (d z) = z := fun z => Equiv.symm_apply_eq _ |>.2 rfl
  have ev : ∀ c, e (Sum.inr (c, true)) = Sum.inl (Sum.inl ⟨(v, c), pS c⟩) := fun c =>
    (congrArg e (dv c)).symm.trans (ed (Sum.inl (Sum.inl ⟨(v, c), pS c⟩)))
  -- the choice of the matchings
  have hpair : ∀ t ∈ {t' | ∃ σ, (IsTwo G r v Q σ ∧ Nontriv v σ ∧ ∀ b, (σ (v, b)).take 2 = [v, x]) ∧
      t' = fun s : S => (σ s.1).getLast?}, Paired t := by
    rintro _ ⟨σ, hσ, rfl⟩; exact hσ.1.paired
  have f₁ := flexible_matchings hpair fun M => by
    obtain ⟨σ, h1, h2, h3⟩ := h M
    exact ⟨_, ⟨σ, ⟨h1, h2⟩, rfl⟩, h3⟩
  have hg : ∀ A : PerfMatching S, ∃ g : S, ∀ t ∈ {t' | ∃ σ, (IsTwo G r v Q σ ∧ Nontriv v σ ∧
      ∀ b, (σ (v, b)).take 2 = [v, x]) ∧ t' = fun s : S => (σ s.1).getLast?}, (∀ s, t (A.mate s) = t s) →
      ∃ t ∈ {t' | ∃ σ, (IsTwo G r v Q σ ∧ Nontriv v σ ∧ ∀ b, (σ (v, b)).take 2 = [v, x]) ∧
        t' = fun s : S => (σ s.1).getLast?}, (∀ s, t (A.mate s) = t s) ∧ t g = some v := by
    intro A
    by_cases hA : ∃ t ∈ {t' | ∃ σ, (IsTwo G r v Q σ ∧ Nontriv v σ ∧ ∀ b, (σ (v, b)).take 2 = [v, x]) ∧
        t' = fun s : S => (σ s.1).getLast?}, ∀ s, t (A.mate s) = t s
    · obtain ⟨_, ⟨σ, hσ, rfl⟩, ht⟩ := hA
      have h3 := hσ.1.term v
      rw [ite_eq_left (Finset.mem_insert_self _ _)] at h3
      obtain ⟨s, hs, h4⟩ : ∃ s ∈ st (insert v Q), (σ s).getLast? = some v := by
        by_contra hn
        push Not at hn
        rw [Finset.sum_eq_zero fun s hs => by rw [lc, ite_eq_right (hn s hs)]] at h3
        omega
      exact ⟨⟨s, hs⟩, fun _ _ _ => ⟨_, ⟨σ, hσ, rfl⟩, ht, h4⟩⟩
    · exact ⟨⟨(v, true), pS _⟩, fun t ht h => absurd ⟨t, ht, h⟩ hA⟩
  choose g hg using hg
  have f₂ := flexible_split f₁ g
  have hcross : (linkMatching e M (boolPairs Bool)).mate (Sum.inl (Sum.inl ⟨(v, true), pS _⟩)) =
      Sum.inr (Sum.inr (Sum.inr true)) := by
    have := linkMatching_inr e M (boolPairs Bool) (true, true)
    rw [ev] at this
    exact this.trans (ed (Sum.inr (Sum.inr (Sum.inr true))))
  obtain ⟨B, ⟨A, ⟨t, ht, rfl⟩, hB⟩, C, ⟨l, o, rfl⟩, hc⟩ := exists_sum_closes
    (M := linkMatching e M (boolPairs Bool)) f₂ flexible_edgeMatching ⟨_, true, true, rfl⟩
    ⟨_, _, hcross⟩
  obtain ⟨_, ⟨σ, ⟨hσ, hσn, hσx⟩, rfl⟩, hmate, hgv⟩ := hg _ t ht (hpair t ht).apply_mate
  generalize (hpair t ht).matching = A at hB hmate hgv
  obtain ⟨γ, hγ, hB⟩ : ∃ γ : S, (σ γ.1).getLast? = some v ∧ B = splitPair A γ := by
    rcases hB with h | h
    · exact ⟨_, hgv, h⟩
    · exact ⟨_, (hmate _).trans hgv, h⟩
  have hδ : (σ (A.mate γ).1).getLast? = some v := (hmate γ).trans hγ
  have harr : ∀ s : S, (σ s.1).getLast? = some v → s.1.1 ∈ Q ∧ s.1.2 = false := by
    rintro ⟨⟨u, c⟩, hu⟩ hs
    rcases Finset.mem_insert.1 (mem_st.1 hu) with e | hu
    · obtain rfl : u = v := e
      exact absurd hs (hσn c)
    · refine ⟨hu, ?_⟩
      cases c
      · rfl
      · rcases (hσ.pos u hu).last hs with e | e
        · exact absurd hu (e ▸ hvQ)
        · exact absurd e.1 hvQ
  obtain ⟨hγQ, hγf⟩ := harr γ hγ
  obtain ⟨hδQ, -⟩ := harr _ hδ
  have hvne : ∀ {s : Start V}, s.1 ∈ Q → ∀ c, s ≠ (v, c) := fun hs c e => hvQ (by rw [e] at hs; exact hs)
  have hane : ∀ {s : Start V}, s.1 ∈ Q → ∀ c, s ≠ (a, c) := fun hs c e => haQ (by rw [e] at hs; exact hs)
  have hbne : ∀ {s : Start V}, s.1 ∈ Q → ∀ c, s ≠ (b, c) := fun hs c e => hbQ (by rw [e] at hs; exact hs)
  -- the family
  obtain ⟨Φ, H⟩ : ∃ Φ, IsEdgeFam v x a b Q σ Φ γ.1 (A.mate γ).1 l o := by
    refine ⟨fun s => if s = (v, l) then [v, x, a, b] else if s = (v, !l) then σ (v, o) else
      if s = (a, true) then [a, x, b] else if s = (a, false) then [a, v] else
      if s = (b, true) then b :: (σ (v, !o)).tail else if s = (b, false) then [b, v, a] else
      if s = γ.1 then app (σ γ.1) [v, b, a] else σ s, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun s hs hs' => ?_⟩
    · simp
    · simp
    · simp [hva.ne.symm]
    · simp [hva.ne.symm]
    · simp [hvb.ne.symm, hab.ne.symm]
    · simp [hvb.ne.symm, hab.ne.symm]
    · simp [hvne hγQ, hane hγQ, hbne hγQ]
    · simp [hvne hs, hane hs, hbne hs, hs']
  -- the two marked paths
  have htl : ∀ c, Arm G (fun y => y ∈ Q) x (σ (v, c)).tail ∧ ∃ w, σ (v, c) = v :: x :: w := by
    intro c
    obtain ⟨w, hw⟩ : ∃ w, σ (v, c) = v :: x :: w := by
      have h3 := hσx c
      rcases hw : σ (v, c) with _ | ⟨y, _ | ⟨z, w⟩⟩
      · rw [hw] at h3; simp at h3
      · rw [hw] at h3; simp at h3
      · rw [hw] at h3
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h3
        exact ⟨w, by rw [h3.1, h3.2]⟩
    refine ⟨?_, w, hw⟩
    have h3 := hσ.dep c
    rw [hw] at h3 ⊢
    exact ⟨rfl, (List.isChain_cons_cons.1 h3.2.1).2, (List.nodup_cons.1 h3.2.2.1).2,
      fun u hu => h3.2.2.2 u (List.mem_cons_of_mem _ hu)⟩
  have hlast : ∀ c z, (z :: (σ (v, c)).tail).getLast? = (σ (v, c)).getLast? := by
    intro c z
    obtain ⟨w, hw⟩ := (htl c).2
    rw [hw]; simp
  have hvba : Arm G (fun y => y = b ∨ y = a) v [v, b, a] := by
    refine (Arm.pair (P := fun y => y = b ∨ y = a) hab.symm (Or.inr rfl)).cons hvb ?_ (Or.inl rfl)
      fun _ _ h => h
    simp [hvb.ne, hva.ne]
  have hγlast : (Φ γ.1).getLast? = some a := by
    rw [H.at_γ, app, getLast?_append_tail hγ rfl]; rfl
  have m1 : ∀ {P : V → Prop} {y z w : V}, G.Adj y z → G.Adj z w → y ≠ w → P z → P w →
      Arm G P y [y, z, w] := fun h3 h4 h5 h6 h7 => by
    simp [Arm, h3, h4, h3.ne, h4.ne, h5, h6, h7]
  refine ⟨Φ, ⟨fun u hu => ?_, fun u hu => ?_, fun c => ?_, fun y z => ?_, fun y => ?_⟩, ⟨fun c => ?_,
    fun c => ?_⟩, ?_⟩
  · rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [H.ap]
      exact m1 hxa.symm hxb hab.ne ⟨iQ hxQ, h1.trans hx2⟩ ⟨ib, h1⟩
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [H.bp]
      refine (htl _).1.cons hxb.symm (fun h => ?_) ⟨iQ hxQ, hx2⟩ fun y _ hy => ⟨iQ hy, h2 y hy⟩
      rcases (htl _).1.mem h with e | e
      · exact hbQ (e ▸ hxQ)
      · exact hbQ e
    · rw [H.other (u, true) hu fun e => by rw [← e] at hγf; cases hγf]
      exact (hσ.pos u hu).imp fun y hy => ⟨iQ hy.1, hy.2⟩
  · rcases Finset.mem_insert.1 hu with rfl | hu'
    · rw [H.am]; exact Arm.pair hva.symm (Or.inl rfl)
    clear hu
    rcases Finset.mem_insert.1 hu' with rfl | hu
    · rw [H.bm]; exact m1 hvb.symm hva hab.ne.symm (Or.inl rfl) (Or.inr ⟨ia, h1⟩)
    · have hA := (hσ.neg u hu).imp (Q := fun y => y = v ∨ (y ∈ W ∧ r y < r u)) fun y hy =>
        hy.imp id fun hy => ⟨iQ hy.1, hy.2⟩
      by_cases h3 : (u, false) = γ.1
      · rw [h3, H.at_γ, ← h3]
        refine hA.app (by rw [h3]; exact hγ) hvba (fun y hy hy' => ?_) fun y hy => ?_
        · have h4 : y ∉ Q := by rcases hvba.2.2.2 y hy with rfl | rfl <;> assumption
          have h5 : y ≠ v := by
            rcases hvba.2.2.2 y hy with rfl | rfl
            · exact hvb.ne.symm
            · exact hva.ne.symm
          rcases (hσ.neg u hu).mem hy' with e | e | e
          · exact h4 (e ▸ hu)
          · exact h5 e
          · exact h4 e.1
        · rcases hvba.2.2.2 y hy with rfl | rfl
          · exact Or.inr ⟨ib, h2 u hu⟩
          · exact Or.inr ⟨ia, h1.trans (h2 u hu)⟩
      · rw [H.other (u, false) hu h3]; exact hA
  · rcases Bool.eq_or_eq_not c l with rfl | rfl
    · rw [H.at_l]
      refine (m1 (P := fun y => y ∈ W) hxa hab hxb.ne ia ib).cons ?_ ?_ (iQ hxQ) fun _ _ h => h
      · obtain ⟨w, hw⟩ := (htl true).2
        have := (hσ.dep true).2.1
        rw [hw] at this
        exact (List.isChain_cons_cons.1 this).1
      · simp [hva.ne, hvb.ne, (memNe hxQ hvQ).symm]
    · rw [H.at_m]; exact (hσ.dep o).imp fun y => iQ
  · -- the edges
    have hvx : ∀ c, ec (σ (v, c)) y z = ec [v, x] y z + ec (σ (v, c)).tail y z := fun c => by
      conv_lhs => rw [(hσ.dep c).eq_cons]
      exact ec_cons (htl c).1.head
    have s1 : ∑ s ∈ st Q, ec (Φ s) y z = ∑ s ∈ st Q, ec (σ s) y z + ec [v, b, a] y z := by
      have : ∀ s ∈ st Q, ec (Φ s) y z = ec (σ s) y z + if s = γ.1 then ec [v, b, a] y z else 0 := by
        intro s hs
        by_cases h3 : s = γ.1
        · rw [ite_eq_left h3, h3, H.at_γ, ec_app hγ rfl]
        · rw [ite_eq_right h3, H.other s (mem_st.1 hs) h3]; rfl
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left (mem_st.2 hγQ)]
    have s2 := hσ.edge y z
    rw [sum_st_insert hvQ] at s2
    have s3 : ec (Φ (v, true)) y z + ec (Φ (v, false)) y z = ec [v, x, a, b] y z + ec (σ (v, o)) y z := by
      have h3 := H.at_l
      have h4 := H.at_m
      cases l
      · rw [h3, show (true : Bool) = !false from rfl, h4]; omega
      · rw [h3, show (false : Bool) = !true from rfl, h4]
    have s4 : ec (σ (v, true)) y z + ec (σ (v, false)) y z = ec (σ (v, o)) y z + ec (σ (v, !o)) y z := by
      cases o
      · exact add_comm _ _
      · rfl
    have s5 := hvx (!o)
    have hbW : b ∉ insert v Q := by rw [Finset.mem_insert]; exact fun h => h.elim hvb.ne.symm hbQ
    have haW' : a ∉ insert b (insert v Q) := by
      rw [Finset.mem_insert, Finset.mem_insert]
      exact fun h => h.elim hab.ne fun h => h.elim hva.ne.symm haQ
    have hvx' : v ≠ x := (memNe hxQ hvQ).symm
    have k1 := star_add (G := G) (N := {v, x}) hbW (fun y => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hvb.symm⟩
        · exact ⟨Or.inr hxQ, hxb.symm⟩
      · rintro ⟨h3 | h3, h4⟩
        · exact Or.inl h3
        · by_contra h5
          push Not at h5
          exact (hno y h3 h5.2).2 h4.symm) y z
    have k2 := star_add (G := G) (N := {b, v, x}) haW' (fun y => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, hab⟩
        · exact ⟨Or.inr (Or.inl rfl), hva.symm⟩
        · exact ⟨Or.inr (Or.inr hxQ), hxa.symm⟩
      · rintro ⟨h3 | h3 | h3, h4⟩
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · by_contra h5
          push Not at h5
          exact (hno y h3 h5.2.2).1 h4.symm) y z
    have hW : insert a (insert b (insert v Q)) = insert v W := by
      ext u; simp only [W, Finset.mem_insert]; tauto
    rw [hW] at k2
    rw [← k2, ← k1, ← s2, Finset.sum_pair hvx', Finset.sum_insert (by simp [hvb.ne.symm, hxb.ne.symm]),
      Finset.sum_pair hvx']
    change ∑ s ∈ st (insert v (insert a (insert b Q))), _ = _
    rw [sum_st_insert hvW, sum_st_insert haW, sum_st_insert hbQ, s1, H.ap, H.am, H.bp, H.bm,
      ec_cons (htl _).1.head]
    have t1 := ec_cons (x := v) (q := [x, a, b]) (y := x) (a := y) (b := z) rfl
    rw [ec_three] at t1
    rw [ec_three a x b, ec_three b v a, ec_three v b a]
    have t2 := ec_swap a x y z
    have t3 := ec_swap b x y z
    have t4 := ec_swap b v y z
    have t5 := ec_swap b a y z
    have t6 := ec_swap a v y z
    omega
  · -- the terminal vertices
    have s1 : ∑ s ∈ st Q, lc (Φ s) y + lc [v] y = ∑ s ∈ st Q, lc (σ s) y + lc [a] y := by
      have : ∀ s ∈ st Q, lc (Φ s) y + (if s = γ.1 then lc [v] y else 0) = lc (σ s) y +
          if s = γ.1 then lc [a] y else 0 := by
        intro s hs
        by_cases h3 : s = γ.1
        · rw [ite_eq_left h3, ite_eq_left h3, h3, lc_congr (q := [a]) hγlast, lc_congr (q := [v]) hγ]
          omega
        · rw [ite_eq_right h3, ite_eq_right h3, H.other s (mem_st.1 hs) h3]
      have := Finset.sum_congr rfl this
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left (mem_st.2 hγQ), ite_eq_left (mem_st.2 hγQ)] at this
      exact this
    have s2 := hσ.term y
    rw [sum_st_insert hvQ] at s2
    have s3 : lc (Φ (v, true)) y + lc (Φ (v, false)) y = lc [v, x, a, b] y + lc (σ (v, o)) y := by
      have h3 := H.at_l
      have h4 := H.at_m
      cases l
      · rw [h3, show (true : Bool) = !false from rfl, h4]; omega
      · rw [h3, show (false : Bool) = !true from rfl, h4]
    have s4 : lc (σ (v, true)) y + lc (σ (v, false)) y = lc (σ (v, o)) y + lc (σ (v, !o)) y := by
      cases o
      · exact add_comm _ _
      · rfl
    change ∑ s ∈ st (insert v (insert a (insert b Q))), _ = _
    rw [sum_st_insert hvW, sum_st_insert haW, sum_st_insert hbQ, H.ap, H.am, H.bp, H.bm,
      lc_congr (hlast (!o) b)]
    have t1 : lc [v, x, a, b] y = lc [b] y := lc_congr rfl
    have t2 : lc [a, x, b] y = lc [b] y := lc_congr rfl
    have t3 : lc [a, v] y = lc [v] y := lc_congr rfl
    have t4 : lc [b, v, a] y = lc [a] y := lc_congr rfl
    rw [lc_single] at t1 t2 t3 t4 s1
    rw [lc_single] at s1
    simp only [Finset.mem_insert] at s2 ⊢
    by_cases e1 : y = v
    · subst e1
      simp only [hva.ne, hvb.ne, ite_true, ite_false, true_or] at *
      omega
    by_cases e2 : y = a
    · subst e2
      simp only [hab.ne, e1, haQ, ite_true, ite_false, or_true, or_false] at *
      omega
    by_cases e3 : y = b
    · subst e3
      simp only [e1, e2, hbQ, ite_true, ite_false, or_true, or_false] at *
      omega
    · simp only [e1, e2, e3, ite_false, false_or] at *
      omega
  · rcases Bool.eq_or_eq_not c l with rfl | rfl
    · rw [H.at_l]; simp [hvb.ne.symm]
    · rw [H.at_m]; exact hσn o
  · rcases Bool.eq_or_eq_not c l with rfl | rfl
    · rw [H.at_l]; rfl
    · rw [H.at_m]; exact hσx o
  · -- the terminal matching
    let τ : (S ⊕ Bool) ⊕ EdgeGroup → Option V
      | Sum.inl (Sum.inl s) => if s = γ then some a else (σ s.1).getLast?
      | Sum.inl (Sum.inr c) => if c then some v else some a
      | Sum.inr (Sum.inl c) => if c = l then some b else (σ (v, o)).getLast?
      | Sum.inr (Sum.inr (Sum.inl c)) => if c then some b else (σ (v, !o)).getLast?
      | Sum.inr (Sum.inr (Sum.inr c)) => (σ (v, c)).getLast?
    have τv : ∀ c, τ (Sum.inl (Sum.inl ⟨(v, c), pS c⟩)) = (σ (v, c)).getLast? := fun c =>
      ite_eq_right fun e => hvne hγQ c (congrArg Subtype.val e).symm
    refine famCloses_of_links e hc (τ := τ) ?_ ?_ ?_
    · rintro ((s | (_ | _)) | (c | (_ | _) | c))
      · rw [sum_mate_inl, hB]
        by_cases h3 : s = γ
        · rw [h3, splitPair_left]; simp [τ]
        by_cases h4 : s = A.mate γ
        · rw [h4, splitPair_right]; simp [τ, hδ]
        · rw [splitPair_of_ne h3 h4]
          have h5 : A.mate s ≠ γ := fun h => h4 (A.mate_eq_iff.1 h)
          simp only [τ, h3, h5, ite_false]
          exact hmate s
      · rw [sum_mate_inl, hB, splitPair_false]; simp [τ]
      · rw [sum_mate_inl, hB, splitPair_true]; simp [τ, hδ]
      · rw [sum_mate_inr]
        rcases Bool.eq_or_eq_not c l with rfl | rfl <;> simp [τ, edgeMatching]
      · rw [sum_mate_inr]; simp [τ, edgeMatching]
      · rw [sum_mate_inr]; simp [τ, edgeMatching]
      · rw [sum_mate_inr]
        rcases Bool.eq_or_eq_not c o with rfl | rfl <;> simp [τ, edgeMatching]
    · have h4 : ∀ c, e (Sum.inr (c, false)) = Sum.inr (Sum.inr (Sum.inr c)) := fun c =>
        ed (Sum.inr (Sum.inr (Sum.inr c)))
      rintro ⟨c, _ | _⟩
      · change τ (e (Sum.inr (c, true))) = τ (e (Sum.inr (c, false)))
        rw [ev, h4, τv]
      · change τ (e (Sum.inr (c, false))) = τ (e (Sum.inr (c, true)))
        rw [ev, h4, τv]
    · intro s
      obtain ⟨z, hz⟩ := dsurj (Sum.inl s)
      rw [← hz, ed]
      rcases z with (s' | (_ | _)) | (c | (_ | _) | c)
      · by_cases h3 : s'.1.1 ∈ Q
        · rw [dQ s' h3] at hz
          obtain rfl := Sum.inl_injective hz
          by_cases h4 : s' = γ
          · simp only [τ, h4, ite_true]; exact hγlast
          · simp only [τ, h4, ite_false]
            rw [H.other s'.1 h3 fun e => h4 (Subtype.ext e)]
        · have h4 : d (Sum.inl (Sum.inl s')) = Sum.inr (s'.1.2, true) := dite_eq_right h3
          rw [h4] at hz; cases hz
      · obtain rfl := Sum.inl_injective hz
        change (Φ (b, false)).getLast? = _
        rw [H.bm]; rfl
      · obtain rfl := Sum.inl_injective hz
        change (Φ (a, false)).getLast? = _
        rw [H.am]; rfl
      · obtain rfl := Sum.inl_injective hz
        change (Φ (v, c)).getLast? = _
        rcases Bool.eq_or_eq_not c l with rfl | rfl
        · rw [H.at_l]; simp [τ]
        · rw [H.at_m]; simp [τ]
      · obtain rfl := Sum.inl_injective hz
        change (Φ (b, true)).getLast? = _
        rw [H.bp, hlast]; simp [τ]
      · obtain rfl := Sum.inl_injective hz
        change (Φ (a, true)).getLast? = _
        rw [H.ap]; rfl
      · cases hz

end Eppdc.Relay
