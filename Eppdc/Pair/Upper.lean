module

public import Eppdc.Pair.Rows
public import Eppdc.Pair.Choice

/-!
# The lemma on pairs

* `SituationOne`, `SituationTwo`: the two situations of Lemma `lem:pair`, in terms of the
  increasing list of the contacts and their kinds.
* `isFlexible_of_pairScheme`: Lemma `pair:relaxed`, first assertion, for Lemma `lem:pair`.
* `ExclusiveTo`, `CommonContact`, `IsLastContact`, `IsPenultimateContact`:
  Definition `pair:contacts`.
* `isFlexible_upper_pair_one`, `isFlexible_upper_pair_two`: Lemma `lem:pair` (i) and (ii).
-/

@[expose] public section

namespace Eppdc.Pair

open Eppdc SimpleGraph

universe u

set_option linter.unusedSectionVars false

variable {V : Type u}

/-- Situation (i) of Lemma `lem:pair`: some contact is exclusive to `a`, and the last contact is
exclusive. -/
def SituationOne (κ : V → Option Bool) (l : List V) : Prop :=
  seenA κ l = true ∧ ∃ l₀ i j, l = l₀ ++ [i] ∧ κ i = some j

/-- Situation (ii) of Lemma `lem:pair`: some contact is exclusive to `a`, the last contact is
common, and the penultimate contact is exclusive to `b`. -/
def SituationTwo (κ : V → Option Bool) (l : List V) : Prop :=
  seenA κ l = true ∧ ∃ l₀ h i, l = l₀ ++ [h, i] ∧ κ h = some true ∧ κ i = none

theorem isMate_mateRel {E : OGraph V} (M : PerfMatching E.Port) : MateRel (IsMate M) :=
  ⟨IsMate.symm, IsMate.unique, IsMate.ne⟩

variable [DecidableEq V] {E : OGraph V} {W₀ : Finset V} {hW₀ : W₀ ⊆ E.verts} {nv : Bool → V}
  {κ : V → Option Bool} {l P : List V} {t : ℕ} {s : State V} {free : Set (Start V)}
  {𝔖 : Set (Start V → List V)}

theorem IsRow.lasts {W : Scheme V} (h : IsRow E nv κ l W) {s₁ s₂ s₃ s₄ : Start V}
    {w₁ w₂ w₃ w₄ : List V} (hr : W.rest = [(s₁, w₁), (s₂, w₂), (s₃, w₃), (s₄, w₄)]) :
    w₁.getLast? = w₂.getLast? ∧ w₃.getLast? = w₄.getLast? := by
  rcases h with ⟨s, rfl, h, hp, hq⟩ | ⟨s, rfl, h, hp, hq⟩ <;>
  · simp only [State.finish₁, State.finish₂, List.cons.injEq, Prod.mk.injEq, and_true] at hr
    obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ := hr
    simp [h.hp.last, h.hq.last, hp, hq]

theorem onlyTwo_adj (H : PairSetup E W₀ nv κ l) (h2 : OnlyTwo E W₀ nv) (c : V) :
    IsContact E W₀ c ↔ c ∈ l :=
  H.isContact_iff (fun _ _ r hr hadj => h2 r (E.adj_mem hadj).2 hr) c

namespace Inv

/-- The start of a waiting word is not a positive start of a new vertex. -/
theorem _root_.Eppdc.Pair.WaitOK.start_ne_new (H : PairSetup E W₀ nv κ l) {w : Wait V}
    (hPl : ∀ u ∈ P, u ∈ l) (h : WaitOK E nv P w) (j : Bool) : w.start ≠ (nv j, true) := by
  rcases h.start with ⟨i, e⟩ | ⟨d, hd, e⟩
  · rw [e]; exact fun e => by cases (Prod.mk.inj e).2
  · rw [e]; exact fun e => H.ne_new (hPl d hd) j (Prod.mk.inj e).1

/-- The start of a waiting word is not the start of a later contact. -/
theorem _root_.Eppdc.Pair.WaitOK.start_ne_later {w : Wait V} {i : V}
    (hP : ∀ u ∈ P, E.rank u < E.rank i) (h : WaitOK E nv P w) : w.start ≠ (i, true) := by
  rcases h.start with ⟨j, e⟩ | ⟨d, hd, e⟩
  · rw [e]; exact fun e => by cases (Prod.mk.inj e).2
  · rw [e]; intro e
    have := hP d hd
    rw [(Prod.mk.inj e).1] at this
    exact lt_irrefl _ this

theorem _root_.Eppdc.Pair.WaitOK.start_mem (H : PairSetup E W₀ nv κ l) {w : Wait V}
    (hPl : ∀ u ∈ P, u ∈ l) (h : WaitOK E nv P w) : w.start.1 ∈ E.verts := by
  rcases h.start with ⟨j, e⟩ | ⟨d, hd, e⟩
  · rw [e]; exact H.new_mem j
  · rw [e]; exact H.sub ((H.mem_l d).1 (hPl d hd)).1

theorem start_ne_start (H : PairSetup E W₀ nv κ l) (hPn : P.Nodup) (h : Inv E nv κ P t s) :
    s.p.start ≠ s.q.start := by
  have := h.starts_nodup H hPn
  intro e
  rw [e] at this
  simp at this

end Inv

/-- Every exterior matching has a scheme among those of the proof of Lemma `lem:pair` that satisfies
the hypotheses of Lemma `pair:combine` (ii). -/
theorem exists_pairScheme (H : PairSetup E W₀ nv κ l) (hsit : SituationOne κ l ∨ SituationTwo κ l)
    (M : PerfMatching E.Port) : ∃ W, PairScheme nv κ l W ∧ ∃ s₁ s₂ s₃ s₄ w₁ w₂ w₃ w₄,
      W.rest = [(s₁, w₁), (s₂, w₂), (s₃, w₃), (s₄, w₄)] ∧ Good (IsMate M) s₁ s₂ s₃ s₄ := by
  have hm := isMate_mateRel M
  have hAB : ((nv false, true) : Start V) ≠ (nv true, true) := fun e =>
    absurd (H.nv_inj (Prod.mk.inj e).1) (by decide)
  have hNI : ∀ i ∈ l, ∀ j, ((nv j, true) : Start V) ≠ (i, true) := fun i hi j e =>
    H.ne_new hi j (Prod.mk.inj e).1.symm
  rcases hsit with ⟨hseen, l₀, i, j, hl, hi⟩ | ⟨hseen, l₀, h, i, hl, hh, hi⟩
  · obtain ⟨g1, g2, g3, g4, g5⟩ := PairScheme.concat_facts H hl
    have hn : l₀.reverse.Nodup := List.nodup_reverse.2 (List.nodup_append.1 (hl ▸ H.nodup)).1
    cases j with
    | false =>
      have h := swept_inv H false hl
      have hp := h.inv.hp
      have hq := h.inv.hq
      rcases choice_A (A := (nv false, true)) (B := (nv true, true)) (C := (swept nv κ false l₀).q.start)
        (F := (swept nv κ false l₀).p.start) (I := (i, true)) hm
        (IsMate.exists_mate M (hp.start_mem H g1)) hAB (hq.start_ne_new H g1 _).symm
        (hp.start_ne_new H g1 _).symm (hNI i g2 _) (hq.start_ne_new H g1 _).symm
        (hp.start_ne_new H g1 _).symm (hNI i g2 _) (h.inv.start_ne_start H hn).symm
        (hq.start_ne_later g3) (hp.start_ne_later g3) with h | h | h | h
      · exact ⟨_, .A₁ hl hi, _, _, _, _, _, _, _, _, rfl, h⟩
      · exact ⟨_, .A₂ hl hi, _, _, _, _, _, _, _, _, rfl, h⟩
      · exact ⟨_, .A₃ hl hi, _, _, _, _, _, _, _, _, rfl, h⟩
      · exact ⟨_, .A₄ hl hi, _, _, _, _, _, _, _, _, rfl, h⟩
    | true =>
      have hs₀ : seenA κ l₀ = true := by
        rw [hl, seenA_append] at hseen
        simpa [seenA, hi] using hseen
      have h := swept_inv H true hl
      have hp := h.inv.hp
      have hq := h.inv.hq
      rcases choice_B (A := (nv false, true)) (B := (nv true, true)) (C := (swept nv κ true l₀).p.start)
        (F := (swept nv κ true l₀).q.start) (I := (i, true)) hm
        (IsMate.exists_mate M (hq.start_mem H g1)) (IsMate.exists_mate M (hp.start_mem H g1))
        hAB (hp.start_ne_new H g1 _).symm
        (hq.start_ne_new H g1 _).symm (hNI i g2 _) (hp.start_ne_new H g1 _).symm
        (hq.start_ne_new H g1 _).symm (hNI i g2 _) (h.inv.start_ne_start H hn)
        (hp.start_ne_later g3) (hq.start_ne_later g3) with h' | h' | h' | ⟨h1, h2, h'⟩
      · exact ⟨_, .B₁ hl hi, _, _, _, _, _, _, _, _, rfl, h'⟩
      · exact ⟨_, .B₂ hl hi, _, _, _, _, _, _, _, _, rfl, h'⟩
      · exact ⟨_, .B₃ hl hi, _, _, _, _, _, _, _, _, rfl, h'⟩
      · by_cases hr : run κ l₀ = []
        · have ht : trunk κ l₀ = l₀ := by
            conv_rhs => rw [← trunk_append_run κ l₀, hr, List.append_nil]
          have := (trunk_ready H true hl hs₀).2.1
          rw [ht] at this
          exact ⟨_, .B₄ hl hi this, _, _, _, _, _, _, _, _, rfl, h'⟩
        · obtain ⟨r1, r2, r3, r4⟩ := reversedRun_inv H hl hs₀
          obtain ⟨m, d, e⟩ := (List.eq_nil_or_concat (run κ l₀)).resolve_left hr
          rw [List.concat_eq_append] at e
          have hd : κ d = none := run_common (l := l₀) d (by simp [e])
          have hC : (swept nv κ true l₀).p.start = (d, true) := by
            have e0 : l₀ = (trunk κ l₀ ++ m) ++ [d] := by
              conv_lhs => rw [← trunk_append_run κ l₀, e]
              simp
            have hs1 : seenA κ (trunk κ l₀ ++ m) = true := by
              rw [seenA_append, seenA_trunk, hs₀]; rfl
            conv_lhs => rw [e0, swept, sweep_append, hs1, sweep_cons_none hd]
            rfl
          have hC' : (State.reversedRun nv κ l₀).q.start = (d, true) := by
            rw [State.reversedRun, State.commons, e, List.foldl_concat]
            rfl
          have hF := r1.start_ne_start H hn
          rw [hC'] at hF
          rw [hC] at h2
          have h3 := choice_last hm h1 h2 hAB (hC ▸ (hp.start_ne_new H g1 _).symm)
            (F := (State.reversedRun nv κ l₀).p.start) (r1.hp.start_ne_new H g1 _).symm hF.symm
            (hC ▸ hp.start_ne_later g3)
          exact ⟨_, .B₅ hl hi hr, _, _, _, _, _, _, _, _, rfl, h3.1⟩
  · have hl' : l = (l₀ ++ [h]) ++ [i] := by rw [hl]; simp
    obtain ⟨g1, g2, g3, g4, g5⟩ := PairScheme.concat_facts H hl'
    have hn : (l₀ ++ [h]).reverse.Nodup :=
      List.nodup_reverse.2 (List.nodup_append.1 (hl' ▸ H.nodup)).1
    have hs₀ : seenA κ l₀ = true := by
      rw [hl, seenA_append] at hseen
      simpa [seenA, hi, hh] using hseen
    have hs := swept_inv H true hl'
    have hp := hs.inv.hp
    have hq := hs.inv.hq
    rcases choice_C (A := (nv false, true)) (B := (nv true, true))
      (H := (swept nv κ true (l₀ ++ [h])).q.start)
      (P := (swept nv κ true (l₀ ++ [h])).p.start) (I := (i, true)) hm
      (IsMate.exists_mate M (hp.start_mem H g1)) (IsMate.exists_mate M (hq.start_mem H g1))
      hAB (hq.start_ne_new H g1 _).symm
      (hp.start_ne_new H g1 _).symm (hNI i g2 _) (hq.start_ne_new H g1 _).symm
      (hp.start_ne_new H g1 _).symm (hNI i g2 _) (hs.inv.start_ne_start H hn).symm
      (hq.start_ne_later g3) (hp.start_ne_later g3) with h' | h' | h' | ⟨h1, h2⟩
    · exact ⟨_, .C₁ hl hh hi, _, _, _, _, _, _, _, _, rfl, h'⟩
    · exact ⟨_, .C₂ hl hh hi, _, _, _, _, _, _, _, _, rfl, h'⟩
    · exact ⟨_, .C₃ hl hh hi, _, _, _, _, _, _, _, _, rfl, h'⟩
    · have hH : (swept nv κ true (l₀ ++ [h])).q.start = (h, true) := by
        rw [swept, sweep_append, sweep_cons_some hh]; rfl
      rw [hH] at h2
      obtain ⟨r1, r2, r3, r4⟩ := doubledRun_inv H hl hs₀
      have hh3 : ∀ u ∈ l₀.reverse, E.rank u < E.rank h := fun u hu =>
        (List.pairwise_append.1 (hl ▸ H.sorted)).2.2 u (List.mem_reverse.1 hu) h (by simp)
      have hl₀ : ∀ u ∈ l₀.reverse, u ∈ l := fun u hu => by
        rw [hl]; exact List.mem_append_left _ (List.mem_reverse.1 hu)
      have h3 := choice_last hm h1 h2 hAB (hH ▸ (hq.start_ne_new H g1 _).symm)
        (F := (State.doubledRun nv κ l₀).q.start) (r1.hq.start_ne_new H hl₀ _).symm
        (r1.hq.start_ne_later hh3).symm (hH ▸ hq.start_ne_later g3)
      exact ⟨_, .C₄ hl hh hi, _, _, _, _, _, _, _, _, rfl, h3.2⟩

/-- **Lemma `pair:relaxed`**, first assertion, for Lemma `lem:pair`.  Suppose that the contacts are
as in situation (i) or (ii), and that `𝔖` is a flexible set of relaxed systems on `D` whose paths
at the free starts (positive starts of contacts) are accepted by all schemes of the proof.  Then
the order of `E` is flexible. -/
theorem isFlexible_of_pairScheme (H : PairSetup E W₀ nv κ l) (h2 : OnlyTwo E W₀ nv)
    (hsit : SituationOne κ l ∨ SituationTwo κ l)
    (hfree : ∀ s ∈ free, s ∈ (E.sub W₀ hW₀).starts → s.2 = true ∧ IsContact E W₀ s.1)
    (h𝔖 : RelaxedFlexibleSet (E.sub W₀ hW₀) free 𝔖)
    (hacc : ∀ W, PairScheme nv κ l W → ∀ f ∈ W.fed, (f.target, true) ∈ free → ∀ σ ∈ 𝔖,
      AcceptsPath E f (σ (f.target, true))) : IsFlexible E := by
  intro M
  have hseen : seenA κ l = true := hsit.elim And.left And.left
  obtain ⟨W, hW, s₁, s₂, s₃, s₄, w₁, w₂, w₃, w₄, hr, hg⟩ := exists_pairScheme H hsit M
  have hrow := hW.row H hseen
  have hsch := hrow.isScheme H h2
  have hlasts := hrow.lasts hr
  have hne : W₀.Nonempty := by
    obtain ⟨c, hc, _⟩ := List.any_eq_true.1 hseen
    exact ⟨c, ((H.mem_l c).1 hc).1⟩
  exact hsch.exists_closes_of_four hne hfree h𝔖
    (fun σ hσ => hsch.accepts_of_free (hW₀ := hW₀) H.old_lt (h𝔖.1 σ hσ)
      fun f hf hx => hacc W hW f hf hx σ hσ) M hr hlasts.1 hlasts.2 hg.1 hg.2.1 hg.2.2

/-- A flexible order as a flexible set of relaxed systems without free starts. -/
theorem relaxedFlexibleSet_of_isFlexible {D : OGraph V} (h : IsFlexible D) :
    RelaxedFlexibleSet D ∅ {σ | IsSystem D σ} :=
  ⟨fun _ hσ => isRelaxedSystem_of_isSystem hσ ∅, h⟩

/-! ### The statement in terms of contacts -/

/-- The old vertex `c` is a contact of the two new vertices `a`, `b`. -/
def ContactOf (E : OGraph V) (W₀ : Finset V) (a b c : V) : Prop :=
  c ∈ W₀ ∧ (E.graph.Adj c a ∨ E.graph.Adj c b)

/-- The contact `c` is exclusive to `a`: it is adjacent to `a` and not to `b`.  The contacts
exclusive to `b` are given by `ExclusiveTo E W₀ b a`. -/
def ExclusiveTo (E : OGraph V) (W₀ : Finset V) (a b c : V) : Prop :=
  c ∈ W₀ ∧ E.graph.Adj c a ∧ ¬ E.graph.Adj c b

/-- The contact `c` is common: it is adjacent to both `a` and `b`. -/
def CommonContact (E : OGraph V) (W₀ : Finset V) (a b c : V) : Prop :=
  c ∈ W₀ ∧ E.graph.Adj c a ∧ E.graph.Adj c b

/-- The greatest contact. -/
def IsLastContact (E : OGraph V) (W₀ : Finset V) (a b i : V) : Prop :=
  ContactOf E W₀ a b i ∧ ∀ c, ContactOf E W₀ a b c → c ≠ i → E.rank c < E.rank i

/-- The greatest contact other than the last one. -/
def IsPenultimateContact (E : OGraph V) (W₀ : Finset V) (a b h : V) : Prop :=
  ContactOf E W₀ a b h ∧ ∃ i, IsLastContact E W₀ a b i ∧ h ≠ i ∧
    ∀ c, ContactOf E W₀ a b c → c ≠ i → c ≠ h → E.rank c < E.rank h

/-- The two new vertices as a function on `Bool`. -/
def newPair (a b : V) (j : Bool) : V := if j then b else a

@[simp] theorem newPair_false (a b : V) : newPair a b false = a := rfl
@[simp] theorem newPair_true (a b : V) : newPair a b true = b := rfl

open Classical in
/-- The kind of a contact. -/
noncomputable def kindOf (E : OGraph V) (a b c : V) : Option Bool :=
  if E.graph.Adj c a then if E.graph.Adj c b then none else some false else some true

/-- A finite set can be listed in increasing order. -/
theorem exists_sorted_list (r : V → ℤ) (S : Finset V) (hr : Set.InjOn r S) :
    ∃ l : List V, l.Pairwise (fun u v => r u < r v) ∧ ∀ c, c ∈ l ↔ c ∈ S := by
  induction S using Finset.induction_on_max_value r with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert a s ha hmax ih =>
    obtain ⟨l, hl, hmem⟩ := ih (hr.mono (by simp))
    refine ⟨l ++ [a], List.pairwise_append.2 ⟨hl, by simp, ?_⟩, by simp [hmem, or_comm]⟩
    intro u hu v hv
    obtain rfl := List.mem_singleton.1 hv
    have hus := (hmem u).1 hu
    refine lt_of_le_of_ne (hmax u hus) fun e => ha ?_
    have : u = v := hr (by simp [hus]) (by simp) e
    exact this ▸ hus

/-- The greatest member of an increasing list is its last member. -/
theorem eq_concat_of_max {r : V → ℤ} {l : List V} (hl : l.Pairwise fun u v => r u < r v) {i : V}
    (hi : i ∈ l) (hmax : ∀ c ∈ l, c ≠ i → r c < r i) : ∃ l₀, l = l₀ ++ [i] := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l₀, x, rfl⟩
  · simp at hi
  · rw [List.concat_eq_append] at *
    refine ⟨l₀, ?_⟩
    by_cases hx : x = i
    · rw [hx]
    · have h1 := hmax x (by simp) hx
      have h2 : i ∈ l₀ := by simpa [Ne.symm hx] using hi
      have h3 := (List.pairwise_append.1 hl).2.2 i h2 x (by simp)
      omega

/-- The setup of the section for two adjacent new vertices `a < b`. -/
theorem exists_pairSetup {a b : V} (hW₀ : W₀ ⊆ E.verts) (ha : a ∈ E.verts) (hb : b ∈ E.verts)
    (haW : a ∉ W₀) (hbW : b ∉ W₀) (hab : E.graph.Adj a b) (hlt : E.rank a < E.rank b)
    (hold : ∀ u ∈ W₀, ∀ r ∈ E.verts, r ∉ W₀ → E.rank u < E.rank r) :
    ∃ l, PairSetup E W₀ (newPair a b) (kindOf E a b) l ∧ ∀ c, c ∈ l ↔ ContactOf E W₀ a b c := by
  classical
  obtain ⟨l, hl, hmem⟩ := exists_sorted_list E.rank
    (W₀.filter fun c => E.graph.Adj c a ∨ E.graph.Adj c b)
    (E.rank_injOn.mono fun x hx => hW₀ (Finset.mem_filter.1 hx).1)
  have hmem' : ∀ c, c ∈ l ↔ ContactOf E W₀ a b c := fun c => by
    rw [hmem, Finset.mem_filter]; rfl
  refine ⟨l, ⟨hW₀, ?_, ?_, hlt, hab, hold, hl, fun c => ?_, fun c hc j => ?_⟩, hmem'⟩
  · rintro (_ | _) <;> assumption
  · rintro (_ | _) <;> assumption
  · rw [hmem']; simp [ContactOf]
  · have := ((hmem' c).1 hc).2
    unfold kindOf
    cases j <;> by_cases h1 : E.graph.Adj c a <;> by_cases h2 : E.graph.Adj c b <;>
      simp_all

section Upper

variable {a b : V}

theorem kindOf_eq_false {c : V} (h : ExclusiveTo E W₀ a b c) : kindOf E a b c = some false := by
  simp [kindOf, h.2.1, h.2.2]

theorem kindOf_eq_true {c : V} (h : ExclusiveTo E W₀ b a c) : kindOf E a b c = some true := by
  simp [kindOf, h.2.2]

theorem kindOf_eq_none {c : V} (h : CommonContact E W₀ a b c) : kindOf E a b c = none := by
  simp [kindOf, h.2.1, h.2.2]

theorem seenA_kindOf {l : List V} (hmem : ∀ c, c ∈ l ↔ ContactOf E W₀ a b c)
    (h : ∃ c, ExclusiveTo E W₀ a b c) : seenA (kindOf E a b) l = true := by
  obtain ⟨c, hc⟩ := h
  exact List.any_eq_true.2 ⟨c, (hmem c).2 ⟨hc.1, Or.inl hc.2.1⟩, by rw [kindOf_eq_false hc]; rfl⟩

theorem situationOne_of (H : PairSetup E W₀ (newPair a b) (kindOf E a b) l)
    (hmem : ∀ c, c ∈ l ↔ ContactOf E W₀ a b c) (h1 : ∃ c, ExclusiveTo E W₀ a b c) {i : V}
    (hi : IsLastContact E W₀ a b i) (hie : ExclusiveTo E W₀ a b i ∨ ExclusiveTo E W₀ b a i) :
    SituationOne (kindOf E a b) l := by
  obtain ⟨l₀, hl⟩ := eq_concat_of_max H.sorted ((hmem i).2 hi.1)
    fun c hc hci => hi.2 c ((hmem c).1 hc) hci
  refine ⟨seenA_kindOf hmem h1, l₀, i, ?_⟩
  rcases hie with h | h
  · exact ⟨false, hl, kindOf_eq_false h⟩
  · exact ⟨true, hl, kindOf_eq_true h⟩

theorem situationTwo_of (H : PairSetup E W₀ (newPair a b) (kindOf E a b) l)
    (hmem : ∀ c, c ∈ l ↔ ContactOf E W₀ a b c) (h1 : ∃ c, ExclusiveTo E W₀ a b c) {h i : V}
    (hi : IsLastContact E W₀ a b i) (hic : CommonContact E W₀ a b i)
    (hh : IsPenultimateContact E W₀ a b h) (hhe : ExclusiveTo E W₀ b a h) :
    SituationTwo (kindOf E a b) l := by
  obtain ⟨l₁, hl⟩ := eq_concat_of_max H.sorted ((hmem i).2 hi.1)
    fun c hc hci => hi.2 c ((hmem c).1 hc) hci
  obtain ⟨hhc, i', hi', hhi, hmax⟩ := hh
  obtain rfl : i' = i := by
    by_contra hne
    have h1 := hi.2 i' hi'.1 hne
    have h2 := hi'.2 i hi.1 (Ne.symm hne)
    omega
  have hs := H.sorted
  rw [hl] at hs
  have hs' := List.pairwise_append.1 hs
  have hin : i' ∉ l₁ := fun h' => lt_irrefl _ (hs'.2.2 i' h' i' (by simp))
  obtain ⟨l₀, hl₀⟩ := eq_concat_of_max hs'.1 (i := h)
    (by have := (hmem h).2 hhc; rw [hl] at this; simpa [hhi] using this)
    (fun c hc hch => hmax c ((hmem c).1 (by rw [hl]; simp [hc])) (fun e => hin (e ▸ hc)) hch)
  exact ⟨seenA_kindOf hmem h1, l₀, h, i', by rw [hl, hl₀]; simp, kindOf_eq_true hhe,
    kindOf_eq_none hic⟩

theorem pair_facts (ha : a ∈ E.verts) (hb : b ∈ E.verts) (hab : E.graph.Adj a b)
    (hlt : E.rank a < E.rank b)
    (htop : ∀ v ∈ E.verts, v ≠ a → v ≠ b → E.rank v < E.rank a) :
    (∃ l, PairSetup E (E.verts \ {a, b}) (newPair a b) (kindOf E a b) l ∧
      ∀ c, c ∈ l ↔ ContactOf E (E.verts \ {a, b}) a b c) ∧
      OnlyTwo E (E.verts \ {a, b}) (newPair a b) := by
  have hnew : ∀ r ∈ E.verts, r ∉ E.verts \ {a, b} → r = a ∨ r = b := fun r hr h => by
    by_contra hn
    exact h (by simpa [hr] using hn)
  refine ⟨exists_pairSetup Finset.sdiff_subset ha hb (by simp) (by simp) hab hlt ?_, ?_⟩
  · intro u hu r hr hrW
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    have := htop u hu.1 hu.2.1 hu.2.2
    rcases hnew r hr hrW with rfl | rfl
    · exact this
    · exact this.trans hlt
  · intro r hr hrW
    rcases hnew r hr hrW with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-- **Lemma `lem:pair` (i)** (Upper pair).  Let `a < b` be the two greatest vertices of `E` and let
them be adjacent.  Suppose that the order of `D = E - {a, b}` is flexible, that some contact is
exclusive to `a`, and that the last contact is exclusive to `a` or to `b`.  Then the order of `E`
is flexible. -/
theorem isFlexible_upper_pair_one (ha : a ∈ E.verts) (hb : b ∈ E.verts) (hab : E.graph.Adj a b)
    (hlt : E.rank a < E.rank b)
    (htop : ∀ v ∈ E.verts, v ≠ a → v ≠ b → E.rank v < E.rank a)
    (hD : IsFlexible (E.sub (E.verts \ {a, b}) Finset.sdiff_subset))
    (h1 : ∃ c, ExclusiveTo E (E.verts \ {a, b}) a b c) {i : V}
    (hi : IsLastContact E (E.verts \ {a, b}) a b i)
    (hie : ExclusiveTo E (E.verts \ {a, b}) a b i ∨ ExclusiveTo E (E.verts \ {a, b}) b a i) :
    IsFlexible E := by
  obtain ⟨⟨l, H, hmem⟩, h2⟩ := pair_facts ha hb hab hlt htop
  exact isFlexible_of_pairScheme H h2 (Or.inl (situationOne_of H hmem h1 hi hie))
    (fun _ h => absurd h (Set.notMem_empty _)) (relaxedFlexibleSet_of_isFlexible hD) fun _ _ _ _ h => absurd h (Set.notMem_empty _)

/-- **Lemma `lem:pair` (ii)** (Upper pair).  Let `a < b` be the two greatest vertices of `E` and let
them be adjacent.  Suppose that the order of `D = E - {a, b}` is flexible, that some contact is
exclusive to `a`, that the last contact is common, and that the penultimate contact is exclusive to
`b`.  Then the order of `E` is flexible. -/
theorem isFlexible_upper_pair_two (ha : a ∈ E.verts) (hb : b ∈ E.verts) (hab : E.graph.Adj a b)
    (hlt : E.rank a < E.rank b)
    (htop : ∀ v ∈ E.verts, v ≠ a → v ≠ b → E.rank v < E.rank a)
    (hD : IsFlexible (E.sub (E.verts \ {a, b}) Finset.sdiff_subset))
    (h1 : ∃ c, ExclusiveTo E (E.verts \ {a, b}) a b c) {h i : V}
    (hi : IsLastContact E (E.verts \ {a, b}) a b i)
    (hic : CommonContact E (E.verts \ {a, b}) a b i)
    (hh : IsPenultimateContact E (E.verts \ {a, b}) a b h)
    (hhe : ExclusiveTo E (E.verts \ {a, b}) b a h) : IsFlexible E := by
  obtain ⟨⟨l, H, hmem⟩, h2⟩ := pair_facts ha hb hab hlt htop
  exact isFlexible_of_pairScheme H h2 (Or.inr (situationTwo_of H hmem h1 hi hic hh hhe))
    (fun _ h => absurd h (Set.notMem_empty _)) (relaxedFlexibleSet_of_isFlexible hD) fun _ _ _ _ h => absurd h (Set.notMem_empty _)

end Upper

end Eppdc.Pair
