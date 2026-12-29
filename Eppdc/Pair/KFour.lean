module

public import Eppdc.Pair.FourTable
public import Eppdc.Pair.Upper

/-!
# Appending a four-clique

* `State.finishFour`: the completion of a partial scheme by a row of the table.
* `KFourScheme`: the sixteen kinds of schemes in the proof of Lemma `lem:kfour`.
* `isFlexible_of_kfourScheme`: Lemma `pair:relaxed`, first assertion, for Lemma `lem:kfour`.
* `isFlexible_append_four_clique`: Lemma `lem:kfour`.
-/

@[expose] public section

namespace Eppdc.Pair

open Eppdc SimpleGraph

universe u

set_option linter.unusedSectionVars false

variable {V : Type u}

/-- The completion of a partial scheme, both of whose words wait at `x`, by the row `r` of the
table.  The first waiting word is the word of `F`, the second one is the word at `z⁺`. -/
def State.finishFour (vt : Fin 4 → V) (r : Fin 8) (s : State V) : Scheme V :=
  ⟨s.fed, [((vt 0, true), (fourWord r 0).map vt), ((vt 1, false), (fourWord r 1).map vt),
    ((vt 1, true), (fourWord r 2).map vt), ((vt 2, false), (fourWord r 3).map vt),
    ((vt 2, true), (fourWord r 4).map vt), ((vt 3, true), (fourWord r 5).map vt),
    (s.p.start, s.p.word ++ (fourWord r 6).map vt),
    (s.q.start, s.q.word ++ (fourWord r 7).map vt)]⟩

/-- The partial scheme of case (I) for the four-clique: the word at `x` is continued by `z`, and the
word at `y` by the edge `yx`. -/
def State.fourOne (nv : Bool → V) (z : V) (s : State V) : State V :=
  (s.swap.excl nv z).swap.cross nv

/-- The partial scheme of case (II) for the four-clique: the word at `y` is continued by `yxz`. -/
def State.fourTwo (nv : Bool → V) (z : V) (s : State V) : State V :=
  ((s.cross nv).excl nv z).swap

/-- The schemes that are used in the proof of Lemma `lem:kfour`. The vertices `y, a, b, x` are
`vt 0, vt 1, vt 2, vt 3`; the sweep uses the two vertices `y` and `x`. -/
inductive KFourScheme (vt : Fin 4 → V) (κ : V → Option Bool) (l : List V) : Scheme V → Prop
  | one (r : Fin 8) {l₀ : List V} {z : V} (hl : l = l₀ ++ [z]) (hz : κ z = some true) :
      KFourScheme vt κ l
        (((swept (newPair (vt 0) (vt 3)) κ true l₀).fourOne (newPair (vt 0) (vt 3)) z).finishFour
          vt r)
  | two (r : Fin 8) {l₀ : List V} {z : V} (hl : l = l₀ ++ [z]) (hz : κ z = some true) :
      KFourScheme vt κ l
        (((swept (newPair (vt 0) (vt 3)) κ true l₀).fourTwo (newPair (vt 0) (vt 3)) z).finishFour
          vt r)

variable [DecidableEq V] {E : OGraph V} {W₀ : Finset V} {hW₀ : W₀ ⊆ E.verts} {vt : Fin 4 → V}
  {κ : V → Option Bool} {l P : List V} {s : State V} {free : Set (Start V)}
  {𝔖 : Set (Start V → List V)}

/-- The hypotheses on the four new vertices `y < a < b < x`. -/
structure FourSetup (E : OGraph V) (W₀ : Finset V) (vt : Fin 4 → V) (κ : V → Option Bool)
    (l : List V) : Prop where
  pair : PairSetup E W₀ (newPair (vt 0) (vt 3)) κ l
  mem : ∀ i, vt i ∈ E.verts
  notMem : ∀ i, vt i ∉ W₀
  only : ∀ r ∈ E.verts, r ∉ W₀ → ∃ i, r = vt i
  lt : ∀ i j, i < j → E.rank (vt i) < E.rank (vt j)
  adj : ∀ i j, i ≠ j → E.graph.Adj (vt i) (vt j)
  middle : ∀ c ∈ W₀, ¬ E.graph.Adj c (vt 1) ∧ ¬ E.graph.Adj c (vt 2)

namespace FourSetup

theorem inj (H : FourSetup E W₀ vt κ l) : Function.Injective vt := by
  intro i j e
  by_contra h
  exact E.graph.loopless.irrefl _ (e ▸ H.adj i j h)

theorem adj_old (H : FourSetup E W₀ vt κ l) : ∀ c ∈ W₀, ∀ r, r ∉ W₀ → E.graph.Adj c r →
    ∃ j, r = newPair (vt 0) (vt 3) j := by
  intro c hc r hr h
  obtain ⟨i, rfl⟩ := H.only r (E.adj_mem h).2 hr
  fin_cases i
  · exact ⟨false, rfl⟩
  · exact absurd h (H.middle c hc).1
  · exact absurd h (H.middle c hc).2
  · exact ⟨true, rfl⟩

theorem isContact_iff (H : FourSetup E W₀ vt κ l) (c : V) : IsContact E W₀ c ↔ c ∈ l :=
  H.pair.isContact_iff H.adj_old c

end FourSetup

/-- Both waiting words are at `x`, and the edge `yx` has been used once. -/
structure FourState (E : OGraph V) (vt : Fin 4 → V) (κ : V → Option Bool) (l : List V)
    (s : State V) (z : V) : Prop where
  inv : Inv E (newPair (vt 0) (vt 3)) κ l.reverse 1 s
  posp : s.p.pos = true
  hq : s.q = ⟨(z, true), [z, vt 3], true⟩
  hz : z ∈ l

/-- The continuation of a word that ends at `x` by letters of the clique. -/
theorem isArm_append_map (H : FourSetup E W₀ vt κ l) {s : Start V} {w : List V} {t : List (Fin 4)}
    (hw : IsArm E s w) (hl : w.getLast? = some (vt 3)) (hn : ((3 : Fin 4) :: t).Nodup)
    (hd : ∀ i ∈ t, vt i ∉ w) (hs : ∀ i ∈ t, SignOK E s (vt i)) :
    IsArm E s (w ++ t.map vt) := by
  refine hw.append hl (by simpa using isChain_map H.adj hn)
    ((List.nodup_cons.1 hn).2.map H.inj) (fun u hu => ?_) fun u hu => ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
    exact hd i hi
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
    exact hs i hi

namespace FourState

variable {z : V}

theorem arm_p (H : FourSetup E W₀ vt κ l) (h : FourState E vt κ l s z) (r : Fin 8) :
    IsArm E s.p.start (s.p.word ++ (fourWord r 6).map vt) := by
  have hp := h.inv.hp
  have hlast : s.p.word.getLast? = some (vt 3) := by rw [hp.last, h.posp]; rfl
  refine isArm_append_map H hp.arm hlast (fourWord_six r).1 (fun i hi hm => ?_) fun i hi => ?_
  · have h12 := (fourWord_six r).2 i hi
    rcases hp.old _ hm with ⟨j, e⟩ | hm
    · cases j
      · have := H.inj (show vt i = vt 0 from e)
        subst this; revert h12; decide
      · have := H.inj (show vt i = vt 3 from e)
        subst this; revert h12; decide
    · exact H.notMem i ((H.pair.mem_l _).1 (List.mem_reverse.1 hm)).1
  · have h12 := (fourWord_six r).2 i hi
    rcases hp.start with ⟨j, e⟩ | ⟨d, hd, e⟩
    · cases j
      · exact absurd e (hp.start_ne H.pair h.posp)
      · rw [e, signOK_false]
        refine H.lt i 3 ?_
        rcases h12 with rfl | rfl <;> decide
    · rw [e, signOK_true]
      exact H.pair.old_lt d ((H.pair.mem_l _).1 (List.mem_reverse.1 hd)).1 _ (H.mem i) (H.notMem i)

theorem arm_q (H : FourSetup E W₀ vt κ l) (h : FourState E vt κ l s z) (r : Fin 8) :
    IsArm E s.q.start (s.q.word ++ (fourWord r 7).map vt) := by
  have hq := h.inv.hq
  have hlast : s.q.word.getLast? = some (vt 3) := by rw [h.hq]; rfl
  have hz := ((H.pair.mem_l _).1 h.hz).1
  refine isArm_append_map H hq.arm hlast (fourWord_seven r) (fun i hi hm => ?_) fun i hi => ?_
  · rw [h.hq] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e
    · exact H.notMem i (e ▸ hz)
    · have := H.inj e
      subst this
      exact (List.nodup_cons.1 (fourWord_seven r)).1 hi
  · rw [h.hq, signOK_true]
    exact H.pair.old_lt z hz _ (H.mem i) (H.notMem i)

/-- The words of a row, with their last letters. -/
theorem rest_last (h : FourState E vt κ l s z) (r : Fin 8) (k : Fin 8) :
    ((s.finishFour vt r).rest[k.1]?).map (fun p => p.2.getLast?) =
      some (some (vt (fourLast r k))) := by
  have h6 : ∀ k : Fin 8, k.1 < 6 → ((fourWord r k).map vt).getLast? = some (vt (fourLast r k)) :=
    fun k hk => by rw [List.getLast?_map, fourWord_last r k hk]; rfl
  have h7 : ∀ (w : List V) (k : Fin 8), ¬ k.1 < 6 → w.getLast? = some (vt 3) →
      (w ++ (fourWord r k).map vt).getLast? = some (vt (fourLast r k)) := fun w k hk hw => by
    rw [getLast?_append_of_last hw, ← List.map_cons, List.getLast?_map, fourWord_last' r k hk]; rfl
  have hlp : s.p.word.getLast? = some (vt 3) := by rw [h.inv.hp.last, h.posp]; rfl
  have hlq : s.q.word.getLast? = some (vt 3) := by rw [h.hq]; rfl
  fin_cases k
  · exact congrArg some (h6 0 (by decide))
  · exact congrArg some (h6 1 (by decide))
  · exact congrArg some (h6 2 (by decide))
  · exact congrArg some (h6 3 (by decide))
  · exact congrArg some (h6 4 (by decide))
  · exact congrArg some (h6 5 (by decide))
  · exact congrArg some (h7 _ 6 (by decide) hlp)
  · exact congrArg some (h7 _ 7 (by decide) hlq)

theorem rest_length (vt : Fin 4 → V) (r : Fin 8) (s : State V) :
    (s.finishFour vt r).rest.length = 8 := rfl

/-- Every row of the table for the four-clique gives a scheme. -/
theorem isScheme (H : FourSetup E W₀ vt κ l) (h : FourState E vt κ l s z) (r : Fin 8) :
    IsScheme E W₀ (s.finishFour vt r) := by
  have hinj := H.inj
  have hlp : s.p.word.getLast? = some (vt 3) := by rw [h.inv.hp.last, h.posp]; rfl
  have hlq : s.q.word.getLast? = some (vt 3) := by rw [h.hq]; rfl
  have hold : ∀ u ∈ W₀, ∀ w : List (Fin 4), u ∉ w.map vt := fun u hu w hm => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hm
    exact H.notMem i hu
  have harm6 : ∀ k : Fin 8, k.1 < 6 →
      IsArm E (vt (fourStart k).1, (fourStart k).2) ((fourWord r k).map vt) := fun k hk =>
    isArm_map hinj H.adj H.lt (fourWord_arm r k hk).1 (fourWord_arm r k hk).2.1
      (fourWord_arm r k hk).2.2
  refine isScheme_of_fed H.pair l.reverse_perm H.adj_old h.inv.hfed h.inv.targets
    [(vt 0, false), (vt 3, false), (vt 0, true), (vt 1, false), (vt 1, true), (vt 2, false),
      (vt 2, true), (vt 3, true)] ?_ ?_ ?_ ?_ ?_ ?_
    (fun u v => edgeInd (vt 0) (vt 3) u v + (edgeCount u v ((fourWord r 0).map vt) +
      edgeCount u v ((fourWord r 1).map vt) + edgeCount u v ((fourWord r 2).map vt) +
      edgeCount u v ((fourWord r 3).map vt) + edgeCount u v ((fourWord r 4).map vt) +
      edgeCount u v ((fourWord r 5).map vt) + edgeCount u v ((3 :: fourWord r 6).map vt) +
      edgeCount u v ((3 :: fourWord r 7).map vt))) ?_ ?_ ?_
  · simp [hinj.eq_iff]
  · rintro ⟨v, b⟩
    constructor
    · intro hv
      have : ∃ j, v = vt j := by
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
        rcases hv with h | h | h | h | h | h | h | h <;> exact ⟨_, h.1⟩
      obtain ⟨j, rfl⟩ := this
      exact ⟨H.mem j, H.notMem j⟩
    · rintro ⟨h3, h4⟩
      obtain ⟨j, rfl⟩ := H.only v h3 h4
      fin_cases j <;> cases b <;> simp
  · rw [List.perm_iff_count]
    intro x
    have h5 := h.inv.starts.count_eq x
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.count_cons, List.count_append, List.count_nil, newPair_false, newPair_true] at h5 ⊢
    omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact harm6 0 (by decide)
    · exact harm6 1 (by decide)
    · exact harm6 2 (by decide)
    · exact harm6 3 (by decide)
    · exact harm6 4 (by decide)
    · exact harm6 5 (by decide)
    · exact h.arm_p H r
    · exact h.arm_q H r
  · intro p hp
    have hp : p ∈ (s.finishFour vt r).rest := hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have := h.rest_last r ⟨k, hk⟩
    rw [List.getElem?_eq_getElem hk] at this
    exact ⟨_, H.mem _, H.notMem _, Option.some_inj.1 this⟩
  · intro v hv hvW
    obtain ⟨i, rfl⟩ := H.only v hv hvW
    rw [← fourLast_count r i]
    have e : (s.finishFour vt r).rest.map (fun p => p.2.getLast?) =
        ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).map fun k => some (vt (fourLast r k)) := by
      refine List.ext_getElem? fun k => ?_
      rw [List.getElem?_map, List.getElem?_map]
      by_cases hk : k < 8
      · rw [h.rest_last r ⟨k, hk⟩]
        have : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8))[k]? = some ⟨k, hk⟩ :=
          eight_getElem? ⟨k, hk⟩
        rw [this]; rfl
      · rw [List.getElem?_eq_none (by rw [rest_length]; omega),
          List.getElem?_eq_none (by simp; omega)]
        rfl
    have e2 := congrArg (List.countP fun o => decide (o = some (vt i))) e
    rw [List.countP_map, List.countP_map] at e2
    refine Eq.trans e2 ?_
    congr 1
    funext k
    simp [hinj.eq_iff]
  · intro u v
    have h1 := h.inv.edges u v
    simp only [Scheme.edges, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, edgeCount_append_of_last u v hlp, edgeCount_append_of_last u v hlq,
      newPair_false, newPair_true] at h1 ⊢
    omega
  · intro u v huv
    have h0 : edgeInd (vt 0) (vt 3) u v = 0 := by
      rcases huv with hu | hv
      · exact edgeInd_eq_zero_left _ (fun e => H.notMem _ (e ▸ hu)) fun e => H.notMem _ (e ▸ hu)
      · exact edgeInd_eq_zero_right _ (fun e => H.notMem _ (e ▸ hv)) fun e => H.notMem _ (e ▸ hv)
    have hz : ∀ w : List (Fin 4), edgeCount u v (w.map vt) = 0 := fun w =>
      edgeCount_eq_zero _ (huv.imp (fun h => hold u h w) fun h => hold v h w)
    simp only [h0, hz]
  · intro u v hu hv huv
    obtain ⟨i, rfl⟩ := H.only u (E.adj_mem huv).1 hu
    obtain ⟨j, rfl⟩ := H.only v (E.adj_mem huv).2 hv
    have hij : i ≠ j := by rintro rfl; exact E.graph.loopless.irrefl _ huv
    simp only [edgeCount_map hinj, edgeInd_map hinj]
    exact fourEdges_eq r i j hij

end FourState

/-- The state of case (I). -/
theorem fourOne_state (H : FourSetup E W₀ vt κ l) (hseen : seenA κ l = true) {l₀ : List V} {z : V}
    (hl : l = l₀ ++ [z]) (hz : κ z = some true) :
    FourState E vt κ l
      ((swept (newPair (vt 0) (vt 3)) κ true l₀).fourOne (newPair (vt 0) (vt 3)) z) z := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := PairScheme.concat_facts H.pair hl
  have hs₀ : seenA κ l₀ = true := by
    rw [hl, seenA_append] at hseen
    simpa [seenA, hz] using hseen
  have h := swept_inv H.pair true hl
  rw [hs₀, Bool.and_true] at h
  have hp := h.readyp rfl
  have h1 := (h.inv.swap.excl H.pair g2 g3 (by rw [State.swap_p, h.posq, hz])).swap
  have h2 := h1.cross H.pair g5 hp.1 hp.2
  rw [g4] at h2
  refine ⟨h2, ?_, ?_, g2⟩
  · change (!(swept (newPair (vt 0) (vt 3)) κ true l₀).p.pos) = _; rw [h.posp]; rfl
  · change (⟨(z, true), [z, newPair (vt 0) (vt 3) (swept (newPair (vt 0) (vt 3)) κ true l₀).q.pos],
      (swept (newPair (vt 0) (vt 3)) κ true l₀).q.pos⟩ : Wait V) = _
    rw [h.posq]; rfl

/-- The state of case (II). -/
theorem fourTwo_state (H : FourSetup E W₀ vt κ l) (hseen : seenA κ l = true) {l₀ : List V} {z : V}
    (hl : l = l₀ ++ [z]) (hz : κ z = some true) :
    FourState E vt κ l
      ((swept (newPair (vt 0) (vt 3)) κ true l₀).fourTwo (newPair (vt 0) (vt 3)) z) z := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := PairScheme.concat_facts H.pair hl
  have hs₀ : seenA κ l₀ = true := by
    rw [hl, seenA_append] at hseen
    simpa [seenA, hz] using hseen
  have h := swept_inv H.pair true hl
  rw [hs₀, Bool.and_true] at h
  have hp := h.readyp rfl
  have h1 := h.inv.cross H.pair g1 hp.1 hp.2
  have hpos : ((swept (newPair (vt 0) (vt 3)) κ true l₀).cross (newPair (vt 0) (vt 3))).p.pos
      = true := by
    change (!(swept (newPair (vt 0) (vt 3)) κ true l₀).p.pos) = _; rw [h.posp]; rfl
  have h2 := (h1.excl H.pair g2 g3 (by rw [hpos, hz])).swap
  rw [g4] at h2
  refine ⟨h2, h.posq, ?_, g2⟩
  change (⟨(z, true), [z, newPair (vt 0) (vt 3)
      ((swept (newPair (vt 0) (vt 3)) κ true l₀).cross (newPair (vt 0) (vt 3))).p.pos],
      ((swept (newPair (vt 0) (vt 3)) κ true l₀).cross (newPair (vt 0) (vt 3))).p.pos⟩ : Wait V) = _
  rw [hpos]; rfl

/-- The situation of Lemma `lem:kfour`: some contact is exclusive to `y`, and the last contact is
exclusive to `x`. -/
def SituationFour (κ : V → Option Bool) (l : List V) : Prop :=
  seenA κ l = true ∧ ∃ l₀ z, l = l₀ ++ [z] ∧ κ z = some true

theorem KFourScheme.state (H : FourSetup E W₀ vt κ l) (hseen : seenA κ l = true) {W : Scheme V}
    (hW : KFourScheme vt κ l W) : ∃ s z r, W = s.finishFour vt r ∧ FourState E vt κ l s z := by
  cases hW with
  | one r hl hz => exact ⟨_, _, r, rfl, fourOne_state H hseen hl hz⟩
  | two r hl hz => exact ⟨_, _, r, rfl, fourTwo_state H hseen hl hz⟩

/-- All schemes in the proof of Lemma `lem:kfour` are schemes. -/
theorem KFourScheme.isScheme (H : FourSetup E W₀ vt κ l) (hseen : seenA κ l = true) {W : Scheme V}
    (hW : KFourScheme vt κ l W) : IsScheme E W₀ W := by
  obtain ⟨s, z, r, rfl, h⟩ := hW.state H hseen
  exact h.isScheme H r

/-- The eight starts of the table for a state. -/
def fourStarts (vt : Fin 4 → V) (s : State V) : List (Start V) :=
  [(vt 0, true), (vt 1, false), (vt 1, true), (vt 2, false), (vt 2, true), (vt 3, true),
    s.p.start, s.q.start]

/-- The eight schemes of one of the cases (I) and (II) close `M` if their common set `S(𝒲)` is
open. -/
theorem FourState.exists_closes {z : V} (H : FourSetup E W₀ vt κ l) (h : FourState E vt κ l s z)
    (hfree : ∀ s ∈ free, s ∈ (E.sub W₀ hW₀).starts → s.2 = true ∧ IsContact E W₀ s.1)
    (h𝔖 : RelaxedFlexibleSet (E.sub W₀ hW₀) free 𝔖)
    (hacc : ∀ r, ∀ f ∈ (s.finishFour vt r).fed, (f.target, true) ∈ free → ∀ σ ∈ 𝔖,
      AcceptsPath E f (σ (f.target, true)))
    (M : PerfMatching E.Port) (hopen : IsOpen (IsMate M) (fourStarts vt s)) :
    ∃ σ, IsSystem E σ ∧ SysCloses E σ M := by
  refine IsScheme.exists_closes_of_flexible (hW₀ := hW₀) fourMatching flexible_fourMatching
    (fourStarts vt s) rfl (fun r => s.finishFour vt r) (fun r => h.isScheme H r) (fun _ => rfl) ?_
    ⟨z, ((H.pair.mem_l z).1 h.hz).1⟩ hfree h𝔖
    (fun r σ hσ => (h.isScheme H r).accepts_of_free (hW₀ := hW₀) H.pair.old_lt (h𝔖.1 σ hσ)
      fun f hf hx => hacc r f hf hx σ hσ) M hopen
  intro r i p q hp hq
  have h1 := h.rest_last r i
  have h2 := h.rest_last r (fourMate r i)
  rw [hp] at h1
  have hq' : (s.finishFour vt r).rest[(fourMate r i).1]? = some q := hq
  rw [hq'] at h2
  have h1' : p.2.getLast? = some (vt (fourLast r i)) := Option.some_inj.1 h1
  have h2' : q.2.getLast? = some (vt (fourLast r (fourMate r i))) := Option.some_inj.1 h2
  rw [h1', h2', fourLast_mate]

/-- **Lemma `pair:relaxed`**, first assertion, for Lemma `lem:kfour`.  Suppose that `𝔖` is a
flexible set of relaxed systems on `D` whose paths at the free starts (positive starts of contacts)
are accepted by all schemes of the proof of Lemma `lem:kfour`.  Then the order of `E` is
flexible. -/
theorem isFlexible_of_kfourScheme (H : FourSetup E W₀ vt κ l) (hsit : SituationFour κ l)
    (hfree : ∀ s ∈ free, s ∈ (E.sub W₀ hW₀).starts → s.2 = true ∧ IsContact E W₀ s.1)
    (h𝔖 : RelaxedFlexibleSet (E.sub W₀ hW₀) free 𝔖)
    (hacc : ∀ W, KFourScheme vt κ l W → ∀ f ∈ W.fed, (f.target, true) ∈ free → ∀ σ ∈ 𝔖,
      AcceptsPath E f (σ (f.target, true))) : IsFlexible E := by
  intro M
  obtain ⟨hseen, l₀, z, hl, hz⟩ := hsit
  have h1 := fourOne_state H hseen hl hz
  have h2 := fourTwo_state H hseen hl hz
  by_cases ho : IsOpen (IsMate M) (fourStarts vt
      ((swept (newPair (vt 0) (vt 3)) κ true l₀).fourOne (newPair (vt 0) (vt 3)) z))
  · exact h1.exists_closes H hfree h𝔖 (fun r => hacc _ (.one r hl hz)) M ho
  · refine h2.exists_closes H hfree h𝔖 (fun r => hacc _ (.two r hl hz)) M ?_
    obtain ⟨g1, g2, g3, g4, g5⟩ := PairScheme.concat_facts H.pair hl
    have h := swept_inv H.pair true hl
    set s := swept (newPair (vt 0) (vt 3)) κ true l₀ with hs
    have hn : l₀.reverse.Nodup :=
      List.nodup_reverse.2 (List.nodup_append.1 (hl ▸ H.pair.nodup)).1
    -- the start `Q` does not belong to `S_I`
    have hQ : s.q.start ∉ fourStarts vt (s.fourOne (newPair (vt 0) (vt 3)) z) := by
      have a1 := h.inv.hq.start_ne_new H.pair g1
      have a2 := h.inv.start_ne_start H.pair hn
      have a3 := h.inv.hq.start_ne_later g3
      have a4 : ∀ i, i = 1 ∨ i = 2 → ∀ b, s.q.start ≠ (vt i, b) := by
        intro i hi b e
        rcases h.inv.hq.start with ⟨j, e'⟩ | ⟨d, hd, e'⟩
        · rw [e'] at e
          cases j
          · have := H.inj (show vt 0 = vt i from (Prod.mk.inj e).1)
            subst this; revert hi; decide
          · have := H.inj (show vt 3 = vt i from (Prod.mk.inj e).1)
            subst this; revert hi; decide
        · rw [e'] at e
          exact H.notMem i ((Prod.mk.inj e).1 ▸ ((H.pair.mem_l d).1 (g1 d hd)).1)
      have e1 : (s.fourOne (newPair (vt 0) (vt 3)) z).p.start = s.p.start := rfl
      have e2 : (s.fourOne (newPair (vt 0) (vt 3)) z).q.start = (z, true) := rfl
      simp only [fourStarts, e1, e2, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨a1 false, a4 1 (Or.inl rfl) _, a4 1 (Or.inl rfl) _, a4 2 (Or.inr rfl) _,
        a4 2 (Or.inr rfl) _, a1 true, a2.symm, a3⟩
    obtain ⟨t, ht⟩ := IsMate.exists_mate M (h.inv.hq.start_mem H.pair g1)
    have ht' : t ∉ fourStarts vt (s.fourOne (newPair (vt 0) (vt 3)) z) := fun h' =>
      hQ (mem_of_not_isOpen ho h' ht.symm)
    have e1 : (s.fourTwo (newPair (vt 0) (vt 3)) z).p.start = s.q.start := rfl
    have e2 : (s.fourTwo (newPair (vt 0) (vt 3)) z).q.start = (z, true) := rfl
    have e3 : (s.fourOne (newPair (vt 0) (vt 3)) z).q.start = (z, true) := rfl
    refine ⟨s.q.start, by simp [fourStarts, e1], t, ?_, ht⟩
    simp only [fourStarts, e1, e2, e3, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht' ⊢
    exact ⟨ht'.1, ht'.2.1, ht'.2.2.1, ht'.2.2.2.1, ht'.2.2.2.2.1, ht'.2.2.2.2.2.1, ht.ne.symm,
      ht'.2.2.2.2.2.2.2⟩

section FourClique

variable {y a b x : V}

/-- The setup for the four greatest vertices `y < a < b < x`. -/
theorem exists_fourSetup (hy : y ∈ E.verts) (ha : a ∈ E.verts) (hb : b ∈ E.verts)
    (hx : x ∈ E.verts) (hya : E.rank y < E.rank a) (hab : E.rank a < E.rank b)
    (hbx : E.rank b < E.rank x)
    (htop : ∀ v ∈ E.verts, v ≠ y → v ≠ a → v ≠ b → v ≠ x → E.rank v < E.rank y)
    (aya : E.graph.Adj y a) (ayb : E.graph.Adj y b) (ayx : E.graph.Adj y x)
    (aab : E.graph.Adj a b) (aax : E.graph.Adj a x) (abx : E.graph.Adj b x)
    (hmid : ∀ v ∈ E.verts \ {y, a, b, x}, ¬ E.graph.Adj v a ∧ ¬ E.graph.Adj v b) :
    ∃ l, FourSetup E (E.verts \ {y, a, b, x}) ![y, a, b, x] (kindOf E y x) l ∧
      ∀ c, c ∈ l ↔ ContactOf E (E.verts \ {y, a, b, x}) y x c := by
  have hnew : ∀ r ∈ E.verts, r ∉ E.verts \ {y, a, b, x} → r = y ∨ r = a ∨ r = b ∨ r = x :=
    fun r hr h => by
      by_contra hn
      exact h (by simpa [hr] using hn)
  have hold : ∀ u ∈ E.verts \ {y, a, b, x}, ∀ r ∈ E.verts, r ∉ E.verts \ {y, a, b, x} →
      E.rank u < E.rank r := by
    intro u hu r hr hrW
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    have := htop u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2
    rcases hnew r hr hrW with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨l, H, hmem⟩ := exists_pairSetup (a := y) (b := x) Finset.sdiff_subset hy hx (by simp)
    (by simp) ayx (by omega) hold
  refine ⟨l, ⟨H, ?_, ?_, ?_, ?_, ?_, hmid⟩, hmem⟩
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> simp
  · intro r hr hrW
    rcases hnew r hr hrW with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (simp; omega)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simpa using aya | simpa using ayb | simpa using ayx | simpa using aab | simpa using aax
      | simpa using abx | simpa using aya.symm | simpa using ayb.symm | simpa using ayx.symm
      | simpa using aab.symm | simpa using aax.symm | simpa using abx.symm

theorem situationFour_of {l : List V}
    (H : PairSetup E W₀ (newPair y x) (kindOf E y x) l)
    (hmem : ∀ c, c ∈ l ↔ ContactOf E W₀ y x c) (h1 : ∃ c, ExclusiveTo E W₀ y x c) {z : V}
    (hz : IsLastContact E W₀ y x z) (hze : ExclusiveTo E W₀ x y z) :
    SituationFour (kindOf E y x) l := by
  obtain ⟨l₀, hl⟩ := eq_concat_of_max H.sorted ((hmem z).2 hz.1)
    fun c hc hci => hz.2 c ((hmem c).1 hc) hci
  exact ⟨seenA_kindOf hmem h1, l₀, z, hl, kindOf_eq_true hze⟩

/-- **Lemma `lem:kfour`** (Appending a four-clique).  Let the four greatest vertices
`y < a < b < x` of `E` be pairwise adjacent, and let the order of `D = E - {y, a, b, x}` be
flexible.  Suppose that `a` and `b` have no neighbours in `D`, that some vertex of `D` is adjacent
to `y` and not to `x`, and that the greatest vertex `z` of `D` with a neighbour in `{y, x}` is
adjacent to `x` and not to `y`.  Then the order of `E` is flexible. -/
theorem isFlexible_append_four_clique (hy : y ∈ E.verts) (ha : a ∈ E.verts) (hb : b ∈ E.verts)
    (hx : x ∈ E.verts) (hya : E.rank y < E.rank a) (hab : E.rank a < E.rank b)
    (hbx : E.rank b < E.rank x)
    (htop : ∀ v ∈ E.verts, v ≠ y → v ≠ a → v ≠ b → v ≠ x → E.rank v < E.rank y)
    (aya : E.graph.Adj y a) (ayb : E.graph.Adj y b) (ayx : E.graph.Adj y x)
    (aab : E.graph.Adj a b) (aax : E.graph.Adj a x) (abx : E.graph.Adj b x)
    (hmid : ∀ v ∈ E.verts \ {y, a, b, x}, ¬ E.graph.Adj v a ∧ ¬ E.graph.Adj v b)
    (hD : IsFlexible (E.sub (E.verts \ {y, a, b, x}) Finset.sdiff_subset))
    (h1 : ∃ c, ExclusiveTo E (E.verts \ {y, a, b, x}) y x c) {z : V}
    (hz : IsLastContact E (E.verts \ {y, a, b, x}) y x z)
    (hze : ExclusiveTo E (E.verts \ {y, a, b, x}) x y z) : IsFlexible E := by
  obtain ⟨l, H, hmem⟩ := exists_fourSetup hy ha hb hx hya hab hbx htop aya ayb ayx aab aax abx hmid
  exact isFlexible_of_kfourScheme H (situationFour_of H.pair hmem h1 hz hze)
    (fun _ h => absurd h (Set.notMem_empty _)) (relaxedFlexibleSet_of_isFlexible hD)
    fun _ _ _ _ h => absurd h (Set.notMem_empty _)

end FourClique

end Eppdc.Pair
