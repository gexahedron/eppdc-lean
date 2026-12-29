module

public import Eppdc.Pair.Sweep
public import Eppdc.Pair.Close
public import Mathlib.Data.List.DropRight

/-!
# The schemes of the proof of the lemma on pairs

* `PairScheme`: the schemes that are used in the proof of Lemma `lem:pair`, that is, the rows
  `A₁`–`A₄`, `B₁`–`B₅` and `C₁`–`C₄`.  Every row is a composition of exclusive steps, common steps
  and continuations by the edge `ab`, applied to a partial scheme of the sweep.
* `PairScheme.row`, `PairScheme.isScheme`, `PairScheme.fedOK`: every row gives a scheme, and the
  words that end at contacts have the properties of Lemma `pair:relaxed` (i).
-/

@[expose] public section

namespace Eppdc.Pair

open Eppdc SimpleGraph

universe u

set_option linter.unusedSectionVars false

variable {V : Type u}

/-- The part of a list of contacts up to its last exclusive contact. -/
def trunk (κ : V → Option Bool) (l : List V) : List V := l.rdropWhile fun c => κ c == none

/-- The common contacts after the last exclusive contact of the list. -/
def run (κ : V → Option Bool) (l : List V) : List V := l.rtakeWhile fun c => κ c == none

theorem trunk_append_run (κ : V → Option Bool) (l : List V) : trunk κ l ++ run κ l = l :=
  List.rdropWhile_append_rtakeWhile

theorem run_common {κ : V → Option Bool} {l : List V} : ∀ c ∈ run κ l, κ c = none := fun c hc => by
  simpa using List.mem_rtakeWhile_imp hc

theorem trunk_eq_of_ne_nil {κ : V → Option Bool} {l : List V} (h : trunk κ l ≠ []) :
    ∃ m f j, trunk κ l = m ++ [f] ∧ κ f = some j := by
  have h1 := List.rdropWhile_last_not (fun c => κ c == none) l h
  refine ⟨(trunk κ l).dropLast, (trunk κ l).getLast h, ?_⟩
  cases hf : κ ((trunk κ l).getLast h) with
  | none => exact absurd (by change (κ ((trunk κ l).getLast h) == none) = true; rw [hf]; rfl) h1
  | some j => exact ⟨j, (List.dropLast_append_getLast h).symm, rfl⟩

/-- Common steps along a list of common contacts, each of them at the first waiting word. -/
def State.commons (nv : Bool → V) (s : State V) (r : List V) : State V :=
  r.foldl (fun s c => s.common nv c) s

/-- The partial scheme of the sweep after the greatest exclusive contact of `l₀`, modified by
common steps toward `a` at all later contacts of `l₀` (row `B₅`). -/
def State.reversedRun (nv : Bool → V) (κ : V → Option Bool) (l₀ : List V) : State V :=
  (swept nv κ true (trunk κ l₀)).commons nv (run κ l₀)

/-- The partial scheme of row `C₄` before the contact `h`. -/
def State.doubledRun (nv : Bool → V) (κ : V → Option Bool) (l₀ : List V) : State V :=
  (if (run κ l₀).length % 2 = 0 then (swept nv κ true (trunk κ l₀)).cross nv
    else (swept nv κ true (trunk κ l₀)).swap.cross nv).commons nv (run κ l₀)

/-- The schemes that are used in the proof of Lemma `lem:pair`, for the increasing list `l` of the
contacts with the kinds `κ`. -/
inductive PairScheme (nv : Bool → V) (κ : V → Option Bool) (l : List V) : Scheme V → Prop
  | A₁ {l₀ : List V} {i : V} (hl : l = l₀ ++ [i]) (hi : κ i = some false) :
      PairScheme nv κ l
        (((((swept nv κ false l₀).excl nv i).swap.cross nv).swap.cross nv).swap.finish₁ nv)
  | A₂ {l₀ : List V} {i : V} (hl : l = l₀ ++ [i]) (hi : κ i = some false) :
      PairScheme nv κ l ((((swept nv κ false l₀).excl nv i).swap.cross nv).finish₂ nv)
  | A₃ {l₀ : List V} {i : V} (hl : l = l₀ ++ [i]) (hi : κ i = some false) :
      PairScheme nv κ l
        (((((swept nv κ false l₀).swap.cross nv).excl nv i).cross nv).swap.finish₁ nv)
  | A₄ {l₀ : List V} {i : V} (hl : l = l₀ ++ [i]) (hi : κ i = some false) :
      PairScheme nv κ l ((((swept nv κ false l₀).swap.cross nv).excl nv i).swap.finish₂ nv)
  | B₁ {l₀ : List V} {i : V} (hl : l = l₀ ++ [i]) (hi : κ i = some true) :
      PairScheme nv κ l
        (((((swept nv κ true l₀).swap.excl nv i).cross nv).swap.cross nv).swap.finish₁ nv)
  | B₂ {l₀ : List V} {i : V} (hl : l = l₀ ++ [i]) (hi : κ i = some true) :
      PairScheme nv κ l ((((swept nv κ true l₀).swap.excl nv i).cross nv).finish₂ nv)
  | B₃ {l₀ : List V} {i : V} (hl : l = l₀ ++ [i]) (hi : κ i = some true) :
      PairScheme nv κ l ((((swept nv κ true l₀).cross nv).excl nv i).cross nv |>.finish₁ nv)
  | B₄ {l₀ : List V} {i : V} (hl : l = l₀ ++ [i]) (hi : κ i = some true)
      (hF : (swept nv κ true l₀).q.Clean nv) :
      PairScheme nv κ l
        ((((swept nv κ true l₀).cross nv).excl nv i).swap.cross nv |>.finish₁ nv)
  | B₅ {l₀ : List V} {i : V} (hl : l = l₀ ++ [i]) (hi : κ i = some true) (hr : run κ l₀ ≠ []) :
      PairScheme nv κ l
        ((((State.reversedRun nv κ l₀).swap.excl nv i).cross nv).finish₂ nv)
  | C₁ {l₀ : List V} {h i : V} (hl : l = l₀ ++ [h, i]) (hh : κ h = some true) (hi : κ i = none) :
      PairScheme nv κ l
        ((((swept nv κ true (l₀ ++ [h])).common nv i).swap.cross nv).swap.finish₂ nv)
  | C₂ {l₀ : List V} {h i : V} (hl : l = l₀ ++ [h, i]) (hh : κ h = some true) (hi : κ i = none) :
      PairScheme nv κ l
        (((((swept nv κ true (l₀ ++ [h])).cross nv).common nv i).swap.cross nv).swap.finish₁ nv)
  | C₃ {l₀ : List V} {h i : V} (hl : l = l₀ ++ [h, i]) (hh : κ h = some true) (hi : κ i = none) :
      PairScheme nv κ l
        (((((swept nv κ true (l₀ ++ [h])).swap.cross nv).common nv i).swap.cross nv).finish₁ nv)
  | C₄ {l₀ : List V} {h i : V} (hl : l = l₀ ++ [h, i]) (hh : κ h = some true) (hi : κ i = none) :
      PairScheme nv κ l
        ((((State.doubledRun nv κ l₀).excl nv h).common nv i).finish₂ nv)

variable [DecidableEq V] {E : OGraph V} {W₀ : Finset V} {nv : Bool → V}
  {κ : V → Option Bool} {l P : List V} {c : V} {t : ℕ} {s : State V}

theorem ready_new (H : PairSetup E W₀ nv κ l) (hc : c ∈ l) (i : Bool) :
    Wait.Ready nv ⟨(c, true), [c, nv i], i⟩ :=
  ⟨WaitOK.new_clean H hc i, fun e => by cases (Prod.mk.inj e).2⟩

/-- Common steps along a list of common contacts. -/
theorem Inv.commons (H : PairSetup E W₀ nv κ l) (r : List V) : ∀ (P : List V) (s : State V),
    (∀ u ∈ P, u ∈ l) → (∀ u ∈ r, u ∈ l) → (∀ u ∈ P, ∀ c ∈ r, E.rank u < E.rank c) →
    r.Pairwise (fun u v => E.rank u < E.rank v) → (∀ c ∈ r, κ c = none) →
    Inv E nv κ P t s → s.q.Ready nv →
    Inv E nv κ (r.reverse ++ P) t (s.commons nv r) ∧ (s.commons nv r).q.Ready nv := by
  induction r with
  | nil => intro P s _ _ _ _ _ h hq; exact ⟨h, hq⟩
  | cons c r ih =>
    intro P s hPl hr hP hs hκ h hq
    have hc := hr c List.mem_cons_self
    have hs' := List.pairwise_cons.1 hs
    have e : (c :: r).reverse ++ P = r.reverse ++ c :: P := by simp
    rw [e]
    refine ih (c :: P) (s.common nv c) ?_ (fun u hu => hr u (List.mem_cons_of_mem _ hu)) ?_ hs'.2
      (fun u hu => hκ u (List.mem_cons_of_mem _ hu))
      (h.common H hPl hc (fun u hu => hP u hu c List.mem_cons_self) (hκ c List.mem_cons_self)
        hq.1 hq.2) (ready_new H hc _)
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hc
      · exact hPl u hu
    · intro u hu x hx
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hs'.1 x hx
      · exact hP u hu x (List.mem_cons_of_mem _ hx)

omit [DecidableEq V] in
theorem commons_pos_ne (nv : Bool → V) (r : List V) : ∀ s : State V, s.p.pos = false →
    s.q.pos = true → (s.commons nv r).p.pos = false ∧ (s.commons nv r).q.pos = true := by
  induction r with
  | nil => exact fun _ h h' => ⟨h, h'⟩
  | cons c r ih =>
    intro s h h'
    exact ih (s.common nv c) (by change (!s.q.pos) = _; rw [h']; rfl)
      (by change (!s.p.pos) = _; rw [h]; rfl)

omit [DecidableEq V] in
theorem commons_pos_eq (nv : Bool → V) (r : List V) : ∀ (s : State V) (j : Bool), s.p.pos = j →
    s.q.pos = j → (s.commons nv r).p.pos = (j ^^ decide (r.length % 2 = 1)) ∧
      (s.commons nv r).q.pos = (j ^^ decide (r.length % 2 = 1)) := by
  induction r with
  | nil => intro s j h h'; simpa using ⟨h, h'⟩
  | cons c r ih =>
    intro s j h h'
    have := ih (s.common nv c) (!j) (by change (!s.q.pos) = _; rw [h'])
      (by change (!s.p.pos) = _; rw [h])
    have e : ((!j) ^^ decide (r.length % 2 = 1)) =
        (j ^^ decide ((c :: r).length % 2 = 1)) := by
      rcases Nat.mod_two_eq_zero_or_one r.length with h0 | h0 <;>
        simp [h0, Nat.add_mod]
    rwa [e] at this

theorem seenA_trunk (κ : V → Option Bool) (l : List V) : seenA κ (trunk κ l) = seenA κ l := by
  conv_rhs => rw [← trunk_append_run κ l, seenA_append]
  have : seenA κ (run κ l) = false := by
    rw [seenA, List.any_eq_false]
    intro c hc
    rw [run_common c hc]; decide
  rw [this, Bool.or_false]

/-- After the last exclusive contact of `l₀` both waiting words are ready. -/
theorem trunk_ready (H : PairSetup E W₀ nv κ l) (d : Bool) {l₀ l₁ : List V} (hl : l = l₀ ++ l₁)
    (hs : seenA κ l₀ = true) : (swept nv κ d (trunk κ l₀)).p.Ready nv ∧
      (swept nv κ d (trunk κ l₀)).q.Ready nv := by
  have hne : trunk κ l₀ ≠ [] := fun e => by
    rw [← seenA_trunk, e] at hs; cases hs
  obtain ⟨m, f, j, e, hf⟩ := trunk_eq_of_ne_nil hne
  rw [← seenA_trunk] at hs
  rw [e] at hs ⊢
  exact swept_ready H d (l₁ := run κ l₀ ++ l₁)
    (by rw [hl]; conv_lhs => rw [← trunk_append_run κ l₀, e]
        simp) hf hs

theorem trunk_facts (H : PairSetup E W₀ nv κ l) {l₀ l₁ : List V} (hl : l = l₀ ++ l₁) :
    (∀ u ∈ (trunk κ l₀).reverse, u ∈ l) ∧ (∀ u ∈ run κ l₀, u ∈ l) ∧
      (∀ u ∈ (trunk κ l₀).reverse, ∀ c ∈ run κ l₀, E.rank u < E.rank c) ∧
      (run κ l₀).Pairwise (fun u v => E.rank u < E.rank v) ∧
      (run κ l₀).reverse ++ (trunk κ l₀).reverse = l₀.reverse := by
  have h1 := (List.pairwise_append.1 (hl ▸ H.sorted)).1
  rw [← trunk_append_run κ l₀, List.pairwise_append] at h1
  have h2 : ∀ u, u ∈ trunk κ l₀ ∨ u ∈ run κ l₀ → u ∈ l := fun u hu => by
    rw [hl]
    refine List.mem_append_left _ ?_
    rw [← trunk_append_run κ l₀]
    exact List.mem_append.2 hu
  refine ⟨fun u hu => h2 u (Or.inl (List.mem_reverse.1 hu)), fun u hu => h2 u (Or.inr hu),
    fun u hu c hc => h1.2.2 u (List.mem_reverse.1 hu) c hc, h1.2.1, ?_⟩
  rw [← List.reverse_append, trunk_append_run]

theorem reversedRun_inv (H : PairSetup E W₀ nv κ l) {l₀ l₁ : List V} (hl : l = l₀ ++ l₁)
    (hs : seenA κ l₀ = true) : Inv E nv κ l₀.reverse 0 (State.reversedRun nv κ l₀) ∧
      (State.reversedRun nv κ l₀).q.Ready nv ∧ (State.reversedRun nv κ l₀).p.pos = false ∧
        (State.reversedRun nv κ l₀).q.pos = true := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := trunk_facts H hl
  have hr := trunk_ready H true hl hs
  have hi := swept_inv H true (l₀ := trunk κ l₀) (l₁ := run κ l₀ ++ l₁)
    (by rw [hl]; conv_lhs => rw [← trunk_append_run κ l₀]
        simp)
  have := Inv.commons H (run κ l₀) _ _ f1 f2 f3 f4 run_common hi.inv hr.2
  rw [f5] at this
  exact ⟨this.1, this.2, commons_pos_ne nv _ _ hi.posp hi.posq⟩

theorem doubledRun_inv (H : PairSetup E W₀ nv κ l) {l₀ l₁ : List V} (hl : l = l₀ ++ l₁)
    (hs : seenA κ l₀ = true) : Inv E nv κ l₀.reverse 1 (State.doubledRun nv κ l₀) ∧
      (State.doubledRun nv κ l₀).q.Ready nv ∧ (State.doubledRun nv κ l₀).p.pos = true ∧
        (State.doubledRun nv κ l₀).q.pos = true := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := trunk_facts H hl
  have hr := trunk_ready H true hl hs
  have hi := swept_inv H true (l₀ := trunk κ l₀) (l₁ := run κ l₀ ++ l₁)
    (by rw [hl]; conv_lhs => rw [← trunk_append_run κ l₀]
        simp)
  unfold State.doubledRun
  split_ifs with hpar
  · have := Inv.commons H (run κ l₀) _ _ f1 f2 f3 f4 run_common
      (hi.inv.cross H f1 hr.1.1 hr.1.2) hr.2
    rw [f5] at this
    have h2 := commons_pos_eq nv (run κ l₀) ((swept nv κ true (trunk κ l₀)).cross nv) true
      (by change (!_) = _; rw [hi.posp]; rfl) hi.posq
    rw [show decide ((run κ l₀).length % 2 = 1) = false by simp [hpar]] at h2
    exact ⟨this.1, this.2, h2⟩
  · have := Inv.commons H (run κ l₀) _ _ f1 f2 f3 f4 run_common
      (hi.inv.swap.cross H f1 hr.2.1 hr.2.2) hr.1
    rw [f5] at this
    have h2 := commons_pos_eq nv (run κ l₀) ((swept nv κ true (trunk κ l₀)).swap.cross nv) false
      (by change (!_) = _; rw [State.swap_p, hi.posq]; rfl) hi.posp
    rw [show decide ((run κ l₀).length % 2 = 1) = true by simp; omega] at h2
    exact ⟨this.1, this.2, h2⟩

/-- A scheme that arises from a complete partial scheme by one of the two completions. -/
def IsRow (E : OGraph V) (nv : Bool → V) (κ : V → Option Bool) (l : List V) (W : Scheme V) :
    Prop :=
  (∃ s, W = s.finish₁ nv ∧ Inv E nv κ l.reverse 2 s ∧ s.p.pos = false ∧ s.q.pos = true) ∨
    ∃ s, W = s.finish₂ nv ∧ Inv E nv κ l.reverse 1 s ∧ s.p.pos = false ∧ s.q.pos = false

namespace PairScheme

theorem concat_facts (H : PairSetup E W₀ nv κ l) {l₀ : List V} {i : V} (hl : l = l₀ ++ [i]) :
    (∀ u ∈ l₀.reverse, u ∈ l) ∧ i ∈ l ∧ (∀ u ∈ l₀.reverse, E.rank u < E.rank i) ∧
      i :: l₀.reverse = l.reverse ∧ ∀ u ∈ i :: l₀.reverse, u ∈ l := by
  have h1 := List.pairwise_append.1 (hl ▸ H.sorted)
  refine ⟨fun u hu => ?_, ?_, fun u hu => h1.2.2 u (List.mem_reverse.1 hu) i (by simp), ?_,
    fun u hu => ?_⟩
  · rw [hl]; exact List.mem_append_left _ (List.mem_reverse.1 hu)
  · simp [hl]
  · simp [hl]
  · rw [hl]; simpa [or_comm] using hu

/-- Every row of the tables in the proof of Lemma `lem:pair` arises from a complete partial
scheme. -/
theorem row (H : PairSetup E W₀ nv κ l) (hseen : seenA κ l = true) {W : Scheme V}
    (hW : PairScheme nv κ l W) : IsRow E nv κ l W := by
  have hsub : ∀ {l₀ : List V} {l₁ : List V}, l = l₀ ++ l₁ → (∀ c ∈ l₁, κ c ≠ some false) →
      seenA κ l₀ = true := by
    intro l₀ l₁ hl h1
    rw [hl, seenA_append] at hseen
    have : seenA κ l₁ = false := by
      rw [seenA, List.any_eq_false]
      intro c hc
      simpa using h1 c hc
    simpa [this] using hseen
  cases hW with
  | @A₁ l₀ i hl hi =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := concat_facts H hl
    have h := swept_inv H false hl
    rw [Bool.and_false] at h
    have hq := h.readyq rfl
    have h1 := h.inv.excl H g2 g3 (by rw [h.posp, hi])
    have h2 := (h1.swap.cross H g5 hq.1 hq.2).swap
    have h3 := (h2.cross H g5 (ready_new H g2 _).1 (ready_new H g2 _).2).swap
    rw [g4] at h3
    refine Or.inl ⟨_, rfl, h3, ?_, ?_⟩
    · change (!(swept nv κ false l₀).q.pos) = _; rw [h.posq]; rfl
    · change (!(swept nv κ false l₀).p.pos) = _; rw [h.posp]; rfl
  | @A₂ l₀ i hl hi =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := concat_facts H hl
    have h := swept_inv H false hl
    rw [Bool.and_false] at h
    have hq := h.readyq rfl
    have h1 := h.inv.excl H g2 g3 (by rw [h.posp, hi])
    have h2 := h1.swap.cross H g5 hq.1 hq.2
    rw [g4] at h2
    refine Or.inr ⟨_, rfl, h2, ?_, h.posp⟩
    change (!(swept nv κ false l₀).q.pos) = _; rw [h.posq]; rfl
  | @A₃ l₀ i hl hi =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := concat_facts H hl
    have h := swept_inv H false hl
    rw [Bool.and_false] at h
    have hq := h.readyq rfl
    have h1 := h.inv.swap.cross H g1 hq.1 hq.2
    have hpos : (((swept nv κ false l₀).swap.cross nv).p.pos) = false := by
      change (!(swept nv κ false l₀).q.pos) = _; rw [h.posq]; rfl
    have h2 := h1.excl H g2 g3 (by rw [hpos, hi])
    have h3 := (h2.cross H g5 (ready_new H g2 _).1 (ready_new H g2 _).2).swap
    rw [g4] at h3
    refine Or.inl ⟨_, rfl, h3, h.posp, ?_⟩
    change (!((swept nv κ false l₀).swap.cross nv).p.pos) = _; rw [hpos]; rfl
  | @A₄ l₀ i hl hi =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := concat_facts H hl
    have h := swept_inv H false hl
    rw [Bool.and_false] at h
    have hq := h.readyq rfl
    have h1 := h.inv.swap.cross H g1 hq.1 hq.2
    have hpos : (((swept nv κ false l₀).swap.cross nv).p.pos) = false := by
      change (!(swept nv κ false l₀).q.pos) = _; rw [h.posq]; rfl
    have h2 := (h1.excl H g2 g3 (by rw [hpos, hi])).swap
    rw [g4] at h2
    exact Or.inr ⟨_, rfl, h2, h.posp, hpos⟩
  | @B₁ l₀ i hl hi =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := concat_facts H hl
    have h := swept_inv H true hl
    rw [hsub hl (by simp [hi]), Bool.and_true] at h
    have hp := h.readyp rfl
    have h1 := h.inv.swap.excl H g2 g3 (by rw [State.swap_p, h.posq, hi])
    have h2 := (h1.cross H g5 (ready_new H g2 _).1 (ready_new H g2 _).2).swap
    have h3 := (h2.cross H g5 hp.1 hp.2).swap
    rw [g4] at h3
    refine Or.inl ⟨_, rfl, h3, ?_, ?_⟩
    · change (!(swept nv κ true l₀).q.pos) = _; rw [h.posq]; rfl
    · change (!(swept nv κ true l₀).p.pos) = _; rw [h.posp]; rfl
  | @B₂ l₀ i hl hi =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := concat_facts H hl
    have h := swept_inv H true hl
    have h1 := h.inv.swap.excl H g2 g3 (by rw [State.swap_p, h.posq, hi])
    have h2 := h1.cross H g5 (ready_new H g2 _).1 (ready_new H g2 _).2
    rw [g4] at h2
    refine Or.inr ⟨_, rfl, h2, ?_, h.posp⟩
    change (!(swept nv κ true l₀).q.pos) = _; rw [h.posq]; rfl
  | @B₃ l₀ i hl hi =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := concat_facts H hl
    have h := swept_inv H true hl
    rw [hsub hl (by simp [hi]), Bool.and_true] at h
    have hp := h.readyp rfl
    have h1 := h.inv.cross H g1 hp.1 hp.2
    have hpos : ((swept nv κ true l₀).cross nv).p.pos = true := by
      change (!(swept nv κ true l₀).p.pos) = _; rw [h.posp]; rfl
    have h2 := h1.excl H g2 g3 (by rw [hpos, hi])
    have h3 := h2.cross H g5 (ready_new H g2 _).1 (ready_new H g2 _).2
    rw [g4] at h3
    refine Or.inl ⟨_, rfl, h3, ?_, h.posq⟩
    change (!((swept nv κ true l₀).cross nv).p.pos) = _; rw [hpos]; rfl
  | @B₄ l₀ i hl hi hF =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := concat_facts H hl
    have h := swept_inv H true hl
    rw [hsub hl (by simp [hi]), Bool.and_true] at h
    have hp := h.readyp rfl
    have h1 := h.inv.cross H g1 hp.1 hp.2
    have hpos : ((swept nv κ true l₀).cross nv).p.pos = true := by
      change (!(swept nv κ true l₀).p.pos) = _; rw [h.posp]; rfl
    have h2 := h1.excl H g2 g3 (by rw [hpos, hi])
    have h3 := h2.swap.cross H g5 hF (h.inv.hq.start_ne H h.posq)
    rw [g4] at h3
    refine Or.inl ⟨_, rfl, h3, ?_, hpos⟩
    change (!(swept nv κ true l₀).q.pos) = _; rw [h.posq]; rfl
  | @B₅ l₀ i hl hi hr =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := concat_facts H hl
    obtain ⟨h1, h2, h3, h4⟩ := reversedRun_inv H hl (hsub hl (by simp [hi]))
    have h5 := h1.swap.excl H g2 g3 (by rw [State.swap_p, h4, hi])
    have h6 := h5.cross H g5 (ready_new H g2 _).1 (ready_new H g2 _).2
    rw [g4] at h6
    refine Or.inr ⟨_, rfl, h6, ?_, h3⟩
    change (!(State.reversedRun nv κ l₀).q.pos) = _; rw [h4]; rfl
  | @C₁ l₀ h i hl hh hi =>
    have hl' : l = (l₀ ++ [h]) ++ [i] := by rw [hl]; simp
    obtain ⟨g1, g2, g3, g4, g5⟩ := concat_facts H hl'
    have hs := swept_inv H true hl'
    have hr := swept_ready H true hl' hh (hsub hl' (by simp [hi]))
    have h1 := hs.inv.common H g1 g2 g3 hi hr.2.1 hr.2.2
    have h2 := (h1.swap.cross H g5 (ready_new H g2 _).1 (ready_new H g2 _).2).swap
    rw [g4] at h2
    refine Or.inr ⟨_, rfl, h2, ?_, ?_⟩
    · change (!(swept nv κ true (l₀ ++ [h])).q.pos) = _; rw [hs.posq]; rfl
    · change (!!(swept nv κ true (l₀ ++ [h])).p.pos) = _; rw [hs.posp]; rfl
  | @C₂ l₀ h i hl hh hi =>
    have hl' : l = (l₀ ++ [h]) ++ [i] := by rw [hl]; simp
    obtain ⟨g1, g2, g3, g4, g5⟩ := concat_facts H hl'
    have hs := swept_inv H true hl'
    have hr := swept_ready H true hl' hh (hsub hl' (by simp [hi]))
    have h1 := hs.inv.cross H g1 hr.1.1 hr.1.2
    have h2 := h1.common H g1 g2 g3 hi hr.2.1 hr.2.2
    have h3 := (h2.swap.cross H g5 (ready_new H g2 _).1 (ready_new H g2 _).2).swap
    rw [g4] at h3
    refine Or.inl ⟨_, rfl, h3, ?_, ?_⟩
    · change (!(swept nv κ true (l₀ ++ [h])).q.pos) = _; rw [hs.posq]; rfl
    · change (!!!(swept nv κ true (l₀ ++ [h])).p.pos) = _; rw [hs.posp]; rfl
  | @C₃ l₀ h i hl hh hi =>
    have hl' : l = (l₀ ++ [h]) ++ [i] := by rw [hl]; simp
    obtain ⟨g1, g2, g3, g4, g5⟩ := concat_facts H hl'
    have hs := swept_inv H true hl'
    have hr := swept_ready H true hl' hh (hsub hl' (by simp [hi]))
    have h1 := hs.inv.swap.cross H g1 hr.2.1 hr.2.2
    have h2 := h1.common H g1 g2 g3 hi hr.1.1 hr.1.2
    have h3 := h2.swap.cross H g5 (ready_new H g2 _).1 (ready_new H g2 _).2
    rw [g4] at h3
    refine Or.inl ⟨_, rfl, h3, ?_, ?_⟩
    · change (!!!(swept nv κ true (l₀ ++ [h])).q.pos) = _; rw [hs.posq]; rfl
    · change (!(swept nv κ true (l₀ ++ [h])).p.pos) = _; rw [hs.posp]; rfl
  | @C₄ l₀ h i hl hh hi =>
    have hl' : l = (l₀ ++ [h]) ++ [i] := by rw [hl]; simp
    obtain ⟨g1, g2, g3, g4, g5⟩ := concat_facts H hl'
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at g1 g3 g4
    have hhl : h ∈ l := g1 h (by simp)
    have hh3 : ∀ u ∈ l₀.reverse, E.rank u < E.rank h := fun u hu =>
      (List.pairwise_append.1 (hl ▸ H.sorted)).2.2 u (List.mem_reverse.1 hu) h (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := doubledRun_inv H hl (hsub hl (by simp [hi, hh]))
    have h5 := h1.excl H hhl hh3 (by rw [h3, hh])
    have h6 := h5.common H g1 g2 g3 hi h2.1 h2.2
    rw [g4] at h6
    refine Or.inr ⟨_, rfl, h6, ?_, ?_⟩
    · change (!(State.doubledRun nv κ l₀).q.pos) = _; rw [h4]; rfl
    · change (!(State.doubledRun nv κ l₀).p.pos) = _; rw [h3]; rfl

end PairScheme

/-- Every row is a scheme. -/
theorem IsRow.isScheme (H : PairSetup E W₀ nv κ l) (h2 : OnlyTwo E W₀ nv) {W : Scheme V}
    (h : IsRow E nv κ l W) : IsScheme E W₀ W := by
  rcases h with ⟨s, rfl, h, hp, hq⟩ | ⟨s, rfl, h, hp, hq⟩
  · exact h.isScheme_finish₁ H h2 l.reverse_perm hp hq
  · exact h.isScheme_finish₂ H h2 l.reverse_perm hp hq

theorem FedOK.of_reverse {f : Fed V} (h : FedOK E nv l.reverse f) : FedOK E nv l f := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [List.mem_reverse] at h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

theorem IsRow.fedOK {W : Scheme V} (h : IsRow E nv κ l W) : ∀ f ∈ W.fed, FedOK E nv l f := by
  rcases h with ⟨s, rfl, h, _, _⟩ | ⟨s, rfl, h, _, _⟩ <;>
    exact fun f hf => (h.hfed f hf).of_reverse

end Eppdc.Pair
