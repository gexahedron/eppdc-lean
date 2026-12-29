module

public import Eppdc.Pair.Finish

/-!
# The sweep

* `sweep`: the contacts are processed in increasing order by the rules of the paper.
* `Ready`: a clean waiting word whose start is not `a⁻`.
* `SweepInv`: the statements about the waiting words that the proof of Lemma `pair:sweep` carries
  along.
* `SweepInv.sweep`: Lemma `pair:sweep` (ii), and `sweep_ready`: Lemma `pair:sweep` (i).
-/

@[expose] public section

namespace Eppdc.Pair

open Eppdc SimpleGraph

universe u

variable {V : Type u}

/-- The kind of the first exclusive contact of the list `l`; `d` if there is none. -/
def nextKind (κ : V → Option Bool) (d : Bool) (l : List V) : Bool := (l.findSome? κ).getD d

/-- Apply an operation to the word waiting at `a` (`j = false`) or at `b` (`j = true`), for a state
whose first word waits at `a` and whose second word waits at `b`. -/
def State.onSide (j : Bool) (f : State V → State V) (s : State V) : State V :=
  if j then (f s.swap).swap else f s

/-- The sweep.  The argument `seen` tells whether a contact exclusive to `a` has been processed,
and `d` is the kind of the first exclusive contact after the list. An exclusive contact is
processed by an exclusive step. A common contact is processed by a common step toward `a` if no
contact exclusive to `a` has been processed, and otherwise toward the vertex to which the next
exclusive contact is exclusive. -/
def sweep (nv : Bool → V) (κ : V → Option Bool) (d : Bool) : Bool → State V → List V → State V
  | _, s, [] => s
  | seen, s, c :: l =>
    match κ c with
    | some j => sweep nv κ d (seen || !j) (s.onSide j (State.excl nv c)) l
    | none => sweep nv κ d seen (s.onSide (seen && nextKind κ d l) (State.common nv c)) l

/-- Some contact of the list is exclusive to `a`. -/
def seenA (κ : V → Option Bool) (l : List V) : Bool := l.any fun c => κ c == some false

@[simp] theorem nextKind_nil (κ : V → Option Bool) (d : Bool) : nextKind κ d [] = d := rfl

theorem nextKind_cons_some {κ : V → Option Bool} {c : V} {j : Bool} (h : κ c = some j) (d : Bool)
    (l : List V) : nextKind κ d (c :: l) = j := by simp [nextKind, h]

theorem nextKind_cons_none {κ : V → Option Bool} {c : V} (h : κ c = none) (d : Bool)
    (l : List V) : nextKind κ d (c :: l) = nextKind κ d l := by simp [nextKind, h]

theorem nextKind_append (κ : V → Option Bool) (d : Bool) (l₁ l₂ : List V) :
    nextKind κ d (l₁ ++ l₂) = nextKind κ (nextKind κ d l₂) l₁ := by
  induction l₁ with
  | nil => simp
  | cons c l₁ ih =>
    cases h : κ c with
    | none => rw [List.cons_append, nextKind_cons_none h, nextKind_cons_none h, ih]
    | some j => rw [List.cons_append, nextKind_cons_some h, nextKind_cons_some h]

theorem nextKind_of_common {κ : V → Option Bool} (d : Bool) {l : List V}
    (h : ∀ c ∈ l, κ c = none) : nextKind κ d l = d := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [nextKind_cons_none (h c List.mem_cons_self), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem sweep_cons_some {κ : V → Option Bool} {c : V} {j : Bool} (h : κ c = some j)
    (nv : Bool → V) (d seen : Bool) (s : State V) (l : List V) :
    sweep nv κ d seen s (c :: l) =
      sweep nv κ d (seen || !j) (s.onSide j (State.excl nv c)) l := by
  rw [sweep, h]

theorem sweep_cons_none {κ : V → Option Bool} {c : V} (h : κ c = none)
    (nv : Bool → V) (d seen : Bool) (s : State V) (l : List V) :
    sweep nv κ d seen s (c :: l) =
      sweep nv κ d seen (s.onSide (seen && nextKind κ d l) (State.common nv c)) l := by
  rw [sweep, h]

theorem seenA_cons (κ : V → Option Bool) (c : V) (l : List V) :
    seenA κ (c :: l) = ((κ c == some false) || seenA κ l) := rfl

theorem seenA_append (κ : V → Option Bool) (l₁ l₂ : List V) :
    seenA κ (l₁ ++ l₂) = (seenA κ l₁ || seenA κ l₂) := List.any_append

/-- The sweep of a concatenation. -/
theorem sweep_append (nv : Bool → V) (κ : V → Option Bool) (d seen : Bool) (s : State V)
    (l₁ l₂ : List V) : sweep nv κ d seen s (l₁ ++ l₂) =
      sweep nv κ d (seen || seenA κ l₁) (sweep nv κ (nextKind κ d l₂) seen s l₁) l₂ := by
  induction l₁ generalizing seen s with
  | nil => simp [sweep, seenA]
  | cons c l₁ ih =>
    cases h : κ c with
    | none =>
      rw [List.cons_append, sweep_cons_none h, sweep_cons_none h, ih, nextKind_append, seenA_cons, h]
      rfl
    | some j =>
      rw [List.cons_append, sweep_cons_some h, sweep_cons_some h, ih, seenA_cons, h]
      cases j <;> simp

/-- Words that end at contacts are never changed again. -/
theorem fed_subset_sweep (nv : Bool → V) (κ : V → Option Bool) (d seen : Bool) (s : State V)
    (l : List V) : s.fed ⊆ (sweep nv κ d seen s l).fed := by
  induction l generalizing seen s with
  | nil => exact fun _ h => h
  | cons c l ih =>
    cases h : κ c with
    | none =>
      rw [sweep_cons_none h]
      refine List.Subset.trans ?_ (ih _ _)
      cases (seen && nextKind κ d l) <;> exact List.subset_cons_self _ _
    | some j =>
      rw [sweep_cons_some h]
      refine List.Subset.trans ?_ (ih _ _)
      cases j <;> exact List.subset_cons_self _ _

/-- A clean waiting word whose start is not `a⁻`. -/
def Wait.Ready (nv : Bool → V) (w : Wait V) : Prop := w.Clean nv ∧ w.start ≠ (nv false, false)

variable [DecidableEq V] {E : OGraph V} {W₀ : Finset V} {nv : Bool → V}
  {κ : V → Option Bool} {l P : List V} {c : V} {t : ℕ} {s : State V} {D j : Bool}

/-- A state of the sweep: one word waits at `a` and one at `b`, and the word that does not wait at
the vertex given by `D` is ready. -/
structure SweepInv (E : OGraph V) (nv : Bool → V) (κ : V → Option Bool) (P : List V) (D : Bool)
    (s : State V) : Prop where
  inv : Inv E nv κ P 0 s
  posp : s.p.pos = false
  posq : s.q.pos = true
  readyp : D = true → s.p.Ready nv
  readyq : D = false → s.q.Ready nv

namespace SweepInv

theorem init (H : PairSetup E W₀ nv κ l) : SweepInv E nv κ [] false (State.init nv) where
  inv := Inv.init E nv κ
  posp := rfl
  posq := rfl
  readyp h := by cases h
  readyq _ := by
    refine ⟨?_, fun e => ?_⟩
    · simp only [Wait.Clean, State.init, List.mem_singleton]
      exact fun e => absurd (H.nv_inj e) (by decide)
    · exact absurd (H.nv_inj (Prod.mk.inj e).1) (by decide)

/-- The exclusive step in the sweep. -/
theorem excl (H : PairSetup E W₀ nv κ l) (h : SweepInv E nv κ P D s) (hc : c ∈ l)
    (hP : ∀ u ∈ P, E.rank u < E.rank c) (hκ : κ c = some j) (hj : j = false → D = false) :
    SweepInv E nv κ (c :: P) false (s.onSide j (State.excl nv c)) ∧
      (j = D → (s.onSide j (State.excl nv c)).p.Ready nv ∧
        (s.onSide j (State.excl nv c)).q.Ready nv) := by
  have hnew : ∀ i, Wait.Ready nv ⟨(c, true), [c, nv i], i⟩ := fun i =>
    ⟨WaitOK.new_clean H hc i, fun e => by cases (Prod.mk.inj e).2⟩
  cases j with
  | false =>
    have hD := hj rfl
    have hi := h.inv.excl H hc hP (by rw [h.posp, hκ])
    have hr : (s.excl nv c).p.Ready nv ∧ (s.excl nv c).q.Ready nv := ⟨hnew _, h.readyq hD⟩
    exact ⟨⟨hi, h.posp, h.posq, fun _ => hr.1, fun _ => hr.2⟩, fun _ => hr⟩
  | true =>
    have hi := (h.inv.swap.excl H hc hP (by rw [State.swap_p, h.posq, hκ])).swap
    have hq : (s.onSide true (State.excl nv c)).q.Ready nv := hnew _
    exact ⟨⟨hi, h.posp, h.posq, fun e => (by cases e), fun _ => hq⟩, fun e => ⟨h.readyp e.symm, hq⟩⟩

/-- The common step in the sweep. -/
theorem common (H : PairSetup E W₀ nv κ l) (hPl : ∀ u ∈ P, u ∈ l) (h : SweepInv E nv κ P D s)
    (hc : c ∈ l) (hP : ∀ u ∈ P, E.rank u < E.rank c) (hκ : κ c = none) :
    SweepInv E nv κ (c :: P) D (s.onSide D (State.common nv c)) := by
  have hnew : ∀ i, Wait.Ready nv ⟨(c, true), [c, nv i], i⟩ := fun i =>
    ⟨WaitOK.new_clean H hc i, fun e => by cases (Prod.mk.inj e).2⟩
  cases D with
  | false =>
    have hr := h.readyq rfl
    refine ⟨h.inv.common H hPl hc hP hκ hr.1 hr.2, ?_, ?_, fun e => (by cases e), fun _ => hnew _⟩
    · change (!s.q.pos) = false; rw [h.posq]; rfl
    · change (!s.p.pos) = true; rw [h.posp]; rfl
  | true =>
    have hr := h.readyp rfl
    refine ⟨(h.inv.swap.common H hPl hc hP hκ hr.1 hr.2).swap, ?_, ?_, fun _ => hnew _,
      fun e => (by cases e)⟩
    · change (!s.q.pos) = false; rw [h.posq]; rfl
    · change (!s.p.pos) = true; rw [h.posp]; rfl

/-- **Lemma `pair:sweep` (ii)** in the form of an invariant: the sweep can be performed, one word
waits at each of `a` and `b`, and the word that does not wait at the vertex toward which the next
step goes is clean and does not have the start `a⁻`. -/
theorem sweep (H : PairSetup E W₀ nv κ l) (d : Bool) (l' : List V) :
    ∀ (P : List V) (seen : Bool) (s : State V), (∀ u ∈ P, u ∈ l) → (∀ u ∈ l', u ∈ l) →
      (∀ u ∈ P, ∀ c ∈ l', E.rank u < E.rank c) → l'.Pairwise (fun u v => E.rank u < E.rank v) →
      SweepInv E nv κ P (seen && nextKind κ d l') s →
      SweepInv E nv κ (l'.reverse ++ P) ((seen || seenA κ l') && d) (sweep nv κ d seen s l') := by
  induction l' with
  | nil => intro P seen s _ _ _ _ h; simpa [Pair.sweep, seenA] using h
  | cons c l' ih =>
    intro P seen s hPl hl' hP hs h
    have hc := hl' c List.mem_cons_self
    have hP' : ∀ u ∈ P, E.rank u < E.rank c := fun u hu => hP u hu c List.mem_cons_self
    have hs' := List.pairwise_cons.1 hs
    have hPl2 : ∀ u ∈ c :: P, u ∈ l := fun u hu => by
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hc
      · exact hPl u hu
    have hP2 : ∀ u ∈ c :: P, ∀ x ∈ l', E.rank u < E.rank x := fun u hu x hx => by
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hs'.1 x hx
      · exact hP u hu x (List.mem_cons_of_mem _ hx)
    have e : (c :: l').reverse ++ P = l'.reverse ++ c :: P := by simp
    rw [e]
    cases hκ : κ c with
    | none =>
      rw [sweep_cons_none hκ, seenA_cons, hκ]
      rw [nextKind_cons_none hκ] at h
      exact ih _ _ _ hPl2 (fun u hu => hl' u (List.mem_cons_of_mem _ hu)) hP2 hs'.2
        (h.common H hPl hc hP' hκ)
    | some j =>
      rw [sweep_cons_some hκ, seenA_cons, hκ]
      rw [nextKind_cons_some hκ] at h
      have h1 := h.excl H hc hP' hκ (by rintro rfl; simp)
      have h2 := ih (c :: P) (seen || !j) (s.onSide j (State.excl nv c)) hPl2
        (fun u hu => hl' u (List.mem_cons_of_mem _ hu)) hP2 hs'.2 (by
          refine ⟨h1.1.inv, h1.1.posp, h1.1.posq, fun e => (h1.2 ?_).1, fun _ => h1.1.readyq rfl⟩
          cases seen <;> cases j <;> simp_all)
      have e2 : (seen || !j || seenA κ l') = (seen || (some j == some false || seenA κ l')) := by
        cases seen <;> cases j <;> simp
      rwa [e2] at h2

end SweepInv

/-- The state of the sweep after the contacts of `l₀`. -/
def swept (nv : Bool → V) (κ : V → Option Bool) (d : Bool) (l₀ : List V) : State V :=
  sweep nv κ d false (State.init nv) l₀

/-- The sweep over an initial part of the list of contacts. -/
theorem swept_inv (H : PairSetup E W₀ nv κ l) (d : Bool) {l₀ l₁ : List V} (hl : l = l₀ ++ l₁) :
    SweepInv E nv κ l₀.reverse (seenA κ l₀ && d) (swept nv κ d l₀) := by
  have := SweepInv.sweep H d l₀ [] false (State.init nv) (by simp)
    (fun u hu => hl ▸ List.mem_append_left _ hu) (by simp)
    (List.pairwise_append.1 (hl ▸ H.sorted)).1 (by simpa using SweepInv.init H)
  simpa [swept] using this

/-- **Lemma `pair:sweep` (i)**: after an exclusive contact that is not smaller than the first
contact exclusive to `a`, both waiting words are clean and none of them has the start `a⁻`. -/
theorem swept_ready (H : PairSetup E W₀ nv κ l) (d : Bool) {m l₁ : List V} {f : V} {j : Bool}
    (hl : l = (m ++ [f]) ++ l₁) (hf : κ f = some j) (hseen : seenA κ (m ++ [f]) = true) :
    (swept nv κ d (m ++ [f])).p.Ready nv ∧ (swept nv κ d (m ++ [f])).q.Ready nv := by
  have hl' : l = m ++ (f :: l₁) := by rw [hl]; simp
  have h := swept_inv H j hl'
  have hfl : f ∈ l := by rw [hl']; simp
  have e : swept nv κ d (m ++ [f]) = (swept nv κ j m).onSide j (State.excl nv f) := by
    rw [swept, sweep_append, nextKind_cons_some hf, sweep_cons_some hf]
    rfl
  rw [e]
  refine (h.excl H hfl (fun u hu => ?_) hf (by rintro rfl; simp)).2 ?_
  · exact (List.pairwise_append.1 (hl' ▸ H.sorted)).2.2 u (List.mem_reverse.1 hu) f
      List.mem_cons_self
  · rw [seenA_append, seenA_cons, hf] at hseen
    cases j <;> simp_all [seenA]

end Eppdc.Pair
