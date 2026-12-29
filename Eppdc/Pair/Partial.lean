module

public import Eppdc.Pair.Scheme

/-!
# Partial schemes and steps

Section `s:pair` of the paper, subsection *The sweep*.

The two vertices `a < b` of `R` that have old neighbours are `nv false` and `nv true`; the kind
of a contact is `some false` (exclusive to `a`), `some true` (exclusive to `b`) or `none` (common).

* `PairSetup`: the common hypotheses of Lemma `lem:pair` and Lemma `lem:kfour` about the two
  vertices, the contacts in increasing order, and their kinds.
* `State`: two waiting words and the words that end at contacts.
* `State.excl`, `State.common`, `State.cross`: the exclusive step, the common step, and the
  continuation of a waiting word by the edge `ab`.  All schemes of the section are compositions of
  these three operations.
* `Inv`: the state is a partial scheme (Definition `pair:partial`) in which `ab` is used `t` times.
* `Inv.excl`, `Inv.common`, `Inv.cross`: Lemma `pair:steps`.
-/

@[expose] public section

namespace Eppdc.Pair

open Eppdc SimpleGraph

universe u

variable {V : Type u}

/-- The two new vertices with old neighbours, `a = nv false < b = nv true`, the old vertices `W₀`,
the increasing list `l` of the contacts and their kinds `κ`. -/
structure PairSetup (E : OGraph V) (W₀ : Finset V) (nv : Bool → V) (κ : V → Option Bool)
    (l : List V) : Prop where
  sub : W₀ ⊆ E.verts
  new_mem : ∀ j, nv j ∈ E.verts
  new_notMem : ∀ j, nv j ∉ W₀
  new_lt : E.rank (nv false) < E.rank (nv true)
  new_adj : E.graph.Adj (nv false) (nv true)
  old_lt : ∀ u ∈ W₀, ∀ r ∈ E.verts, r ∉ W₀ → E.rank u < E.rank r
  sorted : l.Pairwise fun u v => E.rank u < E.rank v
  mem_l : ∀ c, c ∈ l ↔ c ∈ W₀ ∧ ∃ j, E.graph.Adj c (nv j)
  kind : ∀ c ∈ l, ∀ j, E.graph.Adj c (nv j) ↔ κ c ≠ some (!j)

/-- A waiting word with its start and the new vertex at which it waits. -/
@[ext] structure Wait (V : Type u) where
  /-- the start -/
  start : Start V
  /-- the word -/
  word : List V
  /-- the vertex at which the word waits: `false` for `a`, `true` for `b` -/
  pos : Bool

/-- A waiting word is clean if it contains only one of the vertices `a`, `b`. -/
def Wait.Clean (nv : Bool → V) (w : Wait V) : Prop := nv (!w.pos) ∉ w.word

/-- Two waiting words and the words that end at contacts. -/
@[ext] structure State (V : Type u) where
  /-- the first waiting word -/
  p : Wait V
  /-- the second waiting word -/
  q : Wait V
  /-- the words that end at contacts -/
  fed : List (Fed V)

namespace State

/-- The initial partial scheme. -/
def init (nv : Bool → V) : State V :=
  ⟨⟨(nv false, false), [nv false], false⟩, ⟨(nv true, false), [nv true], true⟩, []⟩

/-- Exchange the names of the two waiting words. -/
def swap (s : State V) : State V := ⟨s.q, s.p, s.fed⟩

/-- The exclusive step at the contact `c`: the first waiting word is continued by `c`. -/
def excl (nv : Bool → V) (c : V) (s : State V) : State V :=
  ⟨⟨(c, true), [c, nv s.p.pos], s.p.pos⟩, s.q, ⟨c, s.p.start, s.p.word ++ [c]⟩ :: s.fed⟩

/-- The common step at the contact `c`: the first waiting word is continued by `c`, the second one
by `c` and the new vertex at which it was not waiting. -/
def common (nv : Bool → V) (c : V) (s : State V) : State V :=
  ⟨⟨s.q.start, s.q.word ++ [c, nv !s.q.pos], !s.q.pos⟩, ⟨(c, true), [c, nv !s.p.pos], !s.p.pos⟩,
    ⟨c, s.p.start, s.p.word ++ [c]⟩ :: s.fed⟩

/-- The first waiting word is continued by the edge `ab`. -/
def cross (nv : Bool → V) (s : State V) : State V :=
  ⟨⟨s.p.start, s.p.word ++ [nv !s.p.pos], !s.p.pos⟩, s.q, s.fed⟩

@[simp] theorem swap_p (s : State V) : s.swap.p = s.q := rfl
@[simp] theorem swap_q (s : State V) : s.swap.q = s.p := rfl
@[simp] theorem swap_fed (s : State V) : s.swap.fed = s.fed := rfl
@[simp] theorem swap_swap (s : State V) : s.swap.swap = s := rfl

end State

/-- The number of uses of `uv` that the contact `c` requires. -/
def contactEdges [DecidableEq V] (nv : Bool → V) (κ : V → Option Bool) (u v c : V) : ℕ :=
  (if κ c = some true then 0 else 2 * edgeInd c (nv false) u v) +
    (if κ c = some false then 0 else 2 * edgeInd c (nv true) u v)

/-- The properties of a waiting word in a partial scheme that has processed the contacts `P`. -/
structure WaitOK (E : OGraph V) (nv : Bool → V) (P : List V) (w : Wait V) : Prop where
  arm : IsArm E w.start w.word
  last : w.word.getLast? = some (nv w.pos)
  old : ∀ u ∈ w.word, (∃ j, u = nv j) ∨ u ∈ P
  start : (∃ j, w.start = (nv j, false)) ∨ ∃ d ∈ P, w.start = (d, true)

/-- The properties of a word that ends at a contact in a partial scheme that has processed the
contacts `P`. -/
structure FedOK (E : OGraph V) (nv : Bool → V) (P : List V) (f : Fed V) : Prop where
  arm : IsArm E f.start f.word
  last : f.word.getLast? = some f.target
  mem : f.target ∈ P
  old : ∀ u ∈ f.word, (∃ j, u = nv j) ∨ u = f.target ∨ (u ∈ P ∧ E.rank u < E.rank f.target)
  start : (∃ j, f.start = (nv j, false)) ∨
    ∃ d ∈ P, E.rank d < E.rank f.target ∧ f.start = (d, true)

/-- The state `s` is a partial scheme that has processed the contacts `P` and that uses the edge
`ab` exactly `t` times (Definition `pair:partial`). -/
structure Inv [DecidableEq V] (E : OGraph V) (nv : Bool → V) (κ : V → Option Bool)
    (P : List V) (t : ℕ) (s : State V) : Prop where
  hp : WaitOK E nv P s.p
  hq : WaitOK E nv P s.q
  hfed : ∀ f ∈ s.fed, FedOK E nv P f
  targets : (s.fed.map Fed.target).Perm P
  starts : (s.p.start :: s.q.start :: s.fed.map Fed.start).Perm
    ((nv false, false) :: (nv true, false) :: P.map fun c => (c, true))
  edges : ∀ u v, edgeCount u v s.p.word + edgeCount u v s.q.word +
    (s.fed.map fun f => edgeCount u v f.word).sum =
      (P.map (contactEdges nv κ u v)).sum + t * edgeInd (nv false) (nv true) u v

variable {E : OGraph V} {W₀ : Finset V} {nv : Bool → V} {κ : V → Option Bool} {l P : List V}
  {w : Wait V} {c : V} {t : ℕ} {s : State V}

namespace PairSetup

theorem rank_new (H : PairSetup E W₀ nv κ l) {c : V} (hc : c ∈ l) (j : Bool) :
    E.rank c < E.rank (nv j) :=
  H.old_lt c ((H.mem_l c).1 hc).1 _ (H.new_mem j) (H.new_notMem j)

theorem ne_new (H : PairSetup E W₀ nv κ l) {c : V} (hc : c ∈ l) (j : Bool) : c ≠ nv j :=
  fun e => H.new_notMem j (e ▸ ((H.mem_l c).1 hc).1)

theorem nv_inj (H : PairSetup E W₀ nv κ l) {i j : Bool} (h : nv i = nv j) : i = j := by
  have := H.new_lt
  cases i <;> cases j <;> first | rfl | (rw [h] at this; exact absurd this (lt_irrefl _))

theorem adj_new (H : PairSetup E W₀ nv κ l) (j : Bool) : E.graph.Adj (nv j) (nv !j) := by
  cases j
  · exact H.new_adj
  · exact H.new_adj.symm

theorem nodup (H : PairSetup E W₀ nv κ l) : l.Nodup :=
  H.sorted.imp fun h e => by rw [e] at h; exact lt_irrefl _ h

end PairSetup

namespace WaitOK

theorem mono (h : WaitOK E nv P w) (c : V) : WaitOK E nv (c :: P) w where
  arm := h.arm
  last := h.last
  old u hu := (h.old u hu).imp_right fun h => List.mem_cons_of_mem _ h
  start := h.start.imp_right fun ⟨d, hd, e⟩ => ⟨d, List.mem_cons_of_mem _ hd, e⟩

/-- A word that waits at `b` does not have the start `a⁻`. -/
theorem start_ne (H : PairSetup E W₀ nv κ l) (h : WaitOK E nv P w) (hp : w.pos = true) :
    w.start ≠ (nv false, false) := by
  intro e
  have hl := List.mem_of_getLast? h.last
  rw [hp, h.arm.eq_cons, List.mem_cons, e] at hl
  have := H.new_lt
  rcases hl with hl | hl
  · exact absurd (H.nv_inj hl) (by decide)
  · have := h.arm.sign _ hl
    rw [e, signOK_false] at this
    omega

theorem sign_old (H : PairSetup E W₀ nv κ l) (h : WaitOK E nv P w) (hc : c ∈ l)
    (hP : ∀ u ∈ P, E.rank u < E.rank c) : SignOK E w.start c := by
  rcases h.start with ⟨j, e⟩ | ⟨d, hd, e⟩
  · rw [e, signOK_false]; exact H.rank_new hc j
  · rw [e, signOK_true]; exact hP d hd

theorem sign_new (H : PairSetup E W₀ nv κ l) (hPl : ∀ u ∈ P, u ∈ l) (h : WaitOK E nv P w)
    (hcl : w.Clean nv) (hs : w.start ≠ (nv false, false)) : SignOK E w.start (nv !w.pos) := by
  rcases h.start with ⟨j, e⟩ | ⟨d, hd, e⟩
  · rw [e, signOK_false]
    cases j with
    | false => exact absurd e hs
    | true =>
      cases hp : w.pos with
      | true => exact H.new_lt
      | false =>
        refine absurd ?_ hcl
        rw [hp, h.arm.eq_cons, e]
        exact List.mem_cons_self
  · rw [e, signOK_true]; exact H.rank_new (hPl d hd) _

theorem notMem_old (H : PairSetup E W₀ nv κ l) (h : WaitOK E nv P w) (hc : c ∈ l)
    (hP : ∀ u ∈ P, E.rank u < E.rank c) : c ∉ w.word := fun hm => by
  rcases h.old c hm with ⟨j, e⟩ | hm
  · exact H.ne_new hc j e
  · exact lt_irrefl _ (hP c hm)

/-- A waiting word continued by a new greatest contact. -/
theorem feed (H : PairSetup E W₀ nv κ l) (h : WaitOK E nv P w) (hc : c ∈ l)
    (hP : ∀ u ∈ P, E.rank u < E.rank c) (hadj : E.graph.Adj c (nv w.pos)) :
    FedOK E nv (c :: P) ⟨c, w.start, w.word ++ [c]⟩ where
  arm := h.arm.append h.last (by simpa using hadj.symm) (by simp)
    (by simpa using h.notMem_old H hc hP) (by simpa using h.sign_old H hc hP)
  last := by simp
  mem := by simp
  old u hu := by
    rcases List.mem_append.1 hu with hu | hu
    · exact (h.old u hu).imp_right fun h => Or.inr ⟨List.mem_cons_of_mem _ h, hP u h⟩
    · exact Or.inr (Or.inl (by simpa using hu))
  start := h.start.imp_right fun ⟨d, hd, e⟩ => ⟨d, List.mem_cons_of_mem _ hd, hP d hd, e⟩

/-- A clean waiting word continued by the edge `ab`. -/
theorem cross (H : PairSetup E W₀ nv κ l) (hPl : ∀ u ∈ P, u ∈ l) (h : WaitOK E nv P w)
    (hcl : w.Clean nv) (hs : w.start ≠ (nv false, false)) :
    WaitOK E nv P ⟨w.start, w.word ++ [nv !w.pos], !w.pos⟩ where
  arm := h.arm.append h.last (by simpa using H.adj_new w.pos) (by simp)
    (fun u hu => by obtain rfl := List.mem_singleton.1 hu; exact hcl)
    (by simpa using h.sign_new H hPl hcl hs)
  last := by simp
  old u hu := by
    rcases List.mem_append.1 hu with hu | hu
    · exact h.old u hu
    · exact Or.inl ⟨_, by simpa using hu⟩
  start := h.start

/-- A clean waiting word continued through a new greatest contact. -/
theorem through (H : PairSetup E W₀ nv κ l) (hPl : ∀ u ∈ P, u ∈ l) (h : WaitOK E nv P w)
    (hcl : w.Clean nv) (hs : w.start ≠ (nv false, false)) (hc : c ∈ l)
    (hP : ∀ u ∈ P, E.rank u < E.rank c) (hadj : ∀ j, E.graph.Adj c (nv j)) :
    WaitOK E nv (c :: P) ⟨w.start, w.word ++ [c, nv !w.pos], !w.pos⟩ where
  arm := h.arm.append h.last (by simpa using ⟨(hadj _).symm, hadj _⟩)
    (by simpa using H.ne_new hc _)
    (by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact h.notMem_old H hc hP
      · exact hcl)
    (by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact h.sign_old H hc hP
      · exact h.sign_new H hPl hcl hs)
  last := by simp
  old u hu := by
    rcases List.mem_append.1 hu with hu | hu
    · exact (h.old u hu).imp_right fun h => List.mem_cons_of_mem _ h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact Or.inr (by simp)
      · exact Or.inl ⟨_, rfl⟩
  start := h.start.imp_right fun ⟨d, hd, e⟩ => ⟨d, List.mem_cons_of_mem _ hd, e⟩

/-- The new word at the start of a contact. -/
theorem new (H : PairSetup E W₀ nv κ l) (P : List V) (hc : c ∈ l) {j : Bool}
    (hadj : E.graph.Adj c (nv j)) : WaitOK E nv (c :: P) ⟨(c, true), [c, nv j], j⟩ where
  arm := (isArm_pair (s := (c, true))).2 ⟨hadj, signOK_true.2 (H.rank_new hc j)⟩
  last := by simp
  old u hu := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact Or.inr (by simp)
    · exact Or.inl ⟨_, rfl⟩
  start := Or.inr ⟨c, by simp, rfl⟩

/-- The new word at the start of a contact is clean. -/
theorem new_clean (H : PairSetup E W₀ nv κ l) (hc : c ∈ l) (j : Bool) :
    Wait.Clean nv ⟨(c, true), [c, nv j], j⟩ := by
  simp only [Wait.Clean, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨(H.ne_new hc _).symm, fun e => by simpa using H.nv_inj e⟩

end WaitOK

theorem FedOK.mono {f : Fed V} (h : FedOK E nv P f) (c : V) : FedOK E nv (c :: P) f where
  arm := h.arm
  last := h.last
  mem := List.mem_cons_of_mem _ h.mem
  old u hu := (h.old u hu).imp_right fun h => h.imp_right fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
  start := h.start.imp_right fun ⟨d, hd, e⟩ => ⟨d, List.mem_cons_of_mem _ hd, e⟩

/-! ### The steps -/

namespace Inv

variable [DecidableEq V]

/-- The initial partial scheme. -/
theorem init (E : OGraph V) (nv : Bool → V) (κ : V → Option Bool) :
    Inv E nv κ [] 0 (State.init nv) where
  hp := ⟨IsArm.singleton (nv false, false), rfl, by simp [State.init], Or.inl ⟨_, rfl⟩⟩
  hq := ⟨IsArm.singleton (nv true, false), rfl, by simp [State.init], Or.inl ⟨_, rfl⟩⟩
  hfed := by simp [State.init]
  targets := by simp [State.init]
  starts := by simp [State.init]
  edges u v := by simp [State.init]

theorem swap (h : Inv E nv κ P t s) : Inv E nv κ P t s.swap where
  hp := h.hq
  hq := h.hp
  hfed := h.hfed
  targets := h.targets
  starts := (List.Perm.swap _ _ _).trans h.starts
  edges u v := by
    have := h.edges u v
    simp only [State.swap_p, State.swap_q, State.swap_fed]
    omega

theorem edgeCount_concat {x : V} (u v y : V) {w : List V} (h : w.getLast? = some x) :
    edgeCount u v (w ++ [y]) = edgeCount u v w + edgeInd x y u v := by
  rw [edgeCount_append_of_last u v h]; simp

theorem edgeCount_concat₂ {x : V} (u v y z : V) {w : List V} (h : w.getLast? = some x) :
    edgeCount u v (w ++ [y, z]) = edgeCount u v w + edgeInd x y u v + edgeInd y z u v := by
  rw [edgeCount_append_of_last u v h]; simp [add_assoc]

/-- **Lemma `pair:steps`**, exclusive step. -/
theorem excl (H : PairSetup E W₀ nv κ l) (h : Inv E nv κ P t s) (hc : c ∈ l)
    (hP : ∀ u ∈ P, E.rank u < E.rank c) (hκ : κ c = some s.p.pos) :
    Inv E nv κ (c :: P) t (s.excl nv c) := by
  have hadj : E.graph.Adj c (nv s.p.pos) := (H.kind c hc _).2 (by rw [hκ]; simp)
  refine ⟨WaitOK.new H P hc hadj, h.hq.mono c, ?_, h.targets.cons c, ?_, ?_⟩
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h.hp.feed H hc hP hadj
    · exact (h.hfed f hf).mono c
  · have := h.starts.cons (c, true)
    simp only [State.excl, List.map_cons]
    refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (this.trans ?_)
    exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  · intro u v
    have h1 := h.edges u v
    simp only [State.excl, List.map_cons, List.sum_cons, edgeCount_concat u v c h.hp.last,
      edgeCount_cons_cons, edgeCount_singleton, contactEdges, hκ, edgeInd_comm (nv s.p.pos) c]
    cases s.p.pos <;> simp <;> omega

/-- **Lemma `pair:steps`**, common step. -/
theorem common (H : PairSetup E W₀ nv κ l) (hPl : ∀ u ∈ P, u ∈ l) (h : Inv E nv κ P t s)
    (hc : c ∈ l) (hP : ∀ u ∈ P, E.rank u < E.rank c) (hκ : κ c = none)
    (hcl : s.q.Clean nv) (hs : s.q.start ≠ (nv false, false)) :
    Inv E nv κ (c :: P) t (s.common nv c) := by
  have hadj : ∀ j, E.graph.Adj c (nv j) := fun j => (H.kind c hc _).2 (by rw [hκ]; simp)
  refine ⟨h.hq.through H hPl hcl hs hc hP hadj, WaitOK.new H P hc (hadj _), ?_,
    h.targets.cons c, ?_, ?_⟩
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h.hp.feed H hc hP (hadj _)
    · exact (h.hfed f hf).mono c
  · have := h.starts.cons (c, true)
    simp only [State.common, List.map_cons]
    refine List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.trans (List.Perm.cons _
      (List.Perm.swap _ _ _)) (this.trans ?_))
    exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  · intro u v
    have h1 := h.edges u v
    simp only [State.common, List.map_cons, List.sum_cons, edgeCount_concat u v c h.hp.last,
      edgeCount_concat₂ u v c _ h.hq.last,
      edgeCount_cons_cons, edgeCount_singleton, contactEdges, hκ, edgeInd_comm (nv s.p.pos) c,
      edgeInd_comm (nv s.q.pos) c]
    cases s.p.pos <;> cases s.q.pos <;> simp <;> omega

/-- The continuation of a clean waiting word by the edge `ab`. -/
theorem cross (H : PairSetup E W₀ nv κ l) (hPl : ∀ u ∈ P, u ∈ l) (h : Inv E nv κ P t s)
    (hcl : s.p.Clean nv) (hs : s.p.start ≠ (nv false, false)) :
    Inv E nv κ P (t + 1) (s.cross nv) := by
  refine ⟨h.hp.cross H hPl hcl hs, h.hq, h.hfed, h.targets, h.starts, ?_⟩
  intro u v
  have h1 := h.edges u v
  have h2 : edgeInd (nv s.p.pos) (nv !s.p.pos) u v = edgeInd (nv false) (nv true) u v := by
    cases s.p.pos
    · rfl
    · exact edgeInd_comm _ _ _ _
  simp only [State.cross, edgeCount_concat u v _ h.hp.last, h2, add_mul, one_mul]
  omega

/-- The starts of the words of a partial scheme are pairwise different. -/
theorem starts_nodup (H : PairSetup E W₀ nv κ l) (hPn : P.Nodup)
    (h : Inv E nv κ P t s) : (s.p.start :: s.q.start :: s.fed.map Fed.start).Nodup := by
  rw [h.starts.nodup_iff]
  refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hPn.map fun a b e => (Prod.mk.inj e).1⟩⟩
  · simp only [List.mem_cons, Prod.mk.injEq, and_true, List.mem_map, not_or]
    exact ⟨fun e => absurd (H.nv_inj e) (by decide), by simp⟩
  · simp

end Inv

end Eppdc.Pair
