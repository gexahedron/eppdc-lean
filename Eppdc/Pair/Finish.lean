module

public import Eppdc.Pair.Partial

/-!
# From partial schemes to schemes

* `isScheme_of_fed`: the verification of the conditions of Definition `pair:scheme` that is common
  to Lemma `lem:pair` and Lemma `lem:kfour`.
* `State.finish₁`, `State.finish₂`: the two completions with `R = {a, b}`, with the word `a`,
  respectively `ab`, at `a⁺`.
* `Inv.isScheme_finish₁`, `Inv.isScheme_finish₂`: they are schemes.
-/

@[expose] public section

namespace Eppdc.Pair

open Eppdc SimpleGraph

universe u

variable {V : Type u} [DecidableEq V] {E : OGraph V} {W₀ : Finset V} {nv : Bool → V}
  {κ : V → Option Bool} {l P : List V} {c : V} {t : ℕ} {s : State V}

theorem edgeInd_swap (x y u v : V) : edgeInd x y u v = edgeInd x y v u := by
  unfold edgeInd; congr 1; apply propext; tauto

theorem edgeInd_eq_zero_left {x y u : V} (v : V) (hx : u ≠ x) (hy : u ≠ y) :
    edgeInd x y u v = 0 := by simp [edgeInd, hx, hy]

theorem edgeInd_eq_zero_right {x y v : V} (u : V) (hx : v ≠ x) (hy : v ≠ y) :
    edgeInd x y u v = 0 := by simp [edgeInd, hx, hy]

theorem edgeInd_self (x y : V) : edgeInd x y x y = 1 := by simp [edgeInd]

theorem contactEdges_swap (nv : Bool → V) (κ : V → Option Bool) (u v c : V) :
    contactEdges nv κ u v c = contactEdges nv κ v u c := by
  simp only [contactEdges, edgeInd_swap _ _ u v]

namespace PairSetup

theorem sum_contactEdges_old (H : PairSetup E W₀ nv κ l) {u v : V} (hu : u ∈ W₀) (hv : v ∈ W₀) :
    (l.map (contactEdges nv κ u v)).sum = 0 := by
  rw [List.sum_eq_zero_iff]
  intro n hn
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hn
  have : ∀ j, edgeInd c (nv j) u v = 0 := fun j => by
    have h1 : u ≠ nv j := fun e => H.new_notMem j (e ▸ hu)
    have h2 : v ≠ nv j := fun e => H.new_notMem j (e ▸ hv)
    simp [edgeInd, h1, h2]
  simp [contactEdges, this]

theorem sum_contactEdges_new (H : PairSetup E W₀ nv κ l) {u v : V} (hu : u ∉ W₀) (hv : v ∉ W₀) :
    (l.map (contactEdges nv κ u v)).sum = 0 := by
  rw [List.sum_eq_zero_iff]
  intro n hn
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hn
  have hcW := ((H.mem_l c).1 hc).1
  have : ∀ j, edgeInd c (nv j) u v = 0 := fun j => by
    have h1 : u ≠ c := fun e => hu (e ▸ hcW)
    have h2 : v ≠ c := fun e => hv (e ▸ hcW)
    simp [edgeInd, h1, h2]
  simp [contactEdges, this]

theorem sum_contactEdges_mixed (H : PairSetup E W₀ nv κ l) {u : V} {j : Bool} (hu : u ∈ W₀)
    (h : E.graph.Adj u (nv j)) : (l.map (contactEdges nv κ u (nv j))).sum = 2 := by
  have hul : u ∈ l := (H.mem_l u).2 ⟨hu, j, h⟩
  rw [List.sum_map_eq_nsmul_single u, List.count_eq_one_of_mem H.nodup hul, one_nsmul]
  · have h1 := (H.kind u hul j).1 h
    have h2 : edgeInd u (nv !j) u (nv j) = 0 :=
      edgeInd_eq_zero_right _ (H.ne_new hul j).symm fun e => by simpa using H.nv_inj e
    cases j <;> simp_all [contactEdges, edgeInd_self]
  · intro c hcu hc
    have : ∀ i, edgeInd c (nv i) u (nv j) = 0 := fun i =>
      edgeInd_eq_zero_left _ (Ne.symm hcu) (H.ne_new hul i)
    simp [contactEdges, this]

omit [DecidableEq V] in
theorem isContact_iff (H : PairSetup E W₀ nv κ l)
    (hadj : ∀ c ∈ W₀, ∀ r, r ∉ W₀ → E.graph.Adj c r → ∃ j, r = nv j) (c : V) :
    IsContact E W₀ c ↔ c ∈ l := by
  rw [H.mem_l]
  constructor
  · rintro ⟨hc, r, hr, h⟩
    obtain ⟨j, rfl⟩ := hadj c hc r hr h
    exact ⟨hc, j, h⟩
  · rintro ⟨hc, j, h⟩
    exact ⟨hc, _, H.new_notMem j, h⟩

end PairSetup

/-- The conditions of Definition `pair:scheme` for a family of words that is composed of the words
of a partial scheme that end at contacts and of words that end at new vertices. -/
theorem isScheme_of_fed (H : PairSetup E W₀ nv κ l) (hP : P.Perm l)
    (hadj : ∀ c ∈ W₀, ∀ r, r ∉ W₀ → E.graph.Adj c r → ∃ j, r = nv j)
    {fed : List (Fed V)} {rest : List (Start V × List V)}
    (hfed : ∀ f ∈ fed, FedOK E nv P f) (htar : (fed.map Fed.target).Perm P)
    (N : List (Start V)) (hN : N.Nodup) (hNmem : ∀ s, s ∈ N ↔ s.1 ∈ E.verts ∧ s.1 ∉ W₀)
    (hst : (fed.map Fed.start ++ rest.map Prod.fst).Perm (N ++ P.map fun c => (c, true)))
    (harm : ∀ p ∈ rest, IsArm E p.1 p.2)
    (hlast : ∀ p ∈ rest, ∃ r ∈ E.verts, r ∉ W₀ ∧ p.2.getLast? = some r)
    (htwice : ∀ r ∈ E.verts, r ∉ W₀ → (rest.countP fun p => p.2.getLast? = some r) = 2)
    (ex : V → V → ℕ)
    (hedge : ∀ u v, (Scheme.mk fed rest).edges u v = (P.map (contactEdges nv κ u v)).sum + ex u v)
    (hex_old : ∀ u v, u ∈ W₀ ∨ v ∈ W₀ → ex u v = 0)
    (hex_new : ∀ u v, u ∉ W₀ → v ∉ W₀ → E.graph.Adj u v → ex u v = 2) :
    IsScheme E W₀ ⟨fed, rest⟩ := by
  have hcon := H.isContact_iff hadj
  have hsum : ∀ u v, (P.map (contactEdges nv κ u v)).sum = (l.map (contactEdges nv κ u v)).sum :=
    fun u v => (hP.map _).sum_eq
  refine ⟨?_, ?_, fun f hf => (hfed f hf).arm, harm, ?_, ?_, ?_, ?_, fun f hf => (hfed f hf).last,
    ?_, hlast, htwice⟩
  · refine hst.nodup_iff.2 (List.nodup_append.2 ⟨hN, ?_, ?_⟩)
    · exact (hP.nodup_iff.2 H.nodup).map fun a b e => (Prod.mk.inj e).1
    · intro x hx y hy e
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      subst e
      exact ((hNmem _).1 hx).2 ((H.mem_l c).1 (hP.mem_iff.1 hc)).1
  · intro s
    refine hst.mem_iff.trans ?_
    rw [List.mem_append, hNmem, hcon, or_comm]
    refine or_congr_left ?_
    obtain ⟨v, b⟩ := s
    simp only [List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨c, hc, rfl, rfl⟩; exact ⟨rfl, hP.mem_iff.1 hc⟩
    · rintro ⟨rfl, hc⟩; exact ⟨v, hP.mem_iff.2 hc, rfl, rfl⟩
  · intro u hu v hv
    rw [hedge, hsum, H.sum_contactEdges_old hu hv, hex_old u v (Or.inl hu)]
  · intro u v huv hnot
    rw [hedge, hsum]
    by_cases hu : u ∈ W₀
    · have hv : v ∉ W₀ := fun hv => hnot ⟨hu, hv⟩
      obtain ⟨j, rfl⟩ := hadj u hu v hv huv
      rw [H.sum_contactEdges_mixed hu huv, hex_old _ _ (Or.inl hu)]
    · by_cases hv : v ∈ W₀
      · obtain ⟨j, rfl⟩ := hadj v hv u hu huv.symm
        have : (l.map (contactEdges nv κ (nv j) v)) = l.map (contactEdges nv κ v (nv j)) :=
          List.map_congr_left fun c _ => contactEdges_swap _ _ _ _ _
        rw [this, H.sum_contactEdges_mixed hv huv.symm, hex_old _ _ (Or.inr hv)]
      · rw [H.sum_contactEdges_new hu hv, hex_new u v hu hv huv]
  · exact htar.nodup_iff.2 (hP.nodup_iff.2 H.nodup)
  · intro c
    rw [hcon]
    exact htar.mem_iff.trans hP.mem_iff
  · intro f hf u hu huW
    rcases (hfed f hf).old u hu with ⟨j, rfl⟩ | h | h
    · exact absurd huW (H.new_notMem j)
    · exact Or.inl h
    · exact Or.inr h.2

/-! ### The two completions with two new vertices -/

/-- The completion with the word `a` at `a⁺`; the pairs of `B(𝒲)` are `{p, a⁺}` and `{q, b⁺}`. -/
def State.finish₁ (nv : Bool → V) (s : State V) : Scheme V :=
  ⟨s.fed, [(s.p.start, s.p.word), ((nv false, true), [nv false]), (s.q.start, s.q.word),
    ((nv true, true), [nv true])]⟩

/-- The completion with the word `ab` at `a⁺`; the pairs of `B(𝒲)` are `{p, q}` and
`{a⁺, b⁺}`. -/
def State.finish₂ (nv : Bool → V) (s : State V) : Scheme V :=
  ⟨s.fed, [(s.p.start, s.p.word), (s.q.start, s.q.word), ((nv false, true), [nv false, nv true]),
    ((nv true, true), [nv true])]⟩

/-- The two vertices `a`, `b` are the only new vertices. -/
def OnlyTwo (E : OGraph V) (W₀ : Finset V) (nv : Bool → V) : Prop :=
  ∀ r ∈ E.verts, r ∉ W₀ → ∃ j, r = nv j

namespace Inv

theorem isScheme_of_two (H : PairSetup E W₀ nv κ l) (h2 : OnlyTwo E W₀ nv) (hP : P.Perm l)
    (h : Inv E nv κ P t s) {rest : List (Start V × List V)} (x : List V)
    (hrest : rest.Perm [(s.p.start, s.p.word), (s.q.start, s.q.word), ((nv false, true), x),
      ((nv true, true), [nv true])])
    (hx : IsArm E (nv false, true) x) (j : Bool) (hxl : x.getLast? = some (nv j))
    (hxe : ∀ u v, t * edgeInd (nv false) (nv true) u v + edgeCount u v x =
      2 * edgeInd (nv false) (nv true) u v)
    (hcount : ∀ i, [s.p.pos, s.q.pos, j, true].count i = 2) :
    IsScheme E W₀ ⟨s.fed, rest⟩ := by
  have hinj : ∀ i j, nv i = nv j ↔ i = j := fun i j => ⟨H.nv_inj, fun e => e ▸ rfl⟩
  refine isScheme_of_fed H hP ?_ h.hfed h.targets
    [(nv false, false), (nv true, false), (nv false, true), (nv true, true)] ?_ ?_ ?_ ?_ ?_ ?_
    (fun u v => 2 * edgeInd (nv false) (nv true) u v) ?_ ?_ ?_
  · intro c hc r hr hadj
    exact h2 r (E.adj_mem hadj).2 hr
  · simp [hinj]
  · rintro ⟨v, b⟩
    constructor
    · intro hv
      have : ∃ j, v = nv j := by
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
        rcases hv with h | h | h | h <;> exact ⟨_, h.1⟩
      obtain ⟨j, rfl⟩ := this
      exact ⟨H.new_mem j, H.new_notMem j⟩
    · rintro ⟨h3, h4⟩
      obtain ⟨j, rfl⟩ := h2 v h3 h4
      cases j <;> cases b <;> simp
  · refine ((List.Perm.refl _).append (hrest.map _)).trans ?_
    rw [List.perm_iff_count]
    intro x
    have h5 := h.starts.count_eq x
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.count_cons,
      List.count_append, List.count_nil] at h5 ⊢
    omega
  · intro p hp
    rw [hrest.mem_iff] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h.hp.arm
    · exact h.hq.arm
    · exact hx
    · exact IsArm.singleton _
  · intro p hp
    rw [hrest.mem_iff] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have key : ∀ j, ∃ r ∈ E.verts, r ∉ W₀ ∧ some (nv j) = some r := fun j =>
      ⟨_, H.new_mem j, H.new_notMem j, rfl⟩
    rcases hp with rfl | rfl | rfl | rfl
    · rw [h.hp.last]; exact key _
    · rw [h.hq.last]; exact key _
    · rw [hxl]; exact key _
    · exact key true
  · intro r hr hrW
    obtain ⟨i, rfl⟩ := h2 r hr hrW
    rw [hrest.countP_eq, ← hcount i]
    simp only [List.countP_cons, List.countP_nil, List.count_cons, List.count_nil, h.hp.last,
      h.hq.last, hxl, Option.some_inj, hinj, List.getLast?_singleton, decide_eq_true_eq, beq_iff_eq]
  · intro u v
    have h1 := h.edges u v
    have h3 := hxe u v
    have h4 := (hrest.map fun p => edgeCount u v p.2).sum_eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeCount_singleton] at h4
    simp only [Scheme.edges]
    omega
  · rintro u v (hu | hu)
    · rw [edgeInd_eq_zero_left] <;> rintro rfl <;> exact H.new_notMem _ hu
    · rw [edgeInd_eq_zero_right] <;> rintro rfl <;> exact H.new_notMem _ hu
  · intro u v hu hv huv
    obtain ⟨i, rfl⟩ := h2 u (E.adj_mem huv).1 hu
    obtain ⟨j, rfl⟩ := h2 v (E.adj_mem huv).2 hv
    have : i ≠ j := by rintro rfl; exact E.graph.loopless.irrefl _ huv
    cases i <;> cases j <;> simp_all [edgeInd]

/-- The completion with the word `a` at `a⁺` is a scheme if `ab` has been used twice and one word
waits at each of `a`, `b`. -/
theorem isScheme_finish₁ (H : PairSetup E W₀ nv κ l) (h2 : OnlyTwo E W₀ nv) (hP : P.Perm l)
    (h : Inv E nv κ P 2 s) (hp : s.p.pos = false) (hq : s.q.pos = true) :
    IsScheme E W₀ (s.finish₁ nv) :=
  h.isScheme_of_two H h2 hP [nv false] (List.Perm.cons _ (List.Perm.swap _ _ _))
    (IsArm.singleton (nv false, true)) false rfl (fun u v => by simp)
    (fun i => by rw [hp, hq]; cases i <;> rfl)

/-- The completion with the word `ab` at `a⁺` is a scheme if `ab` has been used once and both
words wait at `a`. -/
theorem isScheme_finish₂ (H : PairSetup E W₀ nv κ l) (h2 : OnlyTwo E W₀ nv) (hP : P.Perm l)
    (h : Inv E nv κ P 1 s) (hp : s.p.pos = false) (hq : s.q.pos = false) :
    IsScheme E W₀ (s.finish₂ nv) :=
  h.isScheme_of_two H h2 hP [nv false, nv true] (List.Perm.refl _)
    ((isArm_pair (s := (nv false, true))).2 ⟨H.new_adj, signOK_true.2 H.new_lt⟩) true rfl
    (fun u v => by simp; omega) (fun i => by rw [hp, hq]; cases i <;> rfl)

end Inv

end Eppdc.Pair
