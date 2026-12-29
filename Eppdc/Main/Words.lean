module

public import Eppdc.SystemDefs
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Words, walks and covers given in cyclic order

* the bridge between words (`List V`) and Mathlib's walks;
* `CyclicCover G`: a cover of `G` given by words that are listed in the cyclic order of the
  associated graph; it yields an Eulerian perfect path double cover and is transported along
  graph isomorphisms;
* `cyclic_form_of_eulerian`: the conclusion of the main theorem in terms of Mathlib only.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

variable {V : Type u}

theorem finRotate_val {n : ℕ} (k : Fin n) : (finRotate n k).1 = (k.1 + 1) % n := by
  match n, k with
  | n + 1, k =>
    rw [coe_finRotate]
    split_ifs with h
    · simp [h]
    · have : k.1 ≠ n := fun h' => h (Fin.ext h')
      rw [Nat.mod_eq_of_lt (by omega)]

/-! ### Words and walks -/

theorem UsesEdge.symm_iff (w : List V) (a b : V) : UsesEdge w a b ↔ UsesEdge w b a := by
  unfold UsesEdge; exact or_comm

/-- An edge lies on a walk if and only if the word of the walk uses it. -/
theorem mem_edges_iff_usesEdge {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (x y : V) :
    s(x, y) ∈ p.edges ↔ UsesEdge p.support x y := by
  induction p with
  | nil => simp [UsesEdge]
  | cons h q ih =>
    rw [Walk.edges_cons, List.mem_cons, ih]
    cases q with
    | nil => simp [UsesEdge]; tauto
    | cons h' q' =>
      simp only [UsesEdge, Walk.support_cons, List.tail_cons, List.zip_cons_cons, List.mem_cons,
        Sym2.eq_iff, Prod.mk.injEq]
      tauto

/-- A word that is a chain of adjacent vertices is the support of a walk. -/
theorem exists_walk_of_word {G : SimpleGraph V} (w : List V) (a b : V) (ha : w.head? = some a)
    (hb : w.getLast? = some b) (hc : w.IsChain G.Adj) : ∃ p : G.Walk a b, p.support = w := by
  induction w generalizing a with
  | nil => simp at ha
  | cons x l ih =>
    obtain rfl : x = a := by simpa using ha
    cases l with
    | nil =>
      obtain rfl : x = b := by simpa using hb
      exact ⟨.nil, rfl⟩
    | cons y l =>
      obtain ⟨p, hp⟩ := ih y rfl (by simpa using hb) hc.of_cons
      exact ⟨.cons hc.rel p, by simp [hp]⟩

theorem usesEdge_map {W : Type*} (f : V ≃ W) (w : List V) (a b : V) :
    UsesEdge (w.map f) (f a) (f b) ↔ UsesEdge w a b := by
  have : ∀ x y : V, (f x, f y) ∈ (w.map f).zip (w.map f).tail ↔ (x, y) ∈ w.zip w.tail := by
    intro x y
    rw [← List.map_tail, List.zip_map]
    simp [Prod.map]
  unfold UsesEdge
  rw [this, this]

theorem usesEdge_reverse (w : List V) (a b : V) :
    UsesEdge w.reverse a b ↔ UsesEdge w a b := by
  -- two letters are consecutive if and only if they form an infix
  have key : ∀ (l : List V) (x y : V), (x, y) ∈ l.zip l.tail ↔ [x, y] <:+: l := by
    intro l
    induction l with
    | nil => intro x y; simp
    | cons c l ih =>
      intro x y
      cases l with
      | nil =>
        simp only [List.tail_cons, List.zip_nil_right, List.not_mem_nil, false_iff]
        intro h
        have := h.length_le
        simp at this
      | cons d l =>
        rw [List.infix_cons_iff, ← ih x y]
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl⟩ | h)
          · left; exact ⟨l, rfl⟩
          · right; exact h
        · rintro (h | h)
          · left
            obtain ⟨t, ht⟩ := h
            simp at ht
            exact ⟨ht.1, ht.2.1⟩
          · right; exact h
  unfold UsesEdge
  have h1 : ∀ x y : V, [x, y] <:+: w.reverse ↔ [y, x] <:+: w := by
    intro x y
    rw [← List.reverse_infix]
    simp
  rw [key, key, key, key, h1, h1]
  exact or_comm

/-! ### Covers in cyclic order -/

/-- `w k` is a path from `v k` to `v (k + 1)`, the `v k` enumerate the vertices, and every edge
lies on exactly two of the paths. -/
structure IsCyclicCover [DecidableEq V] (G : SimpleGraph V) {n : ℕ} (v : Fin n → V)
    (w : Fin n → List V) : Prop where
  bij : Function.Bijective v
  head : ∀ k, (w k).head? = some (v k)
  last : ∀ k, (w k).getLast? = some (v (finRotate n k))
  chain : ∀ k, (w k).IsChain G.Adj
  nodup : ∀ k, (w k).Nodup
  twice : ∀ a b, G.Adj a b → (Finset.univ.filter fun k => UsesEdge (w k) a b).card = 2

/-- `G` has a cover given in cyclic order. -/
def HasCyclicCover [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (v : Fin n → V) (w : Fin n → List V), IsCyclicCover G v w

/-- A cover given in cyclic order is an Eulerian perfect path double cover. -/
theorem HasCyclicCover.exists_eulerian [DecidableEq V] {G : SimpleGraph V}
    (h : HasCyclicCover G) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC ∧ P.IsEulerian := by
  obtain ⟨n, v, w, h⟩ := h
  choose p hp using fun k => exists_walk_of_word (w k) _ _ (h.head k) (h.last k) (h.chain k)
  let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
  let P : PathFamily G (ULift.{u} (Fin n)) :=
    { fst := fun i => v i.down
      lst := fun i => v (finRotate n i.down)
      walk := fun i => p i.down
      isPath := fun i => by rw [Walk.isPath_def, hp]; exact h.nodup _ }
  refine ⟨ULift.{u} (Fin n), inferInstance, P, ⟨?_, ?_⟩, ?_⟩
  · intro x
    induction x with
    | _ a b =>
      intro hab
      rw [← h.twice a b hab]
      refine Finset.card_equiv e fun i => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change s(a, b) ∈ (p i.down).edges ↔ _
      rw [mem_edges_iff_usesEdge, hp]
      rfl
  · intro x
    obtain ⟨k, rfl⟩ := h.bij.2 x
    rw [Finset.card_eq_two]
    refine ⟨(⟨k⟩, false), (⟨(finRotate n).symm k⟩, true), by simp, ?_⟩
    ext ⟨⟨i⟩, b⟩
    cases b
    · simp [PathFamily.endVert, P, h.bij.1.eq_iff]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, PathFamily.endVert, P, ite_true,
        h.bij.1.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, reduceCtorEq,
        and_false, and_true, false_or, ULift.up.injEq]
      exact (Equiv.eq_symm_apply _).symm
  · exact ⟨n, e.symm, Equiv.ofBijective v h.bij, fun _ => false, fun k => ⟨rfl, rfl⟩⟩

/-- Covers in cyclic order are transported along graph isomorphisms. -/
theorem HasCyclicCover.of_iso {W : Type*} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) (h : HasCyclicCover G) : HasCyclicCover H := by
  obtain ⟨n, v, w, h⟩ := h
  refine ⟨n, fun k => f (v k), fun k => (w k).map f, ⟨f.bijective.comp h.bij, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k; simp [h.head]
  · intro k; simp [h.last]
  · intro k
    rw [List.isChain_map]
    exact (h.chain k).imp fun a b hab => f.map_adj_iff.2 hab
  · intro k; exact (h.nodup k).map f.injective
  · intro a b hab
    obtain ⟨a, rfl⟩ := f.surjective a
    obtain ⟨b, rfl⟩ := f.surjective b
    rw [← h.twice a b (f.map_adj_iff.1 hab)]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact usesEdge_map f.toEquiv (w k) a b

/-- The conclusion in terms of Mathlib only: the vertices can be arranged in a cyclic order
`v 0, v 1, …` and joined by paths `P k` from `v k` to `v (k+1)` so that every edge lies on exactly
two of the paths. -/
theorem cyclic_form_of_eulerian {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ι : Type*} [Fintype ι] (P : PathFamily G ι) (hP : P.IsPPDC) (hE : P.IsEulerian) :
    ∃ (v : Fin (Fintype.card V) ≃ V) (Q : ∀ k, G.Walk (v k) (v (finRotate _ k))),
      (∀ k, (Q k).IsPath) ∧
      ∀ e ∈ G.edgeSet, (Finset.univ.filter fun k => e ∈ (Q k).edges).card = 2 := by
  obtain ⟨n, σ, v, flip, h⟩ := hE
  have hn : n = Fintype.card V := by simpa using Fintype.card_congr v
  subst hn
  have key : ∀ k, ∃ q : G.Walk (v k) (v (finRotate _ k)),
      q.IsPath ∧ ∀ e, e ∈ q.edges ↔ e ∈ (P.walk (σ k)).edges := by
    intro k
    obtain ⟨h1, h2⟩ := h k
    rw [← h1, ← h2]
    cases flip k
    · exact ⟨P.walk (σ k), P.isPath _, fun e => Iff.rfl⟩
    · exact ⟨(P.walk (σ k)).reverse, (P.isPath _).reverse, fun e => by
        change e ∈ (P.walk (σ k)).reverse.edges ↔ _
        rw [Walk.edges_reverse, List.mem_reverse]⟩
  choose Q hQ1 hQ2 using key
  refine ⟨v, Q, hQ1, fun e he => ?_⟩
  rw [← hP.edge_twice e he]
  refine Finset.card_equiv σ fun k => ?_
  simp [hQ2]

/-! ### Connected associated graphs -/

/-- A perfect path double cover whose ends form a single class under the relations "same vertex"
and "two ends of one member" is Eulerian. -/
theorem PathFamily.isEulerian_of_connected {ι : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (P : PathFamily G ι) (hP : P.IsPPDC)
    (hc : ∀ x y : ι × Bool, Relation.ReflTransGen
      (fun a b => P.endVert a = P.endVert b ∨ b = (a.1, !a.2)) x y) : P.IsEulerian := by
  classical
  -- the other end at the same vertex
  have hA : ∀ x : ι × Bool, ∃ y, y ≠ x ∧ P.endVert y = P.endVert x ∧
      ∀ z, P.endVert z = P.endVert x → z = x ∨ z = y := by
    intro x
    obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 (hP.end_twice (P.endVert x))
    have h' : ∀ z, P.endVert z = P.endVert x ↔ z = a ∨ z = b := by
      intro z
      have := congrArg (z ∈ ·) h
      simpa using this
    rcases (h' x).1 rfl with rfl | rfl
    · exact ⟨b, hab.symm, (h' b).2 (.inr rfl), fun z hz => (h' z).1 hz⟩
    · exact ⟨a, hab, (h' a).2 (.inl rfl), fun z hz => ((h' z).1 hz).symm⟩
  choose A hA1 hA2 hA3 using hA
  have hAA : ∀ x, A (A x) = x := by
    intro x
    rcases hA3 x (A (A x)) (by rw [hA2, hA2]) with h | h
    · exact h
    · exact absurd h (hA1 _)
  let F : ι × Bool → ι × Bool := fun x => (x.1, !x.2)
  have hF1 : ∀ x, F x ≠ x := by rintro ⟨i, b⟩ h; simp [F] at h
  have hFF : ∀ x, F (F x) = x := by rintro ⟨i, b⟩; simp [F]
  have hFi : ∀ x y : ι × Bool, x.1 = y.1 → y = x ∨ y = F x := by
    rintro ⟨i, b⟩ ⟨j, c⟩ (rfl : i = j)
    cases b <;> cases c <;> simp [F]
  let φ : ι × Bool → ι × Bool := fun x => A (F x)
  have hφinj : Function.Injective φ := by
    intro x y h
    have := congrArg (fun z => F (A z)) h
    simpa [φ, hAA, hFF] using this
  -- the orbit of a start never meets its image under `F`
  have hno : ∀ (k : ℕ) (s : ι × Bool), φ^[k] s ≠ F s := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s h
      match k, ih, h with
      | 0, _, h => exact hF1 s h.symm
      | 1, _, h => exact hA1 (F s) h
      | k + 2, ih, h =>
        rw [Function.iterate_succ_apply'] at h
        have h2 : φ^[k + 1] s = F (φ s) := by
          have := congrArg (fun z => F (A z)) h
          simpa [φ, hAA, hFF] using this
        rw [Function.iterate_succ_apply] at h2
        exact ih k (by omega) (φ s) h2
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have hV : IsEmpty V := ⟨fun x => by
      have := hP.end_twice x
      simp at this⟩
    exact ⟨0, Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, fun _ => false,
      fun k => k.elim0⟩
  let s₀ : ι × Bool := (i₀, true)
  have hper : s₀ ∈ Function.periodicPts φ := hφinj.mem_periodicPts s₀
  let n := Function.minimalPeriod φ s₀
  have hn : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hnper : φ^[n] s₀ = s₀ := Function.isPeriodicPt_minimalPeriod φ s₀
  have horb : ∀ y, ∃ k, φ^[k] s₀ = y ∨ F (φ^[k] s₀) = y := by
    intro y
    induction hc s₀ y with
    | refl => exact ⟨0, .inl rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      rcases hbc with hbc | rfl
      · rcases hA3 b c hbc.symm with rfl | rfl
        · exact ⟨k, hk⟩
        · rcases hk with rfl | rfl
          · -- `A` of an orbit point is `F` of the previous one
            refine ⟨k + n - 1, .inr ?_⟩
            have h1 : φ^[k] s₀ = φ (φ^[k + n - 1] s₀) := by
              rw [← Function.iterate_succ_apply' φ, show (k + n - 1).succ = k + n by omega,
                Function.iterate_add_apply, hnper]
            rw [h1]
            exact (hAA _).symm
          · exact ⟨k + 1, .inl (Function.iterate_succ_apply' φ k s₀)⟩
      · rcases hk with rfl | rfl
        · exact ⟨k, .inr rfl⟩
        · exact ⟨k, .inl (hFF _).symm⟩
  have hmod : ∀ k, φ^[k % n] s₀ = φ^[k] s₀ := fun k => Function.iterate_mod_minimalPeriod_eq
  let g : Fin n → ι := fun k => (φ^[k.1] s₀).1
  have hg : Function.Bijective g := by
    constructor
    · have aux : ∀ i j : Fin n, i ≤ j → g i = g j → i = j := by
        intro i j hij h
        rcases hFi _ _ h with h | h
        · exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := φ) (x := s₀)
            i.2 j.2 h.symm)
        · exfalso
          apply hno (j - i) (φ^[i] s₀)
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij]
          exact h
      intro i j h
      rcases le_total i j with hij | hij
      · exact aux i j hij h
      · exact (aux j i hij h.symm).symm
    · intro i
      obtain ⟨k, hk⟩ := horb (i, true)
      refine ⟨⟨k % n, Nat.mod_lt _ hn⟩, ?_⟩
      change (φ^[k % n] s₀).1 = i
      rw [hmod]
      rcases hk with hk | hk
      · rw [hk]
      · exact congrArg Prod.fst hk
  have hFend : ∀ x, P.endVert (φ x) = P.endVert (F x) := fun x => hA2 _
  let v : Fin n → V := fun k => P.endVert (φ^[k.1] s₀)
  have hvs : Function.Surjective v := by
    intro x
    obtain ⟨y, hy⟩ : ∃ y, P.endVert y = x := by
      have := hP.end_twice x
      obtain ⟨y, hy⟩ := Finset.card_pos.1 (by rw [this]; norm_num)
      exact ⟨y, by simpa using hy⟩
    have : ∃ k, P.endVert (φ^[k] s₀) = x := by
      obtain ⟨k, hk | hk⟩ := horb y
      · exact ⟨k, by rw [hk, hy]⟩
      · exact ⟨k + 1, by rw [Function.iterate_succ_apply', hFend, hk, hy]⟩
    obtain ⟨k, hk⟩ := this
    refine ⟨⟨k % n, Nat.mod_lt _ hn⟩, ?_⟩
    change P.endVert (φ^[k % n] s₀) = x
    rw [hmod, hk]
  have hcard : Fintype.card (Fin n) = Fintype.card V := by
    have h1 : Fintype.card (ι × Bool) = ∑ x : V, 2 := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := P.endVert)
        (t := Finset.univ) (by intro x _; simp)]
      exact Finset.sum_congr rfl fun x _ => hP.end_twice x
    have h2 := Fintype.card_of_bijective hg
    simp only [Fintype.card_prod, Fintype.card_bool, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at h1
    omega
  have hv : Function.Bijective v := (Fintype.bijective_iff_surjective_and_card v).2 ⟨hvs, hcard⟩
  refine ⟨n, Equiv.ofBijective g hg, Equiv.ofBijective v hv, fun k => (φ^[k.1] s₀).2,
    fun k => ⟨rfl, ?_⟩⟩
  change P.endVert (F (φ^[k.1] s₀)) = P.endVert (φ^[(finRotate n k).1] s₀)
  rw [← hFend, ← Function.iterate_succ_apply' φ, ← hmod k.1.succ]
  congr 2
  exact (finRotate_val k).symm

end Eppdc
