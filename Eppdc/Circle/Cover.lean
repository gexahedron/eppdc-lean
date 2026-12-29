module

public import Eppdc.Circle.Trace
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Finite.Sum

/-!
# The cover of a circular order

Maximal traces, the selection of one trace from each pair of a maximal trace and its reverse,
and the verification of `th:circle`.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

namespace Circle

variable {V : Type u} {n : ℕ} {G : SimpleGraph V}

/-! ### Maximal traces -/

/-- The trace that begins with `σ`, extended forwards as long as possible. -/
noncomputable def tr (c : V ≃ Fin n) (σ : St G) : Trace c σ := Classical.choice (exists_trace c σ)

/-- `σ` has no partner at its starting vertex: `tr c σ` is a maximal trace. -/
def Init (c : V ≃ Fin n) (σ : St G) : Prop := ∀ τ, ¬ Step c τ σ

/-- The first directed copy of the reverse trace. -/
noncomputable def opp (c : V ≃ Fin n) (σ : St G) : St G := ((tr c σ).s ((tr c σ).walk.length - 1)).rev

variable {c : V ≃ Fin n}

/-- Every directed copy lies on a maximal trace. -/
lemma exists_on (τ : St G) : ∃ σ, Init c σ ∧ ∃ j < (tr c σ).walk.length, (tr c σ).s j = τ := by
  induction hm : arcLen c τ using Nat.strong_induction_on generalizing τ with
  | _ m ih =>
    by_cases h : ∃ ρ, Step c ρ τ
    · obtain ⟨ρ, hρ⟩ := h
      obtain ⟨σ, hσ, j, hj, hs⟩ := ih _ (hm ▸ hρ.nested.1) ρ rfl
      obtain ⟨h1, h2⟩ := (tr c σ).succ_of_step hj (hs ▸ hρ)
      exact ⟨σ, hσ, j + 1, h1, h2⟩
    · exact ⟨τ, fun ρ hρ => h ⟨ρ, hρ⟩, 0, (tr c τ).pos, (tr c τ).s_zero⟩

/-- A directed copy lies on only one maximal trace, at one position. -/
lemma on_unique {σ σ' : St G} (hσ : Init c σ) (hσ' : Init c σ') {i j : ℕ} (hi : i < (tr c σ).walk.length)
    (hj : j < (tr c σ').walk.length) (h : (tr c σ).s i = (tr c σ').s j) : σ = σ' ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rw [Trace.s_zero, Trace.s_zero] at h; exact ⟨h, rfl⟩
    | succ j =>
      have := (tr c σ').step j hj
      rw [← h, Trace.s_zero] at this
      exact absurd this (hσ _)
  | succ i ih =>
    have h1 := (tr c σ).step i hi
    cases j with
    | zero =>
      rw [h, Trace.s_zero] at h1
      exact absurd h1 (hσ' _)
    | succ j =>
      have h2 := (tr c σ').step j hj
      rw [← h] at h2
      obtain ⟨h3, h4⟩ := ih (Nat.lt_of_succ_lt hi) (Nat.lt_of_succ_lt hj) (step_left_unique h1 h2)
      exact ⟨h3, by rw [h4]⟩

lemma opp_init (σ : St G) : Init c (opp c σ) := by
  intro τ h
  exact (tr c σ).last _ h.rev

lemma opp_s (σ : St G) {i : ℕ} (hi : i < (tr c σ).walk.length) :
    i < (tr c (opp c σ)).walk.length ∧ (tr c (opp c σ)).s i = ((tr c σ).s ((tr c σ).walk.length - 1 - i)).rev := by
  induction i with
  | zero => exact ⟨(tr c _).pos, (tr c _).s_zero⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := (tr c σ).step ((tr c σ).walk.length - 1 - (i + 1)) (by omega)
    rw [show (tr c σ).walk.length - 1 - (i + 1) + 1 = (tr c σ).walk.length - 1 - i by omega] at h3
    exact (tr c _).succ_of_step h1 (h2 ▸ h3.rev)

lemma opp_len {σ : St G} (hσ : Init c σ) : (tr c (opp c σ)).walk.length = (tr c σ).walk.length := by
  have hp := (tr c σ).pos
  obtain ⟨h1, h2⟩ := opp_s (c := c) σ (i := (tr c σ).walk.length - 1) (by omega)
  rw [Nat.sub_self, Trace.s_zero] at h2
  by_contra h
  have h3 := (tr c (opp c σ)).step ((tr c σ).walk.length - 1) (by omega)
  rw [h2] at h3
  exact hσ _ h3.rev

lemma opp_opp {σ : St G} (hσ : Init c σ) : opp c (opp c σ) = σ := by
  have hp := (tr c σ).pos
  obtain ⟨-, h2⟩ := opp_s (c := c) σ (i := (tr c σ).walk.length - 1) (by omega)
  rw [Nat.sub_self, Trace.s_zero] at h2
  rw [opp, opp_len hσ, h2, St.rev_rev]

lemma opp_x (σ : St G) : (opp c σ).x = (tr c σ).lst := (tr c σ).last_y

lemma opp_y (σ : St G) : (opp c σ).y = (tr c σ).walk.penultimate := (tr c σ).last_x

lemma opp_lst {σ : St G} (hσ : Init c σ) : (tr c (opp c σ)).lst = σ.x := by
  rw [← opp_x, opp_opp hσ]

/-! ### Selected traces -/

/-- One trace from every pair of a maximal trace and its reverse: the one whose first vertex
has the smaller position. -/
def Idx (G : SimpleGraph V) (c : V ≃ Fin n) : Type u :=
  {σ : St G // Init c σ ∧ c σ.x < c (tr c σ).lst}

instance [Finite V] : Finite (Idx G c) := Subtype.finite

lemma init_cases {σ : St G} (hσ : Init c σ) :
    (∃ i : Idx G c, i.1 = σ) ∨ ∃ i : Idx G c, i.1 = opp c σ := by
  rcases lt_trichotomy (c σ.x) (c (tr c σ).lst) with h | h | h
  · exact Or.inl ⟨⟨σ, hσ, h⟩, rfl⟩
  · exact absurd (c.injective h) (tr c σ).x_ne_lst
  · exact Or.inr ⟨⟨opp c σ, opp_init σ, by rwa [opp_x, opp_lst hσ]⟩, rfl⟩

lemma idx_ne_opp (i j : Idx G c) : i.1 ≠ opp c j.1 := by
  intro h
  have h1 := i.2.2
  rw [h, opp_x, opp_lst j.2.1] at h1
  exact lt_asymm h1 j.2.2

/-- Every copy lies on a selected trace. -/
lemma exists_sel (τ : St G) : ∃ (i : Idx G c) (j : ℕ), j < (tr c i.1).walk.length ∧
    ((tr c i.1).s j = τ ∨ (tr c i.1).s j = τ.rev) := by
  obtain ⟨σ, hσ, j, hj, hs⟩ := exists_on (c := c) τ
  rcases init_cases hσ with ⟨i, rfl⟩ | ⟨i, hi⟩
  · exact ⟨i, j, hj, Or.inl hs⟩
  · obtain ⟨h1, h2⟩ := opp_s (c := c) σ (i := (tr c σ).walk.length - 1 - j) (by omega)
    rw [show (tr c σ).walk.length - 1 - ((tr c σ).walk.length - 1 - j) = j by omega, hs] at h2
    refine ⟨i, (tr c σ).walk.length - 1 - j, ?_, Or.inr ?_⟩
    · rw [hi]; exact h1
    · rw [hi]; exact h2

/-- Every copy lies on only one selected trace, at one position. -/
lemma sel_unique {τ : St G} {i i' : Idx G c} {j j' : ℕ} (hj : j < (tr c i.1).walk.length) (hj' : j' < (tr c i'.1).walk.length)
    (h : (tr c i.1).s j = τ ∨ (tr c i.1).s j = τ.rev)
    (h' : (tr c i'.1).s j' = τ ∨ (tr c i'.1).s j' = τ.rev) : i = i' ∧ j = j' := by
  have key : (tr c i.1).s j = (tr c i'.1).s j' ∨ (tr c i'.1).s j' = ((tr c i.1).s j).rev := by
    rcases h with h | h <;> rcases h' with h' | h' <;> simp [h, h']
  rcases key with k | k
  · obtain ⟨h1, h2⟩ := on_unique i.2.1 i'.2.1 hj hj' k
    exact ⟨Subtype.ext h1, h2⟩
  · obtain ⟨h1, h2⟩ := opp_s (c := c) i.1 (i := (tr c i.1).walk.length - 1 - j) (by omega)
    rw [show (tr c i.1).walk.length - 1 - ((tr c i.1).walk.length - 1 - j) = j by omega] at h2
    exact absurd (on_unique i'.2.1 (opp_init _) hj' h1 (k.trans h2.symm)).1 (idx_ne_opp _ _)

/-! ### Ends of selected traces -/

/-- The directed copy with which a selected trace leaves one of its two ends. -/
noncomputable def start (x : Idx G c × Bool) : St G := if x.2 then opp c x.1.1 else x.1.1

lemma start_init (x : Idx G c × Bool) : Init c (start x) := by
  unfold start; split_ifs
  · exact opp_init _
  · exact x.1.2.1

lemma start_injective : Function.Injective (start (G := G) (c := c)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  cases a <;> cases b <;> simp only [start, ite_true, Bool.false_eq_true, ite_false] at h
  · rw [Subtype.ext h]
  · exact absurd h (idx_ne_opp _ _)
  · exact absurd h.symm (idx_ne_opp _ _)
  · have := congrArg (opp c) h
    rw [opp_opp i.2.1, opp_opp j.2.1] at this
    rw [Subtype.ext this]

lemma start_surj {σ : St G} (hσ : Init c σ) : ∃ x : Idx G c × Bool, start x = σ := by
  rcases init_cases hσ with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨(i, false), by simp [start, hi]⟩
  · exact ⟨(i, true), by simp [start, hi, opp_opp hσ]⟩

lemma init_L {v u : V} (h : IsFirstNbr G c v u) : Init c ⟨v, u, true, h.1⟩ := by
  rintro τ ⟨h1, h2, -, h4⟩
  have := h4 (by simpa using h2)
  dsimp only at h1 this
  subst h1
  exact absurd (h.2 _ this.1) (not_le.2 this.2.2.1)

lemma init_R {v u : V} (h : IsLastNbr G c v u) : Init c ⟨v, u, false, h.1⟩ := by
  rintro τ ⟨h1, h2, h3, -⟩
  have := h3 (by simpa using h2)
  dsimp only at h1 this
  subst h1
  exact absurd (h.2 _ this.2.1) (not_le.2 this.2.2.1)

/-- The copies without a partner at `v` are `L(vu₁)` and `R(vu_d)`. -/
lemma init_iff [Finite V] {σ : St G} (hσ : Init c σ) :
    (σ.b = true ∧ IsFirstNbr G c σ.x σ.y) ∨ (σ.b = false ∧ IsLastNbr G c σ.x σ.y) := by
  obtain ⟨x, y, b, h⟩ := σ
  cases b
  · right
    refine ⟨rfl, (last_or_next c h).resolve_right ?_⟩
    rintro ⟨a, ha⟩
    exact hσ ⟨a, x, true, ha.2.1.symm⟩ (by simp [Step, ha])
  · left
    refine ⟨rfl, (first_or_next c h).resolve_right ?_⟩
    rintro ⟨a, ha⟩
    exact hσ ⟨a, x, false, ha.1.symm⟩ (by simp [Step, ha])

lemma first_unique {v a b : V} (ha : IsFirstNbr G c v a) (hb : IsFirstNbr G c v b) : a = b :=
  cwDist_inj c (le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1))

lemma last_unique {v a b : V} (ha : IsLastNbr G c v a) (hb : IsLastNbr G c v b) : a = b :=
  cwDist_inj c (le_antisymm (hb.2 _ ha.1) (ha.2 _ hb.1))

/-! ### The family -/

/-- The index type: the selected traces and the isolated vertices. -/
abbrev Ix (G : SimpleGraph V) (c : V ≃ Fin n) : Type u := Idx G c ⊕ {v : V // ∀ w, ¬ G.Adj v w}

/-- The paths of the selected traces and the trivial paths at the isolated vertices. -/
noncomputable def fam (G : SimpleGraph V) (c : V ≃ Fin n) : PathFamily G (Ix G c) where
  fst := Sum.elim (fun i => i.1.x) (fun v => v.1)
  lst := Sum.elim (fun i => (tr c i.1).lst) (fun v => v.1)
  walk
    | .inl i => (tr c i.1).walk
    | .inr v => .nil' v.1
  isPath
    | .inl i => (tr c i.1).isPath
    | .inr _ => .nil

lemma endVert_inl (i : Idx G c) (b : Bool) : (fam G c).endVert (.inl i, b) = (start (i, b)).x := by
  cases b
  · rfl
  · exact (opp_x i.1).symm

lemma endNbr_inl (i : Idx G c) (b : Bool) : (fam G c).endNbr (.inl i, b) = (start (i, b)).y := by
  cases b
  · exact (tr c i.1).snd_eq
  · exact (opp_y i.1).symm

lemma endVert_inr (v : {v : V // ∀ w, ¬ G.Adj v w}) (b : Bool) :
    (fam G c).endVert (.inr v, b) = v.1 := by
  cases b <;> rfl

lemma edge_twice [Fintype (Ix G c)] [DecidableEq V] {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (Finset.univ.filter fun i => e ∈ ((fam G c).walk i).edges).card = 2 := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
  have hab : G.Adj a b := he
  obtain ⟨i, j, hj, hs⟩ := exists_sel (c := c) (⟨a, b, true, hab⟩ : St G)
  obtain ⟨i', j', hj', hs'⟩ := exists_sel (c := c) (⟨a, b, false, hab⟩ : St G)
  rw [Finset.card_eq_two]
  refine ⟨.inl i, .inl i', ?_, ?_⟩
  · intro h
    obtain rfl := Sum.inl_injective h
    have : j = j' := by
      apply (tr c i.1).index_unique hj hj'
      rcases hs with hs | hs <;> rcases hs' with hs' | hs' <;> simp [hs, hs', St.rev]
    subst this
    rcases hs with hs | hs <;> rcases hs' with hs' | hs' <;> rw [hs] at hs' <;>
      simpa [St.rev] using congrArg St.b hs'
  · ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hk
      cases k with
      | inr v => simp [fam] at hk
      | inl k =>
        obtain ⟨m, hm, h⟩ := (tr c k.1).mem_edges_iff.1 hk
        cases hb : ((tr c k.1).s m).b
        · right
          have : (tr c k.1).s m = ⟨a, b, false, hab⟩ ∨
              (tr c k.1).s m = (⟨a, b, false, hab⟩ : St G).rev := by
            rcases h with h | h
            · exact Or.inl (St.ext h.1 h.2 hb)
            · exact Or.inr (St.ext h.1 h.2 hb)
          rw [(sel_unique hm hj' this hs').1]
        · left
          have : (tr c k.1).s m = ⟨a, b, true, hab⟩ ∨
              (tr c k.1).s m = (⟨a, b, true, hab⟩ : St G).rev := by
            rcases h with h | h
            · exact Or.inl (St.ext h.1 h.2 hb)
            · exact Or.inr (St.ext h.1 h.2 hb)
          rw [(sel_unique hm hj this hs).1]
    · rintro (rfl | rfl)
      · refine (tr c i.1).mem_edges_iff.2 ⟨j, hj, ?_⟩
        rcases hs with hs | hs <;> simp [hs, St.rev]
      · refine (tr c i'.1).mem_edges_iff.2 ⟨j', hj', ?_⟩
        rcases hs' with hs' | hs' <;> simp [hs', St.rev]

/-- At a non-isolated vertex there are exactly two ends, with the prescribed end edges. -/
lemma ends_at [Finite V] {v : V} (hv : ∃ w, G.Adj v w) :
    ∃ x y : Ix G c × Bool, x ≠ y ∧ (∀ z, (fam G c).endVert z = v ↔ z = x ∨ z = y) ∧
      IsFirstNbr G c v ((fam G c).endNbr x) ∧ IsLastNbr G c v ((fam G c).endNbr y) := by
  obtain ⟨a, ha⟩ := exists_first c hv
  obtain ⟨b, hb⟩ := exists_last c hv
  obtain ⟨⟨i, p⟩, hi⟩ := start_surj (init_L ha)
  obtain ⟨⟨j, q⟩, hj⟩ := start_surj (init_R hb)
  refine ⟨(.inl i, p), (.inl j, q), ?_, ?_, ?_, ?_⟩
  · intro h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hi] at hj
    simpa using congrArg St.b hj
  · rintro ⟨k | w, r⟩
    · constructor
      · intro h
        rw [endVert_inl] at h
        rcases init_iff (start_init (k, r)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          rw [h] at h2
          have := start_injective ((St.ext h (first_unique h2 ha) h1 :
            start (k, r) = ⟨v, a, true, ha.1⟩).trans hi.symm)
          simp only [Prod.mk.injEq] at this
          rw [this.1, this.2]
        · right
          rw [h] at h2
          have := start_injective ((St.ext h (last_unique h2 hb) h1 :
            start (k, r) = ⟨v, b, false, hb.1⟩).trans hj.symm)
          simp only [Prod.mk.injEq] at this
          rw [this.1, this.2]
      · rintro (h | h) <;> rw [h, endVert_inl]
        · rw [hi]
        · rw [hj]
    · constructor
      · intro h
        rw [endVert_inr] at h
        obtain ⟨u, hu⟩ := hv
        exact absurd (h ▸ hu) (w.2 u)
      · rintro (h | h) <;> simp at h
  · rw [endNbr_inl, hi]; exact ha
  · rw [endNbr_inl, hj]; exact hb

lemma end_twice [Finite V] [Fintype (Ix G c)] [DecidableEq V] (v : V) :
    (Finset.univ.filter fun x : Ix G c × Bool => (fam G c).endVert x = v).card = 2 := by
  classical
  rw [Finset.card_eq_two]
  by_cases hv : ∃ w, G.Adj v w
  · obtain ⟨x, y, hxy, h, -⟩ := ends_at (c := c) hv
    exact ⟨x, y, hxy, by ext z; simp [h]⟩
  · push Not at hv
    refine ⟨(.inr ⟨v, hv⟩, false), (.inr ⟨v, hv⟩, true), by simp, ?_⟩
    ext ⟨k | w, r⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, endVert_inl, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, reduceCtorEq, false_and, or_self, iff_false]
      intro h
      exact hv _ (h ▸ (start (k, r)).adj)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, endVert_inr, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sum.inr.injEq, Subtype.ext_iff]
      cases r <;> simp

/-! ### Transitions -/

/-- A transition of a member is a pair of consecutive copies of its trace. -/
lemma transition_step {i : Ix G c} {k : ℕ} {a v b : V} (h : (fam G c).HasTransitionAt i k a v b) :
    ∃ j : Idx G c, i = .inl j ∧ k + 1 < (tr c j.1).walk.length ∧ Step c ((tr c j.1).s k) ((tr c j.1).s (k + 1)) ∧
      ((tr c j.1).s k).x = a ∧ ((tr c j.1).s k).y = v ∧ ((tr c j.1).s (k + 1)).x = v ∧
      ((tr c j.1).s (k + 1)).y = b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases i with
  | inr w => simp [fam] at h1
  | inl j =>
    have h1' : k + 1 < (tr c j.1).walk.length := h1
    refine ⟨j, rfl, h1', (tr c j.1).step k h1', ?_, ?_, ?_, ?_⟩
    · rw [(tr c j.1).hx k (by omega)]; exact h2
    · rw [(tr c j.1).hy k (by omega)]; exact h3
    · rw [(tr c j.1).hx _ h1']; exact h3
    · rw [(tr c j.1).hy _ h1']; exact h4

lemma transition_of {j : Idx G c} {k : ℕ} (h : k + 1 < (tr c j.1).walk.length) :
    (fam G c).HasTransitionAt (.inl j) k ((tr c j.1).s k).x ((tr c j.1).s k).y
      ((tr c j.1).s (k + 1)).y :=
  ⟨h, ((tr c j.1).hx k (by omega)).symm, ((tr c j.1).hy k (by omega)).symm,
    ((tr c j.1).hy (k + 1) h).symm⟩

lemma transition_next {i : Ix G c} {k : ℕ} {a v b : V} (h : (fam G c).HasTransitionAt i k a v b) :
    IsNextNbr G c v a b ∨ IsNextNbr G c v b a := by
  obtain ⟨j, -, -, ⟨-, -, h1, h2⟩, rfl, rfl, -, rfl⟩ := transition_step h
  cases hb : ((tr c j.1).s k).b
  · exact Or.inl (h2 hb)
  · exact Or.inr (h1 hb)

/-- A transition `{vu, vu'}` with `u'` after `u` marks the copy `R(vu)`. -/
lemma transition_mark {i : Ix G c} {k : ℕ} {v u u' : V} (hn : IsNextNbr G c v u u')
    (h : (fam G c).HasTransitionAt i k u v u' ∨ (fam G c).HasTransitionAt i k u' v u) :
    ∃ j : Idx G c, i = .inl j ∧ k + 1 < (tr c j.1).walk.length ∧
      ((tr c j.1).s k = ⟨u, v, false, hn.1.symm⟩ ∨
        (tr c j.1).s (k + 1) = ⟨v, u, false, hn.1⟩) := by
  have hlt := hn.2.2.1
  rcases h with h | h
  · obtain ⟨j, hj, hk, ⟨-, -, h1, h2⟩, h3, h4, h5, h6⟩ := transition_step h
    refine ⟨j, hj, hk, Or.inl (St.ext h3 h4 ?_)⟩
    by_contra hb
    have := (h1 (by simpa using hb)).2.2.1
    rw [h3, h4, h6] at this
    exact lt_asymm this hlt
  · obtain ⟨j, hj, hk, ⟨-, h0, h1, h2⟩, h3, h4, h5, h6⟩ := transition_step h
    refine ⟨j, hj, hk, Or.inr (St.ext h5 h6 ?_)⟩
    cases hb : ((tr c j.1).s k).b
    · have := (h2 hb).2.2.1
      rw [h3, h4, h6] at this
      exact absurd hlt (lt_asymm this)
    · rw [h0, hb]; rfl

lemma transition_unique {v u u' : V} (hn : IsNextNbr G c v u u') :
    ∃! ik : Ix G c × ℕ, (fam G c).HasTransitionAt ik.1 ik.2 u v u' ∨
      (fam G c).HasTransitionAt ik.1 ik.2 u' v u := by
  have hne : u ≠ v := hn.1.ne'
  apply existsUnique_of_exists_of_unique
  · obtain ⟨i, j, hj, hs⟩ := exists_sel (c := c) (⟨u, v, false, hn.1.symm⟩ : St G)
    rcases hs with hs | hs
    · have hst : Step c ((tr c i.1).s j) ⟨v, u', true, hn.2.1⟩ := by
        rw [hs]; simp [Step, hn]
      obtain ⟨h1, h2⟩ := (tr c i.1).succ_of_step hj hst
      have := transition_of h1
      rw [h2, hs] at this
      exact ⟨(.inl i, j), Or.inl this⟩
    · have hst : Step c ⟨u', v, true, hn.2.1.symm⟩ ((tr c i.1).s j) := by
        rw [hs]; simp [Step, hn, St.rev]
      cases j with
      | zero => rw [Trace.s_zero] at hst; exact absurd hst (i.2.1 _)
      | succ j =>
        have h2 := step_left_unique ((tr c i.1).step j hj) hst
        have := transition_of hj
        rw [h2, hs] at this
        exact ⟨(.inl i, j), Or.inr this⟩
  · rintro ⟨i, k⟩ ⟨i', k'⟩ h h'
    obtain ⟨j, rfl, hk, hs⟩ := transition_mark hn h
    obtain ⟨j', rfl, hk', hs'⟩ := transition_mark hn h'
    rcases hs with hs | hs <;> rcases hs' with hs' | hs'
    · obtain ⟨rfl, rfl⟩ := sel_unique (by omega) (by omega) (Or.inl hs) (Or.inl hs')
      rfl
    · obtain ⟨rfl, rfl⟩ := sel_unique (τ := ⟨u, v, false, hn.1.symm⟩) (by omega) hk'
        (Or.inl hs) (Or.inr hs')
      rw [hs] at hs'
      exact absurd (congrArg St.x hs') hne
    · obtain ⟨rfl, rfl⟩ := sel_unique (τ := ⟨u, v, false, hn.1.symm⟩) hk (by omega)
        (Or.inr hs) (Or.inl hs')
      rw [hs] at hs'
      exact absurd (congrArg St.x hs').symm hne
    · obtain ⟨rfl, h⟩ := sel_unique hk hk' (Or.inl hs) (Or.inl hs')
      obtain rfl : k = k' := by omega
      rfl

end Circle

open Circle

/-- Theorem `th:circle`: every circular order of the vertices of a graph prescribes the end edges
and the transitions of a perfect path double cover. -/
theorem exists_circleCover {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {n : ℕ}
    (c : V ≃ Fin n) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsCircleCover c := by
  classical
  refine ⟨Ix G c, Fintype.ofFinite _, fam G c, ?_⟩
  let _ : Fintype (Ix G c) := Fintype.ofFinite _
  refine ⟨⟨fun e he => edge_twice he, fun v => end_twice v⟩, fun v hv => ?_,
    fun i k a v b h => transition_next h, fun v u u' h => transition_unique h⟩
  obtain ⟨x, y, hxy, h, hx, hy⟩ := ends_at (c := c) hv
  exact ⟨x, y, hxy, (h x).2 (Or.inl rfl), (h y).2 (Or.inr rfl), hx, hy⟩

/-- Li's theorem: every finite graph has a perfect path double cover. -/
theorem exists_ppdc {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC := by
  obtain ⟨ι, hι, P, hP⟩ := exists_circleCover G (Fintype.equivFin V)
  exact ⟨ι, hι, P, hP.ppdc⟩

end Eppdc
