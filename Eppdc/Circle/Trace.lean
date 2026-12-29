module

public import Eppdc.CircleDefs
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Finset.Max

/-!
# Traces

Section "Perfect path double covers from a circular order", first half: copies of edges with a
direction (`St`), the pairing (`Step`), the nested arcs, and maximal traces (`Trace`).
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

namespace Circle

variable {V : Type u} {n : ℕ}

/-! ### Clockwise distances -/

lemma cwDist_eq (c : V ≃ Fin n) (v u : V) :
    cwDist c v u = if (c v : ℕ) ≤ c u then (c u : ℕ) - c v else (c u : ℕ) + n - c v := by
  unfold cwDist
  have h1 := (c v).isLt
  have h2 := (c u).isLt
  split_ifs with h
  · rw [show (c u : ℕ) + n - c v = (c u - c v) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

lemma cwDist_inj (c : V ≃ Fin n) {v u w : V} (h : cwDist c v u = cwDist c v w) : u = w := by
  rw [cwDist_eq, cwDist_eq] at h
  have h1 := (c v).isLt
  have h2 := (c u).isLt
  have h3 := (c w).isLt
  apply c.injective
  apply Fin.ext
  split_ifs at h <;> omega

lemma cwDist_lt (c : V ≃ Fin n) (v u : V) : cwDist c v u < n :=
  Nat.mod_lt _ (by have := (c v).isLt; omega)

/-- The implication `circle:eq-initial` of the paper. -/
lemma arc_initial (c : V ≃ Fin n) {a b d : V} (h : cwDist c a b < cwDist c a d) :
    (∀ w, cwDist c a w ≤ cwDist c a b → cwDist c a w ≤ cwDist c a d) ∧
      ¬ cwDist c a d ≤ cwDist c a b :=
  ⟨fun _ hw => hw.trans h.le, not_le.2 h⟩

/-- The implication `circle:eq-final` of the paper, with the hypothesis read at `y`. -/
lemma arc_final (c : V ≃ Fin n) {x y z : V} (hz : z ≠ y)
    (h : cwDist c y z < cwDist c y x) :
    cwDist c x y < cwDist c z y ∧
    (∀ w, cwDist c x w ≤ cwDist c x y → cwDist c z w ≤ cwDist c z y) ∧
      ¬ cwDist c x z ≤ cwDist c x y := by
  have hz' : (c z : ℕ) ≠ c y := fun e => hz (c.injective (Fin.ext e))
  have h1 := (c x).isLt
  have h2 := (c y).isLt
  have h3 := (c z).isLt
  simp only [cwDist_eq] at *
  refine ⟨by split_ifs at * <;> omega, fun w hw => ?_, by split_ifs at * <;> omega⟩
  have h4 := (c w).isLt
  split_ifs at * <;> omega

/-! ### Consecutive neighbours -/

variable {G : SimpleGraph V}

lemma next_right_unique {c : V ≃ Fin n} {v u a b : V} (ha : IsNextNbr G c v u a)
    (hb : IsNextNbr G c v u b) : a = b := by
  obtain ⟨-, a1, a2, a3⟩ := ha
  obtain ⟨-, b1, b2, b3⟩ := hb
  apply cwDist_inj c (v := v)
  have := a3 b b1
  have := b3 a a1
  omega

lemma next_left_unique {c : V ≃ Fin n} {v u a b : V} (ha : IsNextNbr G c v a u)
    (hb : IsNextNbr G c v b u) : a = b := by
  obtain ⟨a1, -, a2, a3⟩ := ha
  obtain ⟨b1, -, b2, b3⟩ := hb
  apply cwDist_inj c (v := v)
  have := a3 b b1
  have := b3 a a1
  omega

lemma exists_first [Finite V] (c : V ≃ Fin n) {v : V} (h : ∃ w, G.Adj v w) :
    ∃ u, IsFirstNbr G c v u := by
  obtain ⟨u, hu, hm⟩ := Set.exists_min_image {w | G.Adj v w} (cwDist c v) (Set.toFinite _) h
  exact ⟨u, hu, hm⟩

lemma exists_last [Finite V] (c : V ≃ Fin n) {v : V} (h : ∃ w, G.Adj v w) :
    ∃ u, IsLastNbr G c v u := by
  obtain ⟨u, hu, hm⟩ := Set.exists_max_image {w | G.Adj v w} (cwDist c v) (Set.toFinite _) h
  exact ⟨u, hu, hm⟩

lemma first_or_next [Finite V] (c : V ≃ Fin n) {v u : V} (h : G.Adj v u) :
    IsFirstNbr G c v u ∨ ∃ a, IsNextNbr G c v a u := by
  by_cases hf : ∃ w, G.Adj v w ∧ cwDist c v w < cwDist c v u
  · right
    obtain ⟨a, ha, hm⟩ := Set.exists_max_image {w | G.Adj v w ∧ cwDist c v w < cwDist c v u}
      (cwDist c v) (Set.toFinite _) hf
    refine ⟨a, ha.1, h, ha.2, fun w hw => ?_⟩
    by_cases hlt : cwDist c v w < cwDist c v u
    · exact Or.inl (hm w ⟨hw, hlt⟩)
    · exact Or.inr (not_lt.1 hlt)
  · left
    push Not at hf
    exact ⟨h, hf⟩

lemma last_or_next [Finite V] (c : V ≃ Fin n) {v u : V} (h : G.Adj v u) :
    IsLastNbr G c v u ∨ ∃ a, IsNextNbr G c v u a := by
  by_cases hf : ∃ w, G.Adj v w ∧ cwDist c v u < cwDist c v w
  · right
    obtain ⟨a, ha, hm⟩ := Set.exists_min_image {w | G.Adj v w ∧ cwDist c v u < cwDist c v w}
      (cwDist c v) (Set.toFinite _) hf
    refine ⟨a, h, ha.1, ha.2, fun w hw => ?_⟩
    by_cases hlt : cwDist c v u < cwDist c v w
    · exact Or.inr (hm w ⟨hw, hlt⟩)
    · exact Or.inl (not_lt.1 hlt)
  · left
    push Not at hf
    exact ⟨h, hf⟩

/-! ### Directed copies and the pairing -/

/-- A copy of an edge with a direction: from `x` to `y`; `b = true` for an `L`-copy and
`b = false` for an `R`-copy. -/
@[ext] structure St (G : SimpleGraph V) where
  /-- start -/
  x : V
  /-- target -/
  y : V
  /-- `true` for `L`, `false` for `R` -/
  b : Bool
  /-- `xy` is an edge -/
  adj : G.Adj x y

instance [Finite V] : Finite (St G) :=
  Finite.of_injective (fun σ : St G => (σ.x, σ.y, σ.b)) (by
    intro σ τ h
    simp only [Prod.mk.injEq] at h
    exact St.ext h.1 h.2.1 h.2.2)

/-- The same copy in the opposite direction. -/
def St.rev (σ : St G) : St G := ⟨σ.y, σ.x, σ.b, σ.adj.symm⟩

@[simp] lemma St.rev_rev (σ : St G) : σ.rev.rev = σ := rfl
@[simp] lemma St.rev_x (σ : St G) : σ.rev.x = σ.y := rfl
@[simp] lemma St.rev_y (σ : St G) : σ.rev.y = σ.x := rfl
@[simp] lemma St.rev_b (σ : St G) : σ.rev.b = σ.b := rfl

/-- `τ` follows `σ` in a trace: the two copies are partners at the vertex between them. -/
def Step (c : V ≃ Fin n) (σ τ : St G) : Prop :=
  τ.x = σ.y ∧ τ.b = !σ.b ∧
    (σ.b = true → IsNextNbr G c σ.y τ.y σ.x) ∧ (σ.b = false → IsNextNbr G c σ.y σ.x τ.y)

variable {c : V ≃ Fin n}

lemma Step.rev {σ τ : St G} (h : Step c σ τ) : Step c τ.rev σ.rev := by
  obtain ⟨x, y, b, hσ⟩ := σ
  obtain ⟨x', z, b', hτ⟩ := τ
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  subst h1 h2
  cases b <;> simp_all [Step, St.rev]

lemma step_right_unique {σ τ ρ : St G} (h : Step c σ τ) (h' : Step c σ ρ) : τ = ρ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := h'
  refine St.ext (h1.trans k1.symm) ?_ (h2.trans k2.symm)
  cases hb : σ.b
  · exact next_right_unique (h4 hb) (k4 hb)
  · exact next_left_unique (h3 hb) (k3 hb)

lemma step_left_unique {σ τ ρ : St G} (h : Step c σ ρ) (h' : Step c τ ρ) : σ = τ := by
  have := step_right_unique h.rev h'.rev
  simpa using congrArg St.rev this

/-- `w` lies on the arc of the directed copy `σ`. -/
def InArc (c : V ≃ Fin n) (σ : St G) (w : V) : Prop :=
  if σ.b then cwDist c σ.x w ≤ cwDist c σ.x σ.y else cwDist c σ.y w ≤ cwDist c σ.y σ.x

/-- The number of steps of the arc. -/
def arcLen (c : V ≃ Fin n) (σ : St G) : ℕ :=
  if σ.b then cwDist c σ.x σ.y else cwDist c σ.y σ.x

lemma arcLen_lt (σ : St G) : arcLen c σ < n := by
  unfold arcLen; split_ifs <;> exact cwDist_lt _ _ _

lemma inArc_x (σ : St G) : InArc c σ σ.x := by
  unfold InArc; split_ifs
  · simp [cwDist_eq]
  · exact le_rfl

lemma inArc_y (σ : St G) : InArc c σ σ.y := by
  unfold InArc; split_ifs
  · exact le_rfl
  · simp [cwDist_eq]

/-- The nested arcs, `circle:eq-nested`. -/
lemma Step.nested {σ τ : St G} (h : Step c σ τ) :
    arcLen c σ < arcLen c τ ∧ (∀ w, InArc c σ w → InArc c τ w) ∧ ¬ InArc c σ τ.y := by
  obtain ⟨x, y, b, hσ⟩ := σ
  obtain ⟨x', z, b', hτ⟩ := τ
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  subst h1 h2
  cases b
  · have h := (h4 rfl).2.2.1
    simp only [arcLen, InArc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    exact ⟨h, arc_initial c h⟩
  · have h := (h3 rfl).2.2.1
    simp only [arcLen, InArc, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    exact arc_final c hτ.ne' h

/-! ### Traces that cannot be extended forwards -/

/-- A trace that begins with `σ` and cannot be extended beyond its last vertex. -/
structure Trace (c : V ≃ Fin n) (σ : St G) where
  /-- last vertex -/
  lst : V
  /-- the vertices as a walk -/
  walk : G.Walk σ.x lst
  /-- the directed copies, numbered from `0` -/
  s : ℕ → St G
  s_zero : s 0 = σ
  pos : 0 < walk.length
  hx : ∀ j < walk.length, (s j).x = walk.getVert j
  hy : ∀ j < walk.length, (s j).y = walk.getVert (j + 1)
  step : ∀ j, j + 1 < walk.length → Step c (s j) (s (j + 1))
  last : ∀ τ, ¬ Step c (s (walk.length - 1)) τ

lemma exists_trace (c : V ≃ Fin n) (σ : St G) : Nonempty (Trace c σ) := by
  induction hm : n - arcLen c σ using Nat.strong_induction_on generalizing σ with
  | _ m ih =>
    by_cases h : ∃ τ, Step c σ τ
    · obtain ⟨τ, hτ⟩ := h
      have hlt := hτ.nested.1
      have := arcLen_lt (c := c) τ
      obtain ⟨T⟩ := ih _ (by omega) τ rfl
      obtain ⟨lst, p, s, s0, pos, hx, hy, hs, hl⟩ := T
      obtain ⟨x, y, b, hσ⟩ := σ
      obtain ⟨x', z, b', hz⟩ := τ
      obtain rfl : x' = y := hτ.1
      refine ⟨⟨lst, .cons hσ p, fun j => Nat.casesOn j ⟨x, x', b, hσ⟩ s, rfl, by simp, ?_, ?_,
        ?_, ?_⟩⟩
      · rintro (_ | j) hj
        · simp
        · simpa using hx j (by simpa using hj)
      · rintro (_ | j) hj
        · simp
        · simpa using hy j (by simpa using hj)
      · rintro (_ | j) hj
        · simpa [s0] using hτ
        · simpa using hs j (by simpa using hj)
      · intro ρ
        obtain ⟨k, hk⟩ : ∃ k, p.length = k + 1 := ⟨p.length - 1, by omega⟩
        have := hl ρ
        simpa [hk] using this
    · refine ⟨⟨σ.y, .cons σ.adj .nil, fun _ => σ, rfl, by simp, ?_, ?_, ?_, ?_⟩⟩
      · intro j hj
        obtain rfl : j = 0 := by simpa using hj
        simp
      · intro j hj
        obtain rfl : j = 0 := by simpa using hj
        simp
      · intro j hj
        simp at hj
      · exact fun τ hτ => h ⟨τ, hτ⟩

namespace Trace

variable {σ : St G} (T : Trace c σ)

lemma inArc_of_le {j i : ℕ} (hj : j < T.walk.length) (hi : i ≤ j + 1) :
    InArc c (T.s j) (T.walk.getVert i) := by
  induction j generalizing i with
  | zero =>
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [← T.hx 0 hj]; exact inArc_x _
    · rw [← T.hy 0 hj]; exact inArc_y _
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 2) with h | h
    · exact (T.step j hj).nested.2.1 _ (ih (by omega) (by omega))
    · obtain rfl : i = j + 1 + 1 := by omega
      rw [← T.hy _ hj]; exact inArc_y _

/-- The vertices of a trace are distinct, `circle:eq-path`. -/
lemma getVert_ne {i j : ℕ} (hij : i < j) (hj : j ≤ T.walk.length) :
    T.walk.getVert i ≠ T.walk.getVert j := by
  intro h
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  cases j with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [← T.hx 0 hj, ← T.hy 0 hj] at h
    exact (T.s 0).adj.ne h
  | succ j =>
    have h1 := T.inArc_of_le (j := j) (i := i) (by omega) (by omega)
    have h2 := (T.step j (by omega)).nested.2.2
    rw [T.hy _ (by omega), ← h] at h2
    exact h2 h1

lemma getVert_inj {i j : ℕ} (hi : i ≤ T.walk.length) (hj : j ≤ T.walk.length)
    (h : T.walk.getVert i = T.walk.getVert j) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd h (T.getVert_ne h' hj)
  · exact h'
  · exact absurd h.symm (T.getVert_ne h' hi)

lemma isPath : T.walk.IsPath :=
  (Walk.IsPath.getVert_injOn_iff _).1 fun _ hi _ hj h => T.getVert_inj hi hj h

lemma x_ne_lst : σ.x ≠ T.lst := by
  have := T.getVert_ne T.pos le_rfl
  simpa using this

lemma snd_eq : T.walk.snd = σ.y := by
  have := T.hy 0 T.pos
  rw [T.s_zero] at this
  exact this.symm

lemma last_y : (T.s (T.walk.length - 1)).y = T.lst := by
  have := T.pos
  rw [T.hy _ (by omega), Nat.sub_add_cancel this, Walk.getVert_length]

lemma last_x : (T.s (T.walk.length - 1)).x = T.walk.penultimate :=
  T.hx _ (by have := T.pos; omega)

/-- Steps are followed as long as they exist. -/
lemma succ_of_step {j : ℕ} (hj : j < T.walk.length) {τ : St G} (h : Step c (T.s j) τ) :
    j + 1 < T.walk.length ∧ T.s (j + 1) = τ := by
  have : j + 1 < T.walk.length := by
    by_contra h'
    obtain rfl : j = T.walk.length - 1 := by omega
    exact T.last _ h
  exact ⟨this, step_right_unique (T.step j this) h⟩

lemma mem_edges_iff {a b : V} : s(a, b) ∈ T.walk.edges ↔
    ∃ j < T.walk.length, ((T.s j).x = a ∧ (T.s j).y = b) ∨ ((T.s j).x = b ∧ (T.s j).y = a) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, h⟩
    have hj' : j < T.walk.length := by simpa using hj
    rw [Walk.getElem_edges, ← T.hx j hj', ← T.hy j hj'] at h
    exact ⟨j, hj', by simpa using h⟩
  · rintro ⟨j, hj, h⟩
    refine ⟨j, by simpa using hj, ?_⟩
    rw [Walk.getElem_edges, ← T.hx j hj, ← T.hy j hj]
    simpa using h

/-- Two copies of the same edge do not lie on one trace. -/
lemma index_unique {i j : ℕ} (hi : i < T.walk.length) (hj : j < T.walk.length)
    (h : ((T.s i).x = (T.s j).x ∧ (T.s i).y = (T.s j).y) ∨
      ((T.s i).x = (T.s j).y ∧ (T.s i).y = (T.s j).x)) : i = j := by
  rw [T.hx i hi, T.hy i hi, T.hx j hj, T.hy j hj] at h
  rcases h with h | h
  · exact T.getVert_inj (by omega) (by omega) h.1
  · have h1 := T.getVert_inj (by omega) (by omega) h.1
    have h2 := T.getVert_inj (by omega) (by omega) h.2
    omega

end Trace

end Circle

end Eppdc
