module

public import Eppdc.Star.Lists

/-!
# Two rows with nested lists

The assignments of case (ii) of `lem:star`: the sources and the targets are divided into two rows,
each row contains one stop, which is the first entry of its list of targets, and the `i`-th source of
a row may be assigned the first `i + 1` entries of the list.

* `NestedRows l r`: the rows and the positions of the sources and of the targets.
* `NestedRows.list`: the allowed values.
* `NestedRows.nonempty`, `NestedRows.connected`: the hypotheses of `flexibleExt_of_lists`.
-/

@[expose] public section

namespace Eppdc.Star

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

/-- Two rows of sources and targets.  The row `b` has `len b` sources, at the positions
`0, …, len b - 1`, and its list of targets consists of a stop at position `0` and of targets at the
positions `1, …, len b - 1`. -/
structure NestedRows (l r : ℕ) where
  /-- the number of the entries of a row -/
  len : Bool → ℕ
  /-- the row of a source -/
  row : Source l r → Bool
  /-- the position of a source in its row -/
  pos : Source l r → ℕ
  /-- the row of a target -/
  row' : Place l r → Bool
  /-- the position of a target in its row -/
  pos' : Place l r → ℕ
  len_pos : ∀ b, 0 < len b
  pos_lt : ∀ x, pos x < len (row x)
  pos_inj : ∀ x x', row x = row x' → pos x = pos x' → x = x'
  pos_surj : ∀ b i, i < len b → ∃ x, row x = b ∧ pos x = i
  pos'_pos : ∀ y, 0 < pos' y
  pos'_lt : ∀ y, pos' y < len (row' y)
  pos'_inj : ∀ y y', row' y = row' y' → pos' y = pos' y' → y = y'
  pos'_surj : ∀ b i, 0 < i → i < len b → ∃ y, row' y = b ∧ pos' y = i

namespace NestedRows

variable {l r : ℕ} (N : NestedRows l r)

/-- The nested lists: a source may be assigned the entries of its row whose position exceeds the
position of the source by at most one. -/
def list (x : Source l r) (a : Place l r ⊕ Unit) : Prop :=
  Sum.elim (fun y => N.row x = N.row' y ∧ N.pos' y ≤ N.pos x + 1) (fun _ => True) a

theorem nonempty : (Allowed N.list).Nonempty := by
  have key : ∀ x, ∃ w : Place l r ⊕ Bool, (N.pos x = 0 ∧ w = Sum.inr (N.row x)) ∨
      ∃ y, w = Sum.inl y ∧ N.row' y = N.row x ∧ N.pos' y = N.pos x := by
    intro x
    rcases Nat.eq_zero_or_pos (N.pos x) with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · obtain ⟨y, h1, h2⟩ := N.pos'_surj (N.row x) (N.pos x) h (N.pos_lt x)
      exact ⟨_, Or.inr ⟨y, rfl, h1, h2⟩⟩
  choose f hf using key
  refine ⟨Equiv.ofBijective f ⟨fun x x' h => ?_, fun w => ?_⟩, fun x => ?_⟩
  · have h1 := hf x
    have h2 := hf x'
    rw [← h] at h2
    rcases h1 with ⟨h1, e1⟩ | ⟨y, e1, h1, h1'⟩ <;> rcases h2 with ⟨h2, e2⟩ | ⟨y', e2, h2, h2'⟩ <;>
      rw [e1] at e2
    · exact N.pos_inj x x' (Sum.inr_injective e2) (h1.trans h2.symm)
    · cases e2
    · cases e2
    · obtain rfl := Sum.inl_injective e2
      exact N.pos_inj x x' (h1.symm.trans h2) (h1'.symm.trans h2')
  · rcases w with y | b
    · obtain ⟨x, h1, h2⟩ := N.pos_surj (N.row' y) (N.pos' y) (N.pos'_lt y)
      refine ⟨x, ?_⟩
      rcases hf x with ⟨h3, -⟩ | ⟨y', e, h3, h4⟩
      · have := N.pos'_pos y; omega
      · rw [e, N.pos'_inj y' y (h3.trans h1) (h4.trans h2)]
    · obtain ⟨x, h1, h2⟩ := N.pos_surj b 0 (N.len_pos b)
      refine ⟨x, ?_⟩
      rcases hf x with ⟨-, e⟩ | ⟨y', -, -, h4⟩
      · rw [e, h1]
      · have := N.pos'_pos y'; omega
  · change N.list x (label (f x))
    rcases hf x with ⟨-, e⟩ | ⟨y', e, h3, h4⟩ <;> rw [e]
    · trivial
    · exact ⟨h3.symm, h4.le.trans (Nat.le_succ _)⟩

variable {N} {σ : Assignment l r}

/-- The entries of the lists that are targets. -/
theorem of_target (hσ : σ ∈ Allowed N.list) {x : Source l r} {y : Place l r} (h : σ x = Sum.inl y) :
    N.row x = N.row' y ∧ N.pos' y ≤ N.pos x + 1 := by
  have := hσ x
  rwa [h] at this

/-- Every row contains a source that is assigned a stop. -/
theorem exists_stop_row (hσ : σ ∈ Allowed N.list) (b : Bool) :
    ∃ x c, N.row x = b ∧ σ x = Sum.inr c := by
  choose f h1 h2 using fun i : Fin (N.len b) => N.pos_surj b i i.2
  choose g h3 h4 using fun i : Fin (N.len b - 1) =>
    N.pos'_surj b (i + 1) (Nat.succ_pos _) (by have := i.2; omega)
  have hf : Function.Injective f := fun i i' e => Fin.ext (by rw [← h2 i, ← h2 i', e])
  obtain ⟨i, c, h⟩ := exists_stop σ hf (g := g)
    (by have := N.len_pos b; simp only [Fintype.card_fin]; omega) (by
      intro i y hy
      have h5 := (of_target hσ hy).1
      rw [h1] at h5
      have h6 := N.pos'_lt y
      have h7 := N.pos'_pos y
      rw [← h5] at h6
      refine ⟨⟨N.pos' y - 1, by omega⟩, N.pos'_inj _ _ ((h3 _).trans h5) ((h4 _).trans ?_)⟩
      simp only; omega)
  exact ⟨f i, c, h1 i, h⟩

/-- Every row contains at most one source that is assigned a stop. -/
theorem stop_unique (hσ : σ ∈ Allowed N.list) {x x' : Source l r} {c c' : Bool}
    (h : N.row x = N.row x') (hx : σ x = Sum.inr c) (hx' : σ x' = Sum.inr c') : x = x' := by
  obtain ⟨z, d, hz, hd⟩ := exists_stop_row hσ (!N.row x)
  have h1 : ∀ {w e}, N.row w = N.row x → σ w = Sum.inr e → e ≠ d := by
    rintro w e hw he rfl
    have : w = z := σ.injective (he.trans hd.symm)
    rw [← this, hw] at hz
    simp at hz
  have h2 := h1 rfl hx
  have h3 := h1 h.symm hx'
  have : c = c' := by revert h2 h3; cases c <;> cases c' <;> cases d <;> simp
  exact σ.injective (by rw [hx, hx', this])

/-- Lemma `lem:lists` for a row: exchanges connect any two sources of a row. -/
theorem connected_row (hσ : σ ∈ Allowed N.list) {x x' : Source l r} (h : N.row x = N.row x') :
    Relation.ReflTransGen (Step N.list σ) x x' := by
  classical
  generalize hb : N.row x = b at h
  choose f h1 h2 using fun i : Fin (N.len b) => N.pos_surj b i i.2
  -- the position of the value of a source
  let q : Place l r ⊕ Bool → ℕ := Sum.elim N.pos' fun _ => 0
  have hq : ∀ i, q (σ (f i)) < N.len b := fun i => by
    rcases hy : σ (f i) with y | c
    · have := N.pos'_lt y
      rwa [← (of_target hσ hy).1, h1] at this
    · exact N.len_pos b
  have hq' : ∀ i, q (σ (f i)) ≤ i + 1 := fun i => by
    rcases hy : σ (f i) with y | c
    · have := (of_target hσ hy).2
      rwa [h2] at this
    · exact Nat.zero_le _
  have hinj : Function.Injective fun i => (⟨q (σ (f i)), hq i⟩ : Fin (N.len b)) := by
    intro i i' e
    have e : q (σ (f i)) = q (σ (f i')) := congrArg Fin.val e
    have : f i = f i' := by
      rcases hy : σ (f i) with y | c <;> rcases hy' : σ (f i') with y' | c' <;>
        rw [hy, hy'] at e
      · have h3 := (of_target hσ hy).1
        have h4 := (of_target hσ hy').1
        rw [h1] at h3 h4
        exact σ.injective (by rw [hy, hy', N.pos'_inj y y' (h3.symm.trans h4) e])
      · exact absurd e (N.pos'_pos y).ne'
      · exact absurd e.symm (N.pos'_pos y').ne'
      · exact stop_unique hσ ((h1 i).trans (h1 i').symm) hy hy'
    exact Fin.ext (by rw [← h2 i, ← h2 i', this])
  let p : Fin (N.len b) ≃ Fin (N.len b) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  have hp : ∀ i, (p i : ℕ) = q (σ (f i)) := fun _ => rfl
  have hpl : p ∈ nestedListsOn (Equiv.refl _) (Equiv.refl _) := hq'
  have hal : ∀ i i' : Fin (N.len b), (p i' : ℕ) ≤ i + 1 → N.list (f i) (label (σ (f i'))) := by
    intro i i' h3
    rw [hp] at h3
    rcases hy : σ (f i') with y | c
    · rw [hy] at h3
      refine ⟨?_, by rw [h2]; exact h3⟩
      exact ((h1 i).trans (h1 i').symm).trans (of_target hσ hy).1
    · trivial
  have key : ∀ {a a' : Fin (N.len b)}, (targetGraph (nestedListsOn (Equiv.refl _) (Equiv.refl _))
      p).Walk a a' → Relation.ReflTransGen (Step N.list σ) (f (p.symm a)) (f (p.symm a')) := by
    intro a a' w
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | @cons a c a' e _ ih =>
      refine Relation.ReflTransGen.head (Or.inr ?_) ih
      have h3 := exchangeable_iff.1 e.2
      have h4 := h3 (p.symm a)
      have h5 := h3 (p.symm c)
      rw [Equiv.trans_apply, Equiv.swap_apply_left] at h4
      rw [Equiv.trans_apply, Equiv.swap_apply_right] at h5
      exact ⟨hal _ _ h4, hal _ _ h5⟩
  have hfx : ∀ z, N.row z = b → ∃ i, f i = z := fun z hz =>
    ⟨⟨N.pos z, hz ▸ N.pos_lt z⟩, N.pos_inj _ _ ((h1 _).trans hz.symm) (h2 _)⟩
  obtain ⟨i, rfl⟩ := hfx x hb
  obtain ⟨i', rfl⟩ := hfx x' h.symm
  obtain ⟨w⟩ := targetGraph_nestedListsOn_preconnected _ _ hpl (p i) (p i')
  simpa using key w

/-- The two rows are connected by their common label, the stop. -/
theorem connected (hσ : σ ∈ Allowed N.list) (x x' : Source l r) :
    Relation.ReflTransGen (Step N.list σ) x x' := by
  obtain ⟨z, c, h1, h2⟩ := exists_stop_row hσ (N.row x)
  obtain ⟨z', c', h1', h2'⟩ := exists_stop_row hσ (N.row x')
  exact ((connected_row hσ h1.symm).tail (step_stop h2 h2')).trans (connected_row hσ h1')

variable {V : Type u} [DecidableEq V] {E : OGraph V} {v : V} {ι : Type*}

/-- Two rows with nested lists, all of whose assignments are admissible, show that the order is
flexible. -/
theorem flexibleExt (N : NestedRows l r) (A : Arrangement E v l r ι)
    (hadm : ∀ σ ∈ Allowed N.list, A.Admissible σ) : A.FlexibleExt :=
  flexibleExt_of_lists A (fun _ => ()) () (fun _ _ _ => rfl) (fun _ _ => rfl) hadm N.nonempty
    (fun _ hσ x x' _ => connected hσ x x') (linkGraph_unit A)

end NestedRows

end Eppdc.Star
