module

public import Eppdc.Star.Nested

/-!
# Star assignments (Lemma `lem:star`)

The order of `E` is flexible for the following arrangements at `v`.  Every case is stated for the
stronger property `Arrangement.FlexibleExt` (`flexibleExt_…`) and for `IsFlexible` (`isFlexible_…`),
and the names ending in `_reverse` are the reversed arrangements.  The place `L_i` is
`Sum.inl (i - 1)` and the place `R_i` is `Sum.inr (i - 1)`.

* (i) `star_equal`: `l = r`.
* (ii) `star_large`: `l, r ≥ 3`; `star_two_three`: `l = 2`, `r = 3` and `R_1` single;
  `star_one_two`: `l = 1`, `r = 2` and `R_1`, `R_2` single.
* (iii) `star_one_double`: `l = 1`, `r = 2`, one of the units fully linked (in the paper with a
  double unit on the right).
* (iv) `star_two_four`: `l = 2`, `r = 4`, a fully linked double unit at `R_3, R_4` (in the paper with
  double units at `L_1, L_2` and `R_1, R_2`).
* (v) `star_three_two`: `l = 3`, `r = 2`, a double unit at `L_2, L_3` (in the paper with a double unit
  at `R_1, R_2`; `L_1` is then single).

`isFlexible_star` is the whole lemma with the hypotheses of the paper (`StarCase`), and
`Arrangement.ofTwo` constructs the arrangement with one unit on each side.
-/

@[expose] public section

namespace Eppdc.Star

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

/-! ### Tools -/

section Tools

variable {l r : ℕ} {κ : Type*}

instance {R : Type*} [DecidableEq R] (ρ : Source l r → R) (ρ' : Place l r → R) (st : R → Prop)
    [DecidablePred st] (x : Source l r) (a : Place l r ⊕ Unit) : Decidable (rowList ρ ρ' st x a) :=
  match a with
  | Sum.inl y => inferInstanceAs (Decidable (ρ x = ρ' y))
  | Sum.inr _ => inferInstanceAs (Decidable (st (ρ x)))

/-- Rows with all bijections that contain a stop are connected with each other. -/
theorem connected_of_stops {R : Type*} {ρ : Source l r → R} {ρ' : Place l r → R} {st : R → Prop}
    {σ : Assignment l r} (hσ : σ ∈ Allowed (rowList ρ ρ' st)) {x x' : Source l r}
    (h : ∃ z c, ρ z = ρ x ∧ σ z = Sum.inr c) (h' : ∃ z c, ρ z = ρ x' ∧ σ z = Sum.inr c) :
    Relation.ReflTransGen (Step (rowList ρ ρ' st) σ) x x' := by
  obtain ⟨z, c, h1, h2⟩ := h
  obtain ⟨z', c', h1', h2'⟩ := h'
  exact ((Relation.ReflTransGen.single (step_of_row hσ h1.symm)).tail (step_stop h2 h2')).tail
    (step_of_row hσ h1')

variable {V : Type u} [DecidableEq V] {E : OGraph V} {v : V} {ι : Type*}

/-- Every main group is adjacent to a group of sources and targets, so it suffices to connect the
latter. -/
theorem linkGraph_preconnected {A : Arrangement E v l r ι} {γ : Source l r ⊕ Place l r → κ} (t₀ : κ)
    (h : ∀ t, (linkGraph A γ).Reachable (Sum.inl t₀) (Sum.inl t)) :
    (linkGraph A γ).Preconnected := by
  have key : ∀ a, (linkGraph A γ).Reachable (Sum.inl t₀) a := by
    rintro (t | j)
    · exact h t
    · obtain ⟨X, rfl⟩ := A.unitAt_surjective j
      exact (h _).trans (linkGraph_target A γ X).reachable
  exact fun a b => (key a).symm.trans (key b)

/-- The property of a place to be fully linked depends only on its unit. -/
theorem Arrangement.IsFull.congr {A : Arrangement E v l r ι} {X Y : Place l r} (h : A.IsFull X)
    (e : A.unitAt X = A.unitAt Y) : A.IsFull Y := by
  unfold Arrangement.IsFull at h ⊢
  rw [← e]; exact h

end Tools

variable {V : Type u} [DecidableEq V] {E : OGraph V} {v : V} {ι : Type*} {l r : ℕ}

/-! ### Case (i) -/

/-- The two rows of case (i): `L_1, …, L_l, v⁺` and `R_1, …, R_r, v⁻`. -/
def equalRow : Source l l → Bool := Sum.elim (Sum.elim (fun _ => true) fun _ => false) id

/-- The two rows of case (i): `R_1^*, …, R_r^*` and `L_1^*, …, L_l^*`. -/
def equalRow' : Place l l → Bool := Sum.elim (fun _ => false) fun _ => true

/-- **Lemma `lem:star` (i)**, with the arms of the unit systems as first parts. -/
theorem flexibleExt_star_equal (A : Arrangement E v l l ι) : A.FlexibleExt := by
  refine flexibleExt_of_lists A (fun _ => ()) () (al := rowList equalRow equalRow' fun _ => True)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (admissible_of_lists ?_ ?_ ?_ ?_)
    ⟨Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _), ?_⟩ (fun σ hσ x x' _ => ?_)
    (linkGraph_unit A)
  · intro i h; cases h
  · intro i h; cases h
  · intro j i h; cases h
  · intro j i h; cases h
  · rintro ((i | i) | b)
    · rfl
    · rfl
    · trivial
  · have hstop : ∀ b, ∃ z c, equalRow z = b ∧ σ z = Sum.inr c := by
      have ht : ∀ {z y}, σ z = Sum.inl y → equalRow z = equalRow' y := fun {z y} h => by
        have := hσ z
        rwa [h] at this
      rintro (_ | _)
      · obtain ⟨a, c, h⟩ := exists_stop σ (α := Option (Fin l)) (β := Fin l)
          (f := fun a => a.elim (Sum.inr false) fun i => Sum.inl (Sum.inr i)) (g := Sum.inl)
          (by rintro (_ | i) (_ | j) h <;> simp_all) (by simp) (by
            intro a y h
            have := ht h
            rcases y with y | y
            · exact ⟨y, rfl⟩
            · rcases a with _ | i <;> cases this)
        exact ⟨_, c, by rcases a with _ | i <;> rfl, h⟩
      · obtain ⟨a, c, h⟩ := exists_stop σ (α := Option (Fin l)) (β := Fin l)
          (f := fun a => a.elim (Sum.inr true) fun i => Sum.inl (Sum.inl i)) (g := Sum.inr)
          (by rintro (_ | i) (_ | j) h <;> simp_all) (by simp) (by
            intro a y h
            have := ht h
            rcases y with y | y
            · rcases a with _ | i <;> cases this
            · exact ⟨y, rfl⟩)
        exact ⟨_, c, by rcases a with _ | i <;> rfl, h⟩
    exact connected_of_stops hσ (hstop _) (hstop _)

/-- **Lemma `lem:star` (i).**  An order with an arrangement at `v` that has as many places on the
left as on the right is flexible.  (The case without places is included.) -/
theorem isFlexible_star_equal (A : Arrangement E v l l ι) : IsFlexible E :=
  (flexibleExt_star_equal A).isFlexible

/-! ### Case (ii) -/

/-- The rows of case (ii) for `l, r ≥ 3`.  The row `true` has the sources
`v⁺, L_l, L_{l-1}, …, L_1` and the list `•, R_r^*, R_{r-1}^*, R_{r-2}^*, L_l^*, …, L_4^*`; the row
`false` has the sources `v⁻, R_1, …, R_r` and the list
`•, L_1^*, L_2^*, L_3^*, R_1^*, …, R_{r-3}^*`. -/
def largeRows (hl : 3 ≤ l) (hr : 3 ≤ r) : NestedRows l r where
  len b := if b then l + 1 else r + 1
  row := Sum.elim (Sum.elim (fun _ => true) fun _ => false) id
  pos := Sum.elim (Sum.elim (fun i => l - i) fun i => i + 1) fun _ => 0
  row' := Sum.elim (fun i => decide (3 ≤ (i : ℕ))) fun i => decide (r ≤ (i : ℕ) + 3)
  pos' := Sum.elim (fun i => if (i : ℕ) < 3 then i + 1 else l + 3 - i)
    fun i => if (i : ℕ) + 3 < r then i + 4 else r - i
  len_pos b := by split <;> omega
  pos_lt := by
    rintro ((i | i) | (_ | _)) <;> simp
  pos_inj := by
    rintro ((i | i) | (_ | _)) ((j | j) | (_ | _)) h1 h2 <;>
      simp only [Sum.elim_inl, Sum.elim_inr, id, reduceCtorEq] at h1 h2 ⊢ <;>
      first
        | (have := i.2; have := j.2; congr 2; exact Fin.ext (by omega))
        | (exfalso; have := i.2; omega)
        | (exfalso; have := j.2; omega)
  pos_surj := by
    rintro (_ | _) i hi
    · simp only [Bool.false_eq_true, ite_false] at hi
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact ⟨Sum.inr false, rfl, rfl⟩
      · exact ⟨Sum.inl (Sum.inr ⟨i - 1, by omega⟩), rfl, by simp; omega⟩
    · simp only [ite_true] at hi
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact ⟨Sum.inr true, rfl, rfl⟩
      · exact ⟨Sum.inl (Sum.inl ⟨l - i, by omega⟩), rfl, by simp; omega⟩
  pos'_pos := by
    rintro (i | i) <;> have := i.2 <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split <;> omega
  pos'_lt := by
    rintro (i | i) <;> have := i.2 <;>
      simp only [Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq] <;> split <;> split <;> omega
  pos'_inj := by
    rintro (i | i) (j | j) h1 h2 <;> have := i.2 <;> have := j.2 <;>
      simp only [Sum.elim_inl, Sum.elim_inr, decide_eq_decide] at h1 h2 <;>
      split at h2 <;> split at h2 <;>
      first
        | (exfalso; omega)
        | (congr 1; exact Fin.ext (by omega))
  pos'_surj := by
    rintro (_ | _) i h0 hi
    · simp only [Bool.false_eq_true, ite_false] at hi
      by_cases h : i < 4
      · refine ⟨Sum.inl ⟨i - 1, by omega⟩, by simp; omega, ?_⟩
        simp only [Sum.elim_inl]; split <;> omega
      · refine ⟨Sum.inr ⟨i - 4, by omega⟩, by simp; omega, ?_⟩
        simp only [Sum.elim_inr]; split <;> omega
    · simp only [ite_true] at hi
      by_cases h : i < 4
      · refine ⟨Sum.inr ⟨r - i, by omega⟩, by simp; omega, ?_⟩
        simp only [Sum.elim_inr]; split <;> omega
      · refine ⟨Sum.inl ⟨l + 3 - i, by omega⟩, by simp; omega, ?_⟩
        simp only [Sum.elim_inl]; split <;> omega

/-- **Lemma `lem:star` (ii), `l, r ≥ 3`**, with the arms of the unit systems as first parts. -/
theorem flexibleExt_star_large (A : Arrangement E v l r ι) (hl : 3 ≤ l) (hr : 3 ≤ r) :
    A.FlexibleExt := by
  refine (largeRows hl hr).flexibleExt A (admissible_of_lists ?_ ?_ ?_ ?_)
  · rintro i ⟨h1, h2⟩
    have := i.2
    simp only [largeRows, Sum.elim_inl, Sum.elim_inr, id, eq_comm (a := true),
      decide_eq_true_eq] at h1 h2
    split at h2 <;> omega
  · rintro i ⟨h1, h2⟩
    have := i.2
    simp only [largeRows, Sum.elim_inr, id, eq_comm (a := false),
      decide_eq_false_iff_not] at h1 h2
    split at h2 <;> omega
  · rintro j i ⟨h1, h2⟩
    have := i.2
    simp only [largeRows, Sum.elim_inl, Sum.elim_inr, eq_comm (a := false),
      decide_eq_false_iff_not] at h1 h2
    have h3 : (i : ℕ) + 2 ≤ j := by split at h2 <;> omega
    exact ⟨by rw [Fin.lt_def]; omega, A.unitAt_right_ne h3⟩
  · rintro j i ⟨h1, h2⟩
    have := i.2
    have := j.2
    simp only [largeRows, Sum.elim_inl, eq_comm (a := true), decide_eq_true_eq] at h1 h2
    have h3 : (j : ℕ) + 2 ≤ i := by split at h2 <;> omega
    exact ⟨by rw [Fin.lt_def]; omega, (A.unitAt_left_ne h3).symm⟩

/-- **Lemma `lem:star` (ii), first arrangement.**  An order with an arrangement at `v` that has at
least three places on each side is flexible.  (This arrangement is its own reverse.) -/
theorem isFlexible_star_large (A : Arrangement E v l r ι) (hl : 3 ≤ l) (hr : 3 ≤ r) :
    IsFlexible E := (flexibleExt_star_large A hl hr).isFlexible

/-- The rows of case (ii) for `l = 2`, `r = 3`: `v⁺, L_2, L_1` with the list `•, R_3^*, R_2^*`, and
`v⁻, R_1, R_2, R_3` with the list `•, L_1^*, L_2^*, R_1^*`. -/
def twoThreeRows : NestedRows 2 3 where
  len b := if b then 3 else 4
  row := Sum.elim (Sum.elim (fun _ => true) fun _ => false) id
  pos := Sum.elim (Sum.elim ![2, 1] ![1, 2, 3]) fun _ => 0
  row' := Sum.elim (fun _ => false) ![false, true, true]
  pos' := Sum.elim ![1, 2] ![3, 2, 1]
  len_pos := by decide
  pos_lt := by decide
  pos_inj := by decide
  pos_surj := by decide
  pos'_pos := by decide
  pos'_lt := by decide
  pos'_inj := by decide
  pos'_surj b i h h' := by
    revert h; revert i b; decide

/-- **Lemma `lem:star` (ii), `l = 2`, `r = 3`**, with the arms of the unit systems as first parts. -/
theorem flexibleExt_star_two_three (A : Arrangement E v 2 3 ι) (h : A.IsSingle (Sum.inr 0)) :
    A.FlexibleExt := by
  refine twoThreeRows.flexibleExt A (admissible_of_lists ?_ ?_ ?_ ?_)
  · rintro i ⟨h1, -⟩; cases h1
  · have : ∀ i : Fin 3, ¬ (twoThreeRows.row (Sum.inr false) = twoThreeRows.row' (Sum.inr i) ∧
        twoThreeRows.pos' (Sum.inr i) ≤ twoThreeRows.pos (Sum.inr false) + 1) := by decide
    exact this
  · have : ∀ j i : Fin 3, (twoThreeRows.row (Sum.inl (Sum.inr j)) = twoThreeRows.row' (Sum.inr i) ∧
        twoThreeRows.pos' (Sum.inr i) ≤ twoThreeRows.pos (Sum.inl (Sum.inr j)) + 1) →
        i = 0 ∧ i < j := by decide
    intro j i h'
    obtain ⟨rfl, h2⟩ := this j i h'
    exact ⟨h2, h.unitAt_ne fun e => h2.ne (Sum.inr_injective e)⟩
  · rintro j i ⟨h1, -⟩; cases h1

/-- **Lemma `lem:star` (ii), second arrangement.**  An order with an arrangement at `v` with `l = 2`,
`r = 3` in which the place `R_1` is single is flexible. -/
theorem isFlexible_star_two_three (A : Arrangement E v 2 3 ι) (h : A.IsSingle (Sum.inr 0)) :
    IsFlexible E := (flexibleExt_star_two_three A h).isFlexible

/-- The rows of case (ii) for `l = 1`, `r = 2`: `v⁻, R_1` with the list `•, L_1^*`, and
`R_2, L_1, v⁺` with the list `•, R_1^*, R_2^*`. -/
def oneTwoRows : NestedRows 1 2 where
  len b := if b then 3 else 2
  row := Sum.elim (Sum.elim (fun _ => true) ![false, true]) id
  pos := Sum.elim (Sum.elim ![1] ![1, 0]) fun b => if b then 2 else 0
  row' := Sum.elim (fun _ => false) fun _ => true
  pos' := Sum.elim ![1] ![1, 2]
  len_pos := by decide
  pos_lt := by decide
  pos_inj := by decide
  pos_surj := by decide
  pos'_pos := by decide
  pos'_lt := by decide
  pos'_inj := by decide
  pos'_surj b i h h' := by
    revert h; revert i b; decide

/-- **Lemma `lem:star` (ii), `l = 1`, `r = 2`**, with the arms of the unit systems as first parts.
(If `R_1` is single, then so is `R_2`.) -/
theorem flexibleExt_star_one_two (A : Arrangement E v 1 2 ι) (h : A.IsSingle (Sum.inr 0)) :
    A.FlexibleExt := by
  refine oneTwoRows.flexibleExt A (admissible_of_lists ?_ ?_ ?_ ?_)
  · rintro i ⟨h1, -⟩; cases h1
  · rintro i ⟨h1, -⟩; cases h1
  · have : ∀ j i : Fin 2, (oneTwoRows.row (Sum.inl (Sum.inr j)) = oneTwoRows.row' (Sum.inr i) ∧
        oneTwoRows.pos' (Sum.inr i) ≤ oneTwoRows.pos (Sum.inl (Sum.inr j)) + 1) →
        i = 0 ∧ i < j := by decide
    intro j i h'
    obtain ⟨rfl, h2⟩ := this j i h'
    exact ⟨h2, h.unitAt_ne fun e => h2.ne (Sum.inr_injective e)⟩
  · rintro j i ⟨h1, -⟩; cases h1

/-- **Lemma `lem:star` (ii), third arrangement.**  An order with an arrangement at `v` with `l = 1`,
`r = 2` in which `R_1` and `R_2` are single is flexible.  (It suffices to assume that `R_1` is
single, because a double unit would occupy both places on the right.) -/
theorem isFlexible_star_one_two (A : Arrangement E v 1 2 ι) (h : A.IsSingle (Sum.inr 0)) :
    IsFlexible E := (flexibleExt_star_one_two A h).isFlexible

/-! ### Case (iii) -/

/-- The groups of case (iii): `L_1, v⁺` (`false`) and `R_1, R_2, v⁻` (`true`). -/
def oneDoubleRow : Source 1 2 → Bool := Sum.elim (Sum.elim (fun _ => false) fun _ => true) Bool.not

/-- The groups of case (iii): `R_1^*, R_2^*` (`false`) and `L_1^*` (`true`). -/
def oneDoubleRow' : Place 1 2 → Bool := Sum.elim (fun _ => true) fun _ => false

/-- An assignment of case (iii). -/
def oneDoubleFun : Source 1 2 → Place 1 2 ⊕ Bool :=
  Sum.elim (Sum.elim ![Sum.inl (Sum.inr 0)] ![Sum.inl (Sum.inl 0), Sum.inr false])
    fun b => if b then Sum.inl (Sum.inr 1) else Sum.inr true

/-- **Lemma `lem:star` (iii)**, with the arms of the unit systems as first parts. -/
theorem flexibleExt_star_one_double (A : Arrangement E v 1 2 ι) {X : Place 1 2} (hf : A.IsFull X) :
    A.FlexibleExt := by
  refine flexibleExt_of_lists A (Sum.elim oneDoubleRow oneDoubleRow') true
    (al := rowList oneDoubleRow oneDoubleRow' fun b => b = true) (fun _ _ h => h) (fun _ h => h)
    (admissible_of_lists ?_ ?_ ?_ ?_)
    ⟨Equiv.ofBijective oneDoubleFun (by decide), ?_⟩
    (fun σ hσ x x' hx => Relation.ReflTransGen.single (step_of_row hσ hx))
    (linkGraph_preconnected false ?_)
  · intro i h; cases h
  · intro i h; cases h
  · intro j i h; cases h
  · intro j i h; cases h
  · have : ∀ x, rowList oneDoubleRow oneDoubleRow' (fun b => b = true) x (label (oneDoubleFun x)) := by
      decide
    exact this
  · -- the main group of the fully linked unit is linked to both groups
    have e1 := (linkGraph_target A (Sum.elim oneDoubleRow oneDoubleRow') X).reachable
    have e2 := (linkGraph_source A (Sum.elim oneDoubleRow oneDoubleRow') hf).reachable
    rintro (_ | _)
    · exact SimpleGraph.Reachable.refl _
    · rcases X with X | X
      · exact e2.trans e1.symm
      · exact e1.trans e2.symm

/-- **Lemma `lem:star` (iii).**  An order with an arrangement at `v` with `l = 1`, `r = 2` in which
at least one unit is fully linked is flexible.  (The hypothesis of the paper that the two places on
the right belong to one double unit is not needed.) -/
theorem isFlexible_star_one_double (A : Arrangement E v 1 2 ι) {X : Place 1 2} (hf : A.IsFull X) :
    IsFlexible E := (flexibleExt_star_one_double A hf).isFlexible

/-! ### Case (iv) -/

/-- The groups of the sources in case (iv): `R_4` (`0`), `L_1, L_2, v⁺` (`1`) and `R_1, R_2, R_3, v⁻`
(`2`). -/
def twoFourRow : Source 2 4 → Fin 3 :=
  Sum.elim (Sum.elim (fun _ => 1) ![2, 2, 2, 0]) fun b => if b then 1 else 2

/-- The groups of the targets in case (iv): `R_1^*` (`0`), `R_2^*, R_3^*, R_4^*` (`1`) and
`L_1^*, L_2^*` (`2`). -/
def twoFourRow' : Place 2 4 → Fin 3 := Sum.elim (fun _ => 2) ![0, 1, 1, 1]

/-- An assignment of case (iv). -/
def twoFourFun : Source 2 4 → Place 2 4 ⊕ Bool :=
  Sum.elim (Sum.elim ![Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 2)]
    ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inr false, Sum.inl (Sum.inr 0)])
    fun b => if b then Sum.inl (Sum.inr 3) else Sum.inr true

/-- **Lemma `lem:star` (iv)**, with the arms of the unit systems as first parts. -/
theorem flexibleExt_star_two_four (A : Arrangement E v 2 4 ι)
    (h : A.unitAt (Sum.inr 2) = A.unitAt (Sum.inr 3)) (hf : A.IsFull (Sum.inr 2)) :
    A.FlexibleExt := by
  refine flexibleExt_of_lists A (Sum.elim twoFourRow twoFourRow') 2
    (al := rowList twoFourRow twoFourRow' fun b => b = 2) (fun _ _ h => h) (fun _ h => h)
    (admissible_of_lists ?_ ?_ ?_ ?_)
    ⟨Equiv.ofBijective twoFourFun (by decide), ?_⟩
    (fun σ hσ x x' hx => Relation.ReflTransGen.single (step_of_row hσ hx))
    (linkGraph_preconnected 1 ?_)
  · decide
  · decide
  · have : ∀ j i : Fin 4, rowList twoFourRow twoFourRow' (fun b => b = 2) (Sum.inl (Sum.inr j))
        (Sum.inl (Sum.inr i)) → i < j ∧ (i : ℕ) + 2 ≤ j := by decide
    exact fun j i h' => ⟨(this j i h').1, A.unitAt_right_ne (this j i h').2⟩
  · have : ∀ j i : Fin 2, ¬ rowList twoFourRow twoFourRow' (fun b => b = 2) (Sum.inl (Sum.inl j))
        (Sum.inl (Sum.inl i)) := by decide
    exact fun j i h' => absurd h' (this j i)
  · have : ∀ x, rowList twoFourRow twoFourRow' (fun b => b = 2) x (label (twoFourFun x)) := by
      decide
    exact this
  · -- the main group of the unit at `R_3, R_4` is linked to all three groups
    have e1 := (linkGraph_target A (Sum.elim twoFourRow twoFourRow') (Sum.inr 2)).reachable
    have e2 := (linkGraph_source A (Sum.elim twoFourRow twoFourRow') hf).reachable
    have e3 := (linkGraph_source A (Sum.elim twoFourRow twoFourRow') (hf.congr h)).reachable
    rw [← h] at e3
    intro t
    fin_cases t
    · exact e1.trans e3.symm
    · exact SimpleGraph.Reachable.refl _
    · exact e1.trans e2.symm

/-- **Lemma `lem:star` (iv).**  An order with an arrangement at `v` with `l = 2`, `r = 4` in which
`R_3, R_4` belong to a fully linked double unit is flexible.  (The hypothesis of the paper that
`L_1, L_2` and `R_1, R_2` belong to double units is not needed.) -/
theorem isFlexible_star_two_four (A : Arrangement E v 2 4 ι)
    (h : A.unitAt (Sum.inr 2) = A.unitAt (Sum.inr 3)) (hf : A.IsFull (Sum.inr 2)) :
    IsFlexible E := (flexibleExt_star_two_four A h hf).isFlexible

/-! ### Case (v) -/

/-- The rows of the sources in case (v): `L_1` (`0`), `L_2, L_3, v⁺` (`1`) and `R_1, R_2, v⁻`
(`2`). -/
def threeTwoRow : Source 3 2 → Fin 3 :=
  Sum.elim (Sum.elim ![0, 1, 1] fun _ => 2) fun b => if b then 1 else 2

/-- The rows of the targets in case (v): `L_2^*` (`0`), `R_1^*, R_2^*` (`1`) and `L_1^*, L_3^*`
(`2`). -/
def threeTwoRow' : Place 3 2 → Fin 3 := Sum.elim ![2, 0, 2] fun _ => 1

/-- The groups of case (v): the first group is the row `0`, the second one consists of the rows `1`
and `2`. -/
def threeTwoGroup : Source 3 2 ⊕ Place 3 2 → Bool :=
  Sum.elim (fun x => decide (threeTwoRow x ≠ 0)) fun y => decide (threeTwoRow' y ≠ 0)

/-- An assignment of case (v). -/
def threeTwoFun : Source 3 2 → Place 3 2 ⊕ Bool :=
  Sum.elim (Sum.elim ![Sum.inl (Sum.inl 1), Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1)]
    ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 2)]) Sum.inr

/-- **Lemma `lem:star` (v)**, with the arms of the unit systems as first parts. -/
theorem flexibleExt_star_three_two (A : Arrangement E v 3 2 ι)
    (h : A.unitAt (Sum.inl 1) = A.unitAt (Sum.inl 2)) : A.FlexibleExt := by
  refine flexibleExt_of_lists A threeTwoGroup true
    (al := rowList threeTwoRow threeTwoRow' fun t => t ≠ 0) (by decide) (by decide)
    (admissible_of_lists ?_ ?_ ?_ ?_)
    ⟨Equiv.ofBijective threeTwoFun (by decide), ?_⟩ (fun σ hσ x x' hx => ?_)
    (linkGraph_preconnected false ?_)
  · decide
  · decide
  · have : ∀ j i : Fin 2, ¬ rowList threeTwoRow threeTwoRow' (fun t => t ≠ 0) (Sum.inl (Sum.inr j))
        (Sum.inl (Sum.inr i)) := by decide
    exact fun j i h' => absurd h' (this j i)
  · have : ∀ j i : Fin 3, rowList threeTwoRow threeTwoRow' (fun t => t ≠ 0) (Sum.inl (Sum.inl j))
        (Sum.inl (Sum.inl i)) → j = 0 ∧ i = 1 := by decide
    intro j i h'
    obtain ⟨rfl, rfl⟩ := this j i h'
    exact ⟨by decide, (A.unitAt_ne_of_double (by decide) h (by decide) (by decide)).symm⟩
  · have : ∀ x, rowList threeTwoRow threeTwoRow' (fun t => t ≠ 0) x (label (threeTwoFun x)) := by
      decide
    exact this
  · by_cases hr : threeTwoRow x = threeTwoRow x'
    · exact Relation.ReflTransGen.single (step_of_row hσ hr)
    · have ht : ∀ {z y}, σ z = Sum.inl y → threeTwoRow z = threeTwoRow' y := fun {z y} h => by
        have := hσ z
        rwa [h] at this
      -- each of the rows `1` and `2` contains a source that is assigned a stop
      have h1 : ∃ z c, threeTwoRow z = 1 ∧ σ z = Sum.inr c := by
        obtain ⟨a, c, h⟩ := exists_stop σ (α := Fin 3) (β := Fin 2)
          (f := ![Sum.inl (Sum.inl 1), Sum.inl (Sum.inl 2), Sum.inr true]) (g := Sum.inr)
          (by decide) (by decide) (by
            have : ∀ (a : Fin 3) (y : Place 3 2), threeTwoRow ((![Sum.inl (Sum.inl 1),
              Sum.inl (Sum.inl 2), Sum.inr true] : Fin 3 → Source 3 2) a) = threeTwoRow' y →
              ∃ b, Sum.inr b = y := by decide
            exact fun a y h => this a y (ht h))
        exact ⟨_, c, (by decide : ∀ a : Fin 3, threeTwoRow ((![Sum.inl (Sum.inl 1),
          Sum.inl (Sum.inl 2), Sum.inr true] : Fin 3 → Source 3 2) a) = 1) a, h⟩
      have h2 : ∃ z c, threeTwoRow z = 2 ∧ σ z = Sum.inr c := by
        obtain ⟨a, c, h⟩ := exists_stop σ (α := Fin 3) (β := Fin 2)
          (f := ![Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1), Sum.inr false])
          (g := ![Sum.inl 0, Sum.inl 2]) (by decide) (by decide) (by
            have : ∀ (a : Fin 3) (y : Place 3 2), threeTwoRow ((![Sum.inl (Sum.inr 0),
              Sum.inl (Sum.inr 1), Sum.inr false] : Fin 3 → Source 3 2) a) = threeTwoRow' y →
              ∃ b, (![Sum.inl 0, Sum.inl 2] : Fin 2 → Place 3 2) b = y := by decide
            exact fun a y h => this a y (ht h))
        exact ⟨_, c, (by decide : ∀ a : Fin 3, threeTwoRow ((![Sum.inl (Sum.inr 0),
          Sum.inl (Sum.inr 1), Sum.inr false] : Fin 3 → Source 3 2) a) = 2) a, h⟩
      have h3 : ∀ t : Fin 3, t ≠ 0 → ∃ z c, threeTwoRow z = t ∧ σ z = Sum.inr c := by
        intro t ht
        fin_cases t
        · exact absurd rfl ht
        · exact h1
        · exact h2
      have h4 : threeTwoRow x ≠ 0 ∧ threeTwoRow x' ≠ 0 := by
        have h5 : (threeTwoRow x ≠ 0) ↔ threeTwoRow x' ≠ 0 := decide_eq_decide.1 hx
        by_cases h0 : threeTwoRow x = 0
        · have h6 : threeTwoRow x' = 0 := by
            by_contra h6; exact h5.2 h6 h0
          exact absurd (h0.trans h6.symm) hr
        · exact ⟨h0, h5.1 h0⟩
      exact connected_of_stops hσ (h3 _ h4.1) (h3 _ h4.2)
  · -- the main group of the unit at `L_2, L_3` is linked to both groups
    have e1 := (linkGraph_target A threeTwoGroup (Sum.inl 1)).reachable
    have e2 := (linkGraph_target A threeTwoGroup (Sum.inl 2)).reachable
    rw [← h] at e2
    rintro (_ | _)
    · exact SimpleGraph.Reachable.refl _
    · exact e1.trans e2.symm

/-- **Lemma `lem:star` (v).**  An order with an arrangement at `v` with `l = 3`, `r = 2` in which
`L_2, L_3` belong to a double unit is flexible.  (Then `L_1` is single.  The hypothesis of the paper
that `R_1, R_2` belong to a double unit is not needed.) -/
theorem isFlexible_star_three_two (A : Arrangement E v 3 2 ι)
    (h : A.unitAt (Sum.inl 1) = A.unitAt (Sum.inl 2)) : IsFlexible E :=
  (flexibleExt_star_three_two A h).isFlexible

/-! ### The reversed arrangements -/

/-- **Lemma `lem:star` (ii), second arrangement reversed**: `l = 3`, `r = 2` and `L_3` is single. -/
theorem flexibleExt_star_two_three_reverse (A : Arrangement E v 3 2 ι)
    (h : A.IsSingle (Sum.inl 2)) : A.FlexibleExt :=
  A.flexibleExt_of_reverse (flexibleExt_star_two_three A.reverse h)

/-- **Lemma `lem:star` (ii), second arrangement reversed**: `l = 3`, `r = 2` and `L_3` is single. -/
theorem isFlexible_star_two_three_reverse (A : Arrangement E v 3 2 ι)
    (h : A.IsSingle (Sum.inl 2)) : IsFlexible E := (flexibleExt_star_two_three_reverse A h).isFlexible

/-- **Lemma `lem:star` (ii), third arrangement reversed**: `l = 2`, `r = 1` and `L_1`, `L_2` are
single; it suffices to assume this of `L_2`. -/
theorem flexibleExt_star_one_two_reverse (A : Arrangement E v 2 1 ι)
    (h : A.IsSingle (Sum.inl 1)) : A.FlexibleExt :=
  A.flexibleExt_of_reverse (flexibleExt_star_one_two A.reverse h)

/-- **Lemma `lem:star` (ii), third arrangement reversed**: `l = 2`, `r = 1` and `L_1`, `L_2` are
single; it suffices to assume this of `L_2`. -/
theorem isFlexible_star_one_two_reverse (A : Arrangement E v 2 1 ι)
    (h : A.IsSingle (Sum.inl 1)) : IsFlexible E := (flexibleExt_star_one_two_reverse A h).isFlexible

/-- **Lemma `lem:star` (iii) reversed**: `l = 2`, `r = 1`, and at least one unit is fully linked (the
paper also assumes that `L_1`, `L_2` belong to one double unit). -/
theorem flexibleExt_star_one_double_reverse (A : Arrangement E v 2 1 ι) {X : Place 2 1}
    (hf : A.IsFull X) : A.FlexibleExt :=
  A.flexibleExt_of_reverse (flexibleExt_star_one_double A.reverse (X := (Arrangement.revPlace 2 1).symm X)
    (Arrangement.IsFull.reverse (by rw [Equiv.apply_symm_apply]; exact hf)))

/-- **Lemma `lem:star` (iii) reversed**: `l = 2`, `r = 1`, and at least one unit is fully linked (the
paper also assumes that `L_1`, `L_2` belong to one double unit). -/
theorem isFlexible_star_one_double_reverse (A : Arrangement E v 2 1 ι) {X : Place 2 1}
    (hf : A.IsFull X) : IsFlexible E := (flexibleExt_star_one_double_reverse A hf).isFlexible

/-- **Lemma `lem:star` (iv) reversed**: `l = 4`, `r = 2`, and `L_1, L_2` belong to a fully linked double
unit (the paper also assumes that `L_3, L_4` and `R_1, R_2` belong to double units). -/
theorem flexibleExt_star_two_four_reverse (A : Arrangement E v 4 2 ι)
    (h : A.unitAt (Sum.inl 0) = A.unitAt (Sum.inl 1)) (hf : A.IsFull (Sum.inl 0)) :
    A.FlexibleExt :=
  A.flexibleExt_of_reverse (flexibleExt_star_two_four A.reverse h.symm
    (Arrangement.IsFull.reverse (X := Sum.inr 2) (hf.congr h)))

/-- **Lemma `lem:star` (iv) reversed**: `l = 4`, `r = 2`, and `L_1, L_2` belong to a fully linked double
unit (the paper also assumes that `L_3, L_4` and `R_1, R_2` belong to double units). -/
theorem isFlexible_star_two_four_reverse (A : Arrangement E v 4 2 ι)
    (h : A.unitAt (Sum.inl 0) = A.unitAt (Sum.inl 1)) (hf : A.IsFull (Sum.inl 0)) :
    IsFlexible E := (flexibleExt_star_two_four_reverse A h hf).isFlexible

/-- **Lemma `lem:star` (v) reversed**: `l = 2`, `r = 3`, and `R_1, R_2` belong to a double unit; then
`R_3` is single (the paper also assumes that `L_1, L_2` belong to a double unit). -/
theorem flexibleExt_star_three_two_reverse (A : Arrangement E v 2 3 ι)
    (h : A.unitAt (Sum.inr 0) = A.unitAt (Sum.inr 1)) : A.FlexibleExt :=
  A.flexibleExt_of_reverse (flexibleExt_star_three_two A.reverse h.symm)

/-- **Lemma `lem:star` (v) reversed**: `l = 2`, `r = 3`, and `R_1, R_2` belong to a double unit; then
`R_3` is single (the paper also assumes that `L_1, L_2` belong to a double unit). -/
theorem isFlexible_star_three_two_reverse (A : Arrangement E v 2 3 ι)
    (h : A.unitAt (Sum.inr 0) = A.unitAt (Sum.inr 1)) : IsFlexible E :=
  (flexibleExt_star_three_two_reverse A h).isFlexible

/-! ### The lemma in the form of the paper -/

/-- The five cases of Lemma `lem:star` with the hypotheses of the paper. -/
inductive StarCase {E : OGraph V} : ∀ {l r : ℕ}, Arrangement E v l r ι → Prop
  /-- (i) -/
  | equal {l : ℕ} (A : Arrangement E v l l ι) : 1 ≤ l → StarCase A
  /-- (ii), `l, r ≥ 3` -/
  | large {l r : ℕ} (A : Arrangement E v l r ι) : 3 ≤ l → 3 ≤ r → StarCase A
  /-- (ii), `l = 2`, `r = 3` and `R_1` is single -/
  | twoThree (A : Arrangement E v 2 3 ι) : A.IsSingle (Sum.inr 0) → StarCase A
  /-- (ii), `l = 1`, `r = 2` and `R_1`, `R_2` are single -/
  | oneTwo (A : Arrangement E v 1 2 ι) : A.IsSingle (Sum.inr 0) → A.IsSingle (Sum.inr 1) → StarCase A
  /-- (iii) -/
  | oneDouble (A : Arrangement E v 1 2 ι) : A.unitAt (Sum.inr 0) = A.unitAt (Sum.inr 1) →
      A.IsFull (Sum.inl 0) ∨ A.IsFull (Sum.inr 0) → StarCase A
  /-- (iv) -/
  | twoFour (A : Arrangement E v 2 4 ι) : A.unitAt (Sum.inl 0) = A.unitAt (Sum.inl 1) →
      A.unitAt (Sum.inr 0) = A.unitAt (Sum.inr 1) → A.unitAt (Sum.inr 2) = A.unitAt (Sum.inr 3) →
      A.IsFull (Sum.inr 2) → StarCase A
  /-- (v) -/
  | threeTwo (A : Arrangement E v 3 2 ι) : A.IsSingle (Sum.inl 0) →
      A.unitAt (Sum.inl 1) = A.unitAt (Sum.inl 2) → A.unitAt (Sum.inr 0) = A.unitAt (Sum.inr 1) →
      StarCase A

/-- The cases of `lem:star`, with the arms of the unit systems as first parts. -/
theorem StarCase.flexibleExt {A : Arrangement E v l r ι} (h : StarCase A) : A.FlexibleExt := by
  cases h with
  | equal B _ => exact flexibleExt_star_equal B
  | large _ h1 h2 => exact flexibleExt_star_large A h1 h2
  | twoThree B h => exact flexibleExt_star_two_three B h
  | oneTwo B h _ => exact flexibleExt_star_one_two B h
  | oneDouble B _ h => exact h.elim (flexibleExt_star_one_double B) (flexibleExt_star_one_double B)
  | twoFour B _ _ h1 h2 => exact flexibleExt_star_two_four B h1 h2
  | threeTwo B _ h _ => exact flexibleExt_star_three_two B h

/-- **Lemma `lem:star` (Star assignments).**  The order of `E` is flexible if an arrangement at `v` or
its reverse satisfies the hypotheses of one of the cases (i)-(v) of the paper. -/
theorem isFlexible_star (A : Arrangement E v l r ι) (h : StarCase A ∨ StarCase A.reverse) :
    IsFlexible E :=
  h.elim (fun h => h.flexibleExt.isFlexible)
    fun h => (A.flexibleExt_of_reverse h.flexibleExt).isFlexible

/-! ### One unit on each side -/

/-- The arrangement at `v` with one unit on `D₁, v` and one unit on `v, D₂`, whose places are numbered
by the departures of the units. -/
def Arrangement.ofTwo {D₁ D₂ : Finset V} {k₁ k₂ : ℕ} (hv : v ∈ E.verts)
    (hD₁ : D₁.Nonempty) (hD₂ : D₂.Nonempty)
    (hcover : ∀ x, x ∈ E.verts ↔ x = v ∨ x ∈ D₁ ∨ x ∈ D₂)
    (hleft : ∀ x ∈ D₁, E.rank x < E.rank v) (hright : ∀ x ∈ D₂, E.rank v < E.rank x)
    (hedge : ∀ x ∈ D₁, ∀ y ∈ D₂, ¬ E.graph.Adj x y)
    (h₁ : k₁ = 1 ∨ k₁ = 2) (h₂ : k₂ = 1 ∨ k₂ = 2)
    {𝔘₁ : Set (Start V ⊕ Fin k₁ → List V)} {𝔘₂ : Set (Start V ⊕ Fin k₂ → List V)}
    (hs₁ : insert v D₁ ⊆ E.verts) (hs₂ : insert v D₂ ⊆ E.verts)
    (hU₁ : UnitOn (E.sub (insert v D₁) hs₁) v k₁ 𝔘₁)
    (hU₂ : UnitOn (E.sub (insert v D₂) hs₂) v k₂ 𝔘₂) : Arrangement E v k₁ k₂ Bool where
  center_mem := hv
  part b := match b with
    | false => D₁
    | true => D₂
  part_nonempty := by rintro (_ | _) <;> assumption
  center_notMem := by
    rintro (_ | _) h
    · exact (hleft v h).false
    · exact (hright v h).false
  cover x := by rw [hcover]; simp
  part_disjoint := by
    rintro (_ | _) (_ | _) x h h'
    · rfl
    · exact absurd (hleft x h) (hright x h').not_gt
    · exact absurd (hleft x h') (hright x h).not_gt
    · rfl
  no_edge := by
    rintro (_ | _) (_ | _) x y h h' hxy
    · rfl
    · exact absurd hxy (hedge x h y h')
    · exact absurd hxy.symm (hedge y h' x h)
    · rfl
  width b := match b with
    | false => k₁
    | true => k₂
  width_eq := by rintro (_ | _) <;> assumption
  unit b := match b with
    | false => 𝔘₁
    | true => 𝔘₂
  isUnit := by rintro (_ | _) <;> assumption
  place :=
    { toFun := Sum.elim (fun i => ⟨false, i⟩) fun i => ⟨true, i⟩
      invFun := fun x => match x with
        | ⟨false, i⟩ => Sum.inl i
        | ⟨true, i⟩ => Sum.inr i
      left_inv := by rintro (i | i) <;> rfl
      right_inv := by rintro ⟨_ | _, i⟩ <;> rfl }
  left_lt _ x hx := hleft x hx
  right_lt _ x hx := hright x hx
  left_order _ _ _ h := absurd rfl h
  right_order _ _ _ h := absurd rfl h

end Eppdc.Star
