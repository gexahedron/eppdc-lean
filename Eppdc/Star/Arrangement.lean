module

public import Eppdc.Branch.Units

/-!
# Arrangements at a vertex and admissible assignments (Definition `branch:arrangement`)

* `Place l r`: the places `L_1, …, L_l` (`Sum.inl 0, …, Sum.inl (l - 1)`) and `R_1, …, R_r`
  (`Sum.inr 0, …, Sum.inr (r - 1)`), in the order of `E`; `L_l` and `R_1` are the closest to `v`.
* `Arrangement E v l r ι`: an arrangement at `v` whose parts are indexed by `ι`.  The bijection
  `place` gives for every place its unit and the number of its departure and of its arrival port in
  this unit.
* `Source l r`: the sources, that is, the places and the starts `v⁻ = Sum.inr false` and
  `v⁺ = Sum.inr true`.  The targets `X^*` are indexed by the places `X`.
* `Assignment l r`: a bijection from the sources to the targets and the two copies of the stop.
* `Arrangement.Admissible`: the rules (i)-(iii).
* `assignMatching σ`: the matching `A_σ` of the set of all sources and targets.
* `Arrangement.reverse`: the reversed arrangement.
* `Arrangement.FlexibleExt`: the order of `E` is flexible, with systems whose arms at the starts of
  the parts begin with the paths of the chosen members of the units.
-/

@[expose] public section

namespace Eppdc.Star

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

/-- The places of an arrangement: `Sum.inl i` is `L_{i+1}` and `Sum.inr i` is `R_{i+1}`. -/
abbrev Place (l r : ℕ) : Type := Fin l ⊕ Fin r

/-- The sources: the places, `v⁻ = Sum.inr false` and `v⁺ = Sum.inr true`. -/
abbrev Source (l r : ℕ) : Type := Place l r ⊕ Bool

/-- An assignment: a bijection from the sources to the targets (`Sum.inl X` is `X^*`) and the two
copies `Sum.inr false`, `Sum.inr true` of the stop. -/
abbrev Assignment (l r : ℕ) : Type := Source l r ≃ Place l r ⊕ Bool

/-- The classification of the values of an assignment: targets and the two copies of one stop. -/
def stopCl (l r : ℕ) : Place l r ⊕ Bool ≃ Place l r ⊕ (Unit × Bool) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.punitProd Bool).symm

/-- The matching `A_σ` of the set of all sources and targets: it pairs every target with the source
to which it is assigned, and it pairs the two sources that are assigned the stops. -/
def assignMatching {l r : ℕ} (σ : Assignment l r) : PerfMatching (Source l r ⊕ Place l r) :=
  rowMatching (stopCl l r) σ

variable {V : Type u}

section Arrangement

variable [DecidableEq V]

theorem insert_subset_of_cover {E : OGraph V} {v : V} {ι : Type*} {part : ι → Finset V}
    (hv : v ∈ E.verts) (h : ∀ x, x ∈ E.verts ↔ x = v ∨ ∃ j, x ∈ part j) (j : ι) :
    insert v (part j) ⊆ E.verts := by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact hv
  · exact (h x).2 (Or.inr ⟨j, hx⟩)

/-- **Definition `branch:arrangement` (Arrangements).**  An arrangement at `v` with `l` places on the
left and `r` places on the right.  The set `E.verts \ {v}` is the disjoint union of the nonempty
sets `part j`, there is no edge between different parts, every part lies on one side of `v` and is
an interval of the order (this follows from `left_order` and `right_order`), and every part carries
a unit on `v, part j` or `part j, v`.  A single unit occupies one place and a double unit occupies
two places, and the places are numbered in the order of `E`. -/
structure Arrangement (E : OGraph V) (v : V) (l r : ℕ) (ι : Type*) where
  center_mem : v ∈ E.verts
  /-- the sets `D_j` -/
  part : ι → Finset V
  part_nonempty : ∀ j, (part j).Nonempty
  center_notMem : ∀ j, v ∉ part j
  cover : ∀ x, x ∈ E.verts ↔ x = v ∨ ∃ j, x ∈ part j
  part_disjoint : ∀ j j' x, x ∈ part j → x ∈ part j' → j = j'
  no_edge : ∀ j j' x y, x ∈ part j → y ∈ part j' → E.graph.Adj x y → j = j'
  /-- `1` for a single unit and `2` for a double unit -/
  width : ι → ℕ
  width_eq : ∀ j, width j = 1 ∨ width j = 2
  /-- the units -/
  unit : ∀ j, Set (Start V ⊕ Fin (width j) → List V)
  isUnit : ∀ j, UnitOn (E.sub (insert v (part j)) (insert_subset_of_cover center_mem cover j)) v
    (width j) (unit j)
  /-- the unit of a place, and the number of its departure and of its arrival port in this unit -/
  place : Place l r ≃ Σ j, Fin (width j)
  left_lt : ∀ i, ∀ x ∈ part (place (Sum.inl i)).1, E.rank x < E.rank v
  right_lt : ∀ i, ∀ x ∈ part (place (Sum.inr i)).1, E.rank v < E.rank x
  left_order : ∀ i i', i < i' → (place (Sum.inl i)).1 ≠ (place (Sum.inl i')).1 →
    ∀ x ∈ part (place (Sum.inl i)).1, ∀ y ∈ part (place (Sum.inl i')).1, E.rank x < E.rank y
  right_order : ∀ i i', i < i' → (place (Sum.inr i)).1 ≠ (place (Sum.inr i')).1 →
    ∀ x ∈ part (place (Sum.inr i)).1, ∀ y ∈ part (place (Sum.inr i')).1, E.rank x < E.rank y

namespace Arrangement

variable {E : OGraph V} {v : V} {l r : ℕ} {ι : Type*} (A : Arrangement E v l r ι)

/-- The ordered graph `v, D_j` or `D_j, v`. -/
def loc (j : ι) : OGraph V :=
  E.sub (insert v (A.part j)) (insert_subset_of_cover A.center_mem A.cover j)

/-- The unit to which a place belongs. -/
def unitAt (X : Place l r) : ι := (A.place X).1

/-- The place `X` is single. -/
def IsSingle (X : Place l r) : Prop := A.width (A.unitAt X) = 1

/-- The unit at the place `X` is fully linked. -/
def IsFull (X : Place l r) : Prop :=
  IsFullUnit (A.loc (A.unitAt X)) v (A.width (A.unitAt X)) (A.unit (A.unitAt X))

/-- The rules (i)-(iii) for an admissible assignment.  (`R_i` is closer to `v` than `R_j` if `i < j`,
and `L_i` is closer to `v` than `L_j` if `j < i`.) -/
structure Admissible (σ : Assignment l r) : Prop where
  plus : ∀ X, σ (Sum.inr true) = Sum.inl X → ∃ i, X = Sum.inr i
  minus : ∀ X, σ (Sum.inr false) = Sum.inl X → ∃ i, X = Sum.inl i
  right : ∀ j i, σ (Sum.inl (Sum.inr j)) = Sum.inl (Sum.inr i) →
    i < j ∧ A.unitAt (Sum.inr i) ≠ A.unitAt (Sum.inr j)
  left : ∀ j i, σ (Sum.inl (Sum.inl j)) = Sum.inl (Sum.inl i) →
    j < i ∧ A.unitAt (Sum.inl i) ≠ A.unitAt (Sum.inl j)

/-- The order of `E` is flexible, and the systems that close the exterior matchings can be chosen
such that for every part the arms at the starts of this part begin with the paths of a member of
its unit (see the remark after the proof of `branch:composition`). -/
def FlexibleExt : Prop :=
  ∀ M : PerfMatching E.Port, ∃ σ, IsSystem E σ ∧ SysCloses E σ M ∧
    ∀ j, ∃ U ∈ A.unit j, ∀ s : Start V, s.1 ∈ A.part j → U (Sum.inl s) <+: σ s

theorem FlexibleExt.isFlexible {A : Arrangement E v l r ι} (h : A.FlexibleExt) : IsFlexible E :=
  fun M => let ⟨σ, h1, h2, _⟩ := h M; ⟨σ, h1, h2⟩

/-- The remark after the proof of `branch:composition`: if all members of the unit on `D_j` have a
nontrivial path at the start `s`, then the order remains flexible when the arm at `s` is required
to be nontrivial. -/
theorem FlexibleExt.flexibleSet_nontrivial {A : Arrangement E v l r ι} (h : A.FlexibleExt) {j : ι}
    {s : Start V} (hs : s.1 ∈ A.part j) (hU : ∀ U ∈ A.unit j, 2 ≤ (U (Sum.inl s)).length) :
    FlexibleSet E {σ | IsSystem E σ ∧ 2 ≤ (σ s).length} := by
  refine ⟨fun σ hσ => hσ.1, fun M => ?_⟩
  obtain ⟨σ, h1, h2, h3⟩ := h M
  obtain ⟨U, hU', h4⟩ := h3 j
  exact ⟨σ, ⟨h1, (hU U hU').trans (h4 s hs).length_le⟩, h2⟩

/-! ### Basic properties -/

theorem ne_center {j : ι} {x : V} (h : x ∈ A.part j) : x ≠ v := fun e =>
  A.center_notMem j (e ▸ h)

theorem mem_loc {j : ι} {x : V} : x ∈ (A.loc j).verts ↔ x = v ∨ x ∈ A.part j :=
  Finset.mem_insert

theorem mem_loc_ne {j : ι} {x : V} : x ∈ (A.loc j).verts ∧ x ≠ v ↔ x ∈ A.part j := by
  rw [mem_loc]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact absurd h h'
    · exact h
  · exact fun h => ⟨Or.inr h, fun e => A.center_notMem j (e ▸ h)⟩

theorem loc_subset (j : ι) : (A.loc j).verts ⊆ E.verts :=
  insert_subset_of_cover A.center_mem A.cover j

theorem mem_of_part {j : ι} {x : V} (h : x ∈ A.part j) : x ∈ E.verts :=
  (A.cover x).2 (Or.inr ⟨j, h⟩)

theorem isUnitSystem {j : ι} {U : Start V ⊕ Fin (A.width j) → List V} (h : U ∈ A.unit j) :
    IsUnitSystem (A.loc j) v (A.width j) U := (A.isUnit j).isUnitSystem U h

theorem width_pos (j : ι) : 0 < A.width j := by have := A.width_eq j; omega

/-- Every unit occupies a place. -/
theorem unitAt_surjective : Function.Surjective A.unitAt := fun j =>
  ⟨A.place.symm ⟨j, ⟨0, A.width_pos j⟩⟩, by simp [unitAt]⟩

include A in
/-- An arrangement has finitely many parts. -/
theorem finite_index : Finite ι := Finite.of_surjective _ A.unitAt_surjective

theorem mem_loc_of_adj {a b : V} {j j' : ι} (h : (A.loc j).graph.Adj a b)
    (h' : (A.loc j').graph.Adj a b) : j = j' := by
  have h1 := A.mem_loc.1 h.2.1
  have h2 := A.mem_loc.1 h.2.2
  have h1' := A.mem_loc.1 h'.2.1
  have h2' := A.mem_loc.1 h'.2.2
  have hne : a ≠ b := h.1.ne
  by_cases ha : a = v
  · have hb : b ≠ v := fun e => hne (ha.trans e.symm)
    exact A.part_disjoint _ _ b (h2.resolve_left hb) (h2'.resolve_left hb)
  · exact A.part_disjoint _ _ a (h1.resolve_left ha) (h1'.resolve_left ha)

/-- Every edge of `E` belongs to one of the graphs `v + D_j`. -/
theorem exists_loc_adj {a b : V} (h : E.graph.Adj a b) : ∃ j, (A.loc j).graph.Adj a b := by
  have h1 := (A.cover a).1 (E.adj_mem h).1
  have h2 := (A.cover b).1 (E.adj_mem h).2
  have key : ∀ j, a ∈ (A.loc j).verts → b ∈ (A.loc j).verts → (A.loc j).graph.Adj a b :=
    fun j ha hb => ⟨h, ha, hb⟩
  rcases h1 with rfl | ⟨j, ha⟩
  · rcases h2 with e | ⟨j, hb⟩
    · exact absurd e.symm h.ne
    · exact ⟨j, key j (A.mem_loc.2 (Or.inl rfl)) (A.mem_loc.2 (Or.inr hb))⟩
  · rcases h2 with rfl | ⟨j', hb⟩
    · exact ⟨j, key j (A.mem_loc.2 (Or.inr ha)) (A.mem_loc.2 (Or.inl rfl))⟩
    · obtain rfl := A.no_edge j j' a b ha hb h
      exact ⟨j, key j (A.mem_loc.2 (Or.inr ha)) (A.mem_loc.2 (Or.inr hb))⟩

/-- Two places whose numbers are at least two apart belong to different units (left side). -/
theorem unitAt_left_ne {i i' : Fin l} (h : (i : ℕ) + 2 ≤ i') :
    A.unitAt (Sum.inl i) ≠ A.unitAt (Sum.inl i') := by
  intro e
  have hi := i'.2
  let m : Fin l := ⟨(i : ℕ) + 1, by omega⟩
  by_cases hm : A.unitAt (Sum.inl i) = A.unitAt (Sum.inl m)
  · -- three places in one unit
    have h1 := A.width_eq (A.unitAt (Sum.inl i))
    have key : ∀ X, A.unitAt X = A.unitAt (Sum.inl i) →
        ∃ c : Fin (A.width (A.unitAt (Sum.inl i))), A.place X = ⟨_, c⟩ := by
      intro X hX
      have : ∀ y : Σ j, Fin (A.width j), y.1 = A.unitAt (Sum.inl i) →
          ∃ c : Fin (A.width (A.unitAt (Sum.inl i))), y = ⟨_, c⟩ := by
        rintro ⟨j, c⟩ rfl; exact ⟨c, rfl⟩
      exact this _ hX
    obtain ⟨c1, h2⟩ := key _ rfl
    obtain ⟨c2, h3⟩ := key _ hm.symm
    obtain ⟨c3, h4⟩ := key _ e.symm
    have hne : ∀ a b : Fin l, ∀ c d : Fin (A.width (A.unitAt (Sum.inl i))), (a : ℕ) ≠ b →
        A.place (Sum.inl a) = ⟨_, c⟩ → A.place (Sum.inl b) = ⟨_, d⟩ → (c : ℕ) ≠ d := by
      intro a b c d hab ha hb hcd
      have : A.place (Sum.inl a) = A.place (Sum.inl b) := by rw [ha, hb, Fin.ext hcd]
      exact hab (congrArg Fin.val (Sum.inl_injective (A.place.injective this)))
    have e1 := hne _ _ _ _ (by simp [m]) h2 h3
    have e2 := hne _ _ _ _ (by omega) h2 h4
    have e3 := hne _ _ _ _ (by simp [m]; omega) h3 h4
    have := c1.2; have := c2.2; have := c3.2
    omega
  · obtain ⟨x, hx⟩ := A.part_nonempty (A.unitAt (Sum.inl i))
    obtain ⟨y, hy⟩ := A.part_nonempty (A.unitAt (Sum.inl m))
    have h1 := A.left_order i m (by simp [m, Fin.lt_def]) hm x hx y hy
    have h2 := A.left_order m i' (by simp [m, Fin.lt_def]; omega) (fun h' => hm (e.trans h'.symm))
      y hy x (by have h3 := hx; rw [e] at h3; exact h3)
    omega

/-- Two places whose numbers are at least two apart belong to different units (right side). -/
theorem unitAt_right_ne {i i' : Fin r} (h : (i : ℕ) + 2 ≤ i') :
    A.unitAt (Sum.inr i) ≠ A.unitAt (Sum.inr i') := by
  intro e
  have hi := i'.2
  let m : Fin r := ⟨(i : ℕ) + 1, by omega⟩
  by_cases hm : A.unitAt (Sum.inr i) = A.unitAt (Sum.inr m)
  · have h1 := A.width_eq (A.unitAt (Sum.inr i))
    have key : ∀ X, A.unitAt X = A.unitAt (Sum.inr i) →
        ∃ c : Fin (A.width (A.unitAt (Sum.inr i))), A.place X = ⟨_, c⟩ := by
      intro X hX
      have : ∀ y : Σ j, Fin (A.width j), y.1 = A.unitAt (Sum.inr i) →
          ∃ c : Fin (A.width (A.unitAt (Sum.inr i))), y = ⟨_, c⟩ := by
        rintro ⟨j, c⟩ rfl; exact ⟨c, rfl⟩
      exact this _ hX
    obtain ⟨c1, h2⟩ := key _ rfl
    obtain ⟨c2, h3⟩ := key _ hm.symm
    obtain ⟨c3, h4⟩ := key _ e.symm
    have hne : ∀ a b : Fin r, ∀ c d : Fin (A.width (A.unitAt (Sum.inr i))), (a : ℕ) ≠ b →
        A.place (Sum.inr a) = ⟨_, c⟩ → A.place (Sum.inr b) = ⟨_, d⟩ → (c : ℕ) ≠ d := by
      intro a b c d hab ha hb hcd
      have : A.place (Sum.inr a) = A.place (Sum.inr b) := by rw [ha, hb, Fin.ext hcd]
      exact hab (congrArg Fin.val (Sum.inr_injective (A.place.injective this)))
    have e1 := hne _ _ _ _ (by simp [m]) h2 h3
    have e2 := hne _ _ _ _ (by omega) h2 h4
    have e3 := hne _ _ _ _ (by simp [m]; omega) h3 h4
    have := c1.2; have := c2.2; have := c3.2
    omega
  · obtain ⟨x, hx⟩ := A.part_nonempty (A.unitAt (Sum.inr i))
    obtain ⟨y, hy⟩ := A.part_nonempty (A.unitAt (Sum.inr m))
    have h1 := A.right_order i m (by simp [m, Fin.lt_def]) hm x hx y hy
    have h2 := A.right_order m i' (by simp [m, Fin.lt_def]; omega) (fun h' => hm (e.trans h'.symm))
      y hy x (by have h3 := hx; rw [e] at h3; exact h3)
    omega

/-- A single place is the only place of its unit. -/
theorem IsSingle.unitAt_ne {A : Arrangement E v l r ι} {X Y : Place l r} (h : A.IsSingle X)
    (hXY : X ≠ Y) : A.unitAt X ≠ A.unitAt Y := by
  intro e
  have key : ∀ y y' : Σ j, Fin (A.width j), A.width y.1 = 1 → y.1 = y'.1 → y = y' := by
    rintro ⟨j, c⟩ ⟨j', c'⟩ h1 rfl
    have h2 : (c : ℕ) < A.width j := c.2
    have h3 : (c' : ℕ) < A.width j := c'.2
    exact congrArg (Sigma.mk j) (Fin.ext (by simp only at h1; omega))
  exact hXY (A.place.injective (key _ _ h e))

/-- Two different places of one unit form a double unit. -/
theorem width_eq_two {X Y : Place l r} (hXY : X ≠ Y) (e : A.unitAt X = A.unitAt Y) :
    A.width (A.unitAt X) = 2 :=
  (A.width_eq _).resolve_left fun h => IsSingle.unitAt_ne (A := A) h hXY e

/-- A place outside a double unit whose two places are known. -/
theorem unitAt_ne_of_double {X Y Z : Place l r} (hXY : X ≠ Y) (e : A.unitAt X = A.unitAt Y)
    (hXZ : X ≠ Z) (hYZ : Y ≠ Z) : A.unitAt Z ≠ A.unitAt X := by
  intro e'
  have key : ∀ x y z : Σ j, Fin (A.width j), A.width x.1 = 2 → x.1 = y.1 → z.1 = x.1 →
      x ≠ y → x ≠ z → y ≠ z → False := by
    rintro ⟨j, c⟩ ⟨j', c'⟩ ⟨j'', c''⟩ h1 rfl h3 h4 h5 h6
    simp only at h3
    subst h3
    simp only [ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and, Fin.ext_iff] at h1 h4 h5 h6
    have h7 : (c : ℕ) < A.width j'' := c.2
    have h8 : (c' : ℕ) < A.width j'' := c'.2
    have h9 : (c'' : ℕ) < A.width j'' := c''.2
    omega
  exact key _ _ _ (A.width_eq_two hXY e) e e' (fun h => hXY (A.place.injective h))
    (fun h => hXZ (A.place.injective h)) (fun h => hYZ (A.place.injective h))

/-! ### The reversed arrangement -/

/-- The place of the reversed arrangement that corresponds to a place: `L_i` becomes `R_{l+1-i}` and
`R_i` becomes `L_{r+1-i}`. -/
def revPlace (l r : ℕ) : Place r l ≃ Place l r :=
  (Equiv.sumCongr Fin.revPerm Fin.revPerm).trans (Equiv.sumComm _ _)

@[simp] theorem revPlace_inl (i : Fin r) : revPlace l r (Sum.inl i) = Sum.inr i.rev := rfl

@[simp] theorem revPlace_inr (i : Fin l) : revPlace l r (Sum.inr i) = Sum.inl i.rev := rfl

/-- The reversed arrangement. -/
def reverse : Arrangement E.reverse v r l ι where
  center_mem := A.center_mem
  part := A.part
  part_nonempty := A.part_nonempty
  center_notMem := A.center_notMem
  cover := A.cover
  part_disjoint := A.part_disjoint
  no_edge := A.no_edge
  width := A.width
  width_eq := A.width_eq
  unit j := reverseUnit (A.unit j)
  isUnit j := (A.isUnit j).reverse
  place := (revPlace l r).trans A.place
  left_lt i x hx := by
    have := A.right_lt i.rev x hx
    simp only [OGraph.reverse_rank]; omega
  right_lt i x hx := by
    have := A.left_lt i.rev x hx
    simp only [OGraph.reverse_rank]; omega
  left_order i i' h hne x hx y hy := by
    have := A.right_order i'.rev i.rev (Fin.rev_lt_rev.2 h) (fun e => hne e.symm) y hy x hx
    simp only [OGraph.reverse_rank]; omega
  right_order i i' h hne x hx y hy := by
    have := A.left_order i'.rev i.rev (Fin.rev_lt_rev.2 h) (fun e => hne e.symm) y hy x hx
    simp only [OGraph.reverse_rank]; omega

@[simp] theorem reverse_unitAt (X : Place r l) : A.reverse.unitAt X = A.unitAt (revPlace l r X) :=
  rfl

theorem reverse_isSingle {X : Place r l} : A.reverse.IsSingle X ↔ A.IsSingle (revPlace l r X) :=
  Iff.rfl

theorem IsFull.reverse {A : Arrangement E v l r ι} {X : Place r l}
    (h : A.IsFull (revPlace l r X)) : A.reverse.IsFull X := IsFullUnit.reverse h

/-- Flexibility of the reversed arrangement. -/
theorem flexibleExt_of_reverse (h : A.reverse.FlexibleExt) : A.FlexibleExt := by
  intro M
  obtain ⟨σ, h1, h2, h3⟩ := h (M.map E.flipPort)
  have hσ : (σ ∘ flipStart) ∘ flipStart = σ := by funext s; simp
  refine ⟨σ ∘ flipStart, ?_, ?_, fun j => ?_⟩
  · rw [← isSystem_reverse, hσ]; exact h1
  · rw [← sysCloses_reverse, hσ]; exact h2
  · obtain ⟨_, ⟨U, hU, rfl⟩, h4⟩ := h3 j
    refine ⟨U, hU, fun s hs => ?_⟩
    have h5 : renameUnit flipStart U (Sum.inl (flipStart s)) <+: σ (flipStart s) :=
      h4 (flipStart s) hs
    rwa [renameUnit_inl, flipStart_symm, flipStart_flipStart] at h5

end Arrangement

end Arrangement

end Eppdc.Star
