module

public import Eppdc.Star.Arrangement

/-!
# The system of an admissible assignment

Given an admissible assignment `σ`, a member `U j` of every unit and an enumeration `arr j` of its
arrivals, the arms of the unit systems are concatenated as described in the proof of
`branch:composition`.

* `Choice A`: these data.
* `Choice.orig`: the start of `E` that a source stands for.
* `Choice.isAssembly`: the concatenated family is a system (the subheads "The arms" and "Edges and
  terminal vertices" of the proof).
* `Choice.last_orig`: the terminal vertex of the arm of a source.
-/

@[expose] public section

namespace Eppdc.Star

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

variable {V : Type u} [DecidableEq V] {E : OGraph V} {v : V} {l r : ℕ} {ι : Type*}

/-- An admissible assignment, a member of every unit, and an enumeration of its arrivals. -/
structure Choice (A : Arrangement E v l r ι) where
  /-- the assignment -/
  σ : Assignment l r
  adm : A.Admissible σ
  /-- the unit systems -/
  U : ∀ j, Start V ⊕ Fin (A.width j) → List V
  mem : ∀ j, U j ∈ A.unit j
  /-- the arrivals -/
  arr : ∀ j, Fin (A.width j) → Start V
  isArr : ∀ j, IsArrivals (A.loc j) v (U j) (arr j)

omit [DecidableEq V] in
/-- A path of an induced ordered subgraph is a path. -/
theorem isPathFrom_of_sub {D : OGraph V} {W : Finset V} {hW : W ⊆ D.verts} {x : V}
    {w : List V} (h : IsPathFrom (D.sub W hW) x w) : IsPathFrom D x w :=
  ⟨h.1, h.2.1.imp fun _ _ h => h.1, h.2.2⟩

namespace Choice

variable {A : Arrangement E v l r ι} (C : Choice A)

theorem unitSystem (j : ι) : IsUnitSystem (A.loc j) v (A.width j) (C.U j) :=
  A.isUnitSystem (C.mem j)

theorem arr_mem (j : ι) (i : Fin (A.width j)) : (C.arr j i).1 ∈ A.part j :=
  A.mem_loc_ne.1 ((C.isArr j).mem i)

/-- The arrival at a place. -/
def arrival (X : Place l r) : Start V := C.arr (A.place X).1 (A.place X).2

theorem arrival_mem (X : Place l r) : (C.arrival X).1 ∈ A.part (A.unitAt X) := C.arr_mem _ _

/-- The start of `E` that a source stands for. -/
def orig : Source l r → E.Port
  | Sum.inl X => ⟨C.arrival X, A.mem_of_part (C.arrival_mem X)⟩
  | Sum.inr b => ⟨(v, b), A.center_mem⟩

theorem arrival_place_symm (j : ι) (i : Fin (A.width j)) :
    C.arrival (A.place.symm ⟨j, i⟩) = C.arr j i := by
  unfold arrival; rw [Equiv.apply_symm_apply]

theorem orig_injective : Function.Injective C.orig := by
  have key : ∀ x y : Σ j, Fin (A.width j), C.arr x.1 x.2 = C.arr y.1 y.2 → x = y := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    simp only at h
    obtain rfl := A.part_disjoint j j' _ (C.arr_mem j i) (by rw [h]; exact C.arr_mem j' i')
    exact congrArg (Sigma.mk j) ((C.isArr j).inj h)
  rintro (X | b) (Y | c) h
  · exact congrArg Sum.inl (A.place.injective (key _ _ (congrArg Subtype.val h)))
  · have : (C.arrival X).1 = v := congrArg (fun s : E.Port => s.1.1) h
    exact absurd this (A.ne_center (C.arrival_mem X))
  · have : v = (C.arrival Y).1 := congrArg (fun s : E.Port => s.1.1) h
    exact absurd this.symm (A.ne_center (C.arrival_mem Y))
  · exact congrArg (fun s : E.Port => Sum.inr s.1.2) h

/-- The path at the departure of a place. -/
def cont (Y : Place l r) : List V := C.U (A.place Y).1 (Sum.inr (A.place Y).2)

theorem cont_place_symm (j : ι) (i : Fin (A.width j)) :
    C.cont (A.place.symm ⟨j, i⟩) = C.U j (Sum.inr i) := by
  unfold cont; rw [Equiv.apply_symm_apply]

open Classical in
/-- The first part of the arm at a start: the path of the unit system, or the trivial path at
`v`. -/
noncomputable def first (s : Start V) : List V :=
  if h : ∃ j, s.1 ∈ A.part j then C.U h.choose (Sum.inl s) else [s.1]

theorem first_of_mem {j : ι} {s : Start V} (hs : s.1 ∈ A.part j) :
    C.first s = C.U j (Sum.inl s) := by
  have h : ∃ j, s.1 ∈ A.part j := ⟨j, hs⟩
  have h1 : h.choose = j := A.part_disjoint _ _ _ h.choose_spec hs
  unfold first
  rw [dite_eq_left h, h1]

theorem first_center (b : Bool) : C.first (v, b) = [v] :=
  dite_eq_right fun ⟨j, h⟩ => A.center_notMem j h

theorem first_arrival (X : Place l r) :
    C.first (C.arrival X) = C.U (A.unitAt X) (Sum.inl (C.arrival X)) :=
  C.first_of_mem (C.arrival_mem X)

/-- The arm of a source reaches `v`. -/
theorem first_orig_last (x : Source l r) : (C.first (C.orig x).1).getLast? = some v := by
  rcases x with X | b
  · change (C.first (C.arrival X)).getLast? = _
    rw [first_arrival]; exact (C.isArr _).last _
  · change (C.first (v, b)).getLast? = _
    rw [first_center]; rfl

/-- The source that is assigned the target `Y^*`. -/
def src (Y : Place l r) : Source l r := C.σ.symm (Sum.inl Y)

theorem σ_src (Y : Place l r) : C.σ (C.src Y) = Sum.inl Y := C.σ.apply_symm_apply _

/-- The start whose arm is continued by the path at the departure of `Y`. -/
def own (Y : Place l r) : E.Port := C.orig (C.src Y)

theorem own_injective : Function.Injective C.own := fun _ _ h =>
  Sum.inl_injective (C.σ.symm.injective (C.orig_injective h))

theorem arm_loc {j : ι} {s : Start V} (hs : s.1 ∈ A.part j) :
    IsArm (A.loc j) s (C.U j (Sum.inl s)) :=
  (C.unitSystem j).arm s (A.mem_loc_ne.2 hs).1 (A.mem_loc_ne.2 hs).2

theorem cont_path_loc (Y : Place l r) : IsPathFrom (A.loc (A.unitAt Y)) v (C.cont Y) :=
  (C.unitSystem _).dep_path _

theorem cont_tail_mem (Y : Place l r) : ∀ y ∈ (C.cont Y).tail, y ∈ A.part (A.unitAt Y) := by
  intro y hy
  have h1 := (C.cont_path_loc Y).mem_verts (A.mem_loc.2 (Or.inl rfl)) y (List.mem_of_mem_tail hy)
  refine (A.mem_loc.1 h1).resolve_left ?_
  rintro rfl
  exact (C.cont_path_loc Y).notMem_tail hy

/-- The parts of a unit system give two paths for every property of `v + D_j` that holds for exactly
two of the paths. -/
theorem exTwo_transfer {j : ι} {p : List V → Prop} {q : E.Port ⊕ Place l r → Prop}
    (h : ExTwo fun x : UPort (A.loc j) v (A.width j) => p (pathAt (C.U j) x))
    (h1 : ∀ s : E.Port, s.1.1 ∈ A.part j → p (C.U j (Sum.inl s.1)) → q (Sum.inl s))
    (h2 : ∀ i, p (C.U j (Sum.inr i)) → q (Sum.inr (A.place.symm ⟨j, i⟩)))
    (h3 : ∀ s : E.Port, q (Sum.inl s) → s.1.1 ∈ A.part j ∧ p (C.first s.1))
    (h4 : ∀ Y, q (Sum.inr Y) → A.unitAt Y = j ∧ p (C.cont Y)) : ExTwo q := by
  let f : UPort (A.loc j) v (A.width j) → E.Port ⊕ Place l r := Sum.map
    (fun s => ⟨s.1, A.loc_subset j s.2.1⟩) (fun i => A.place.symm ⟨j, i⟩)
  refine h.of_map f ?_ ?_ ?_
  · rintro (s | i) hp
    · exact h1 _ (A.mem_loc_ne.1 s.2) hp
    · exact h2 i hp
  · rintro (s | Y) hq
    · obtain ⟨h5, h6⟩ := h3 s hq
      rw [C.first_of_mem h5] at h6
      exact ⟨Sum.inl ⟨s.1, A.mem_loc_ne.2 h5⟩, h6, rfl⟩
    · obtain ⟨h5, h6⟩ := h4 Y hq
      subst h5
      exact ⟨Sum.inr (A.place Y).2, h6, congrArg Sum.inr (A.place.symm_apply_apply Y)⟩
  · rintro (s | i) (s' | i') - - e
    · have := congrArg (fun s : E.Port => s.1) (Sum.inl_injective e)
      exact congrArg Sum.inl (Subtype.ext this)
    · cases e
    · cases e
    · have := A.place.symm.injective (Sum.inr_injective e)
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
      rw [this]

/-- **The arms, the edges and the terminal vertices in the proof of `branch:composition`.** -/
theorem isAssembly {τ : Start V → List V}
    (h1 : ∀ Y, τ (C.own Y).1 = C.first (C.own Y).1 ++ (C.cont Y).tail)
    (h2 : ∀ s : E.Port, (∀ Y, C.own Y ≠ s) → τ s.1 = C.first s.1) :
    IsAssembly E C.first C.cont C.own τ where
  own_inj := C.own_injective
  first_arm s := by
    rcases (A.cover s.1.1).1 s.2 with h | ⟨j, hj⟩
    · obtain ⟨⟨x, b⟩, hs⟩ := s
      obtain rfl : x = v := h
      rw [first_center]; exact IsArm.singleton _
    · rw [C.first_of_mem hj]; exact (C.arm_loc hj).of_sub
  join Y := ⟨v, C.first_orig_last _, isPathFrom_of_sub (C.cont_path_loc Y)⟩
  disj Y y hy := by
    have hyY := C.cont_tail_mem Y y hy
    have hyv : y ≠ v := fun e => A.center_notMem _ (e ▸ hyY)
    have hσ := C.σ_src Y
    unfold own
    generalize C.src Y = x at hσ ⊢
    rcases x with X | b
    · change y ∉ C.first (C.arrival X)
      rw [first_arrival]
      intro hy'
      have h3 := (C.arm_loc (C.arrival_mem X)).mem_verts (A.mem_loc_ne.2 (C.arrival_mem X)).1 y hy'
      have h4 := A.part_disjoint _ _ y hyY ((A.mem_loc.1 h3).resolve_left hyv)
      rcases X with X | X <;> rcases Y with Y | Y
      · exact (C.adm.left _ _ hσ).2 h4
      · obtain ⟨z, hz⟩ := A.part_nonempty (A.unitAt (Sum.inr Y))
        have h5 := A.right_lt Y z hz
        have h6 := A.left_lt X z (by rw [h4] at hz; exact hz)
        omega
      · obtain ⟨z, hz⟩ := A.part_nonempty (A.unitAt (Sum.inl Y))
        have h5 := A.left_lt Y z hz
        have h6 := A.right_lt X z (by rw [h4] at hz; exact hz)
        omega
      · exact (C.adm.right _ _ hσ).2 h4
    · change y ∉ C.first (v, b)
      rw [first_center]; simpa using hyv
  sign Y y hy := by
    have hyY := C.cont_tail_mem Y y hy
    have hσ := C.σ_src Y
    unfold own
    generalize C.src Y = x at hσ ⊢
    rcases x with X | b
    · change SignOK E (C.arrival X) y
      have hX := C.arrival_mem X
      rcases X with X | X
      · -- an arrival on the left is a positive start
        have hlast : IsLast (A.loc (A.unitAt (Sum.inl X))) v :=
          ⟨A.mem_loc.2 (Or.inl rfl), fun u hu => by
            rcases A.mem_loc.1 hu with rfl | hu
            · exact le_rfl
            · exact (A.left_lt X u hu).le⟩
        have hpos := (C.isArr _).pos (C.unitSystem _) hlast (A.place (Sum.inl X)).2
        have hv := A.left_lt X _ hX
        have e : C.arrival (Sum.inl X) = ((C.arrival (Sum.inl X)).1, true) := Prod.ext rfl hpos
        rw [e, signOK_true]
        rcases Y with Y | Y
        · obtain ⟨h3, h4⟩ := C.adm.left _ _ hσ
          exact A.left_order X Y h3 (fun e => h4 e.symm) _ hX _ hyY
        · exact hv.trans (A.right_lt Y y hyY)
      · have hfirst : IsFirst (A.loc (A.unitAt (Sum.inr X))) v :=
          ⟨A.mem_loc.2 (Or.inl rfl), fun u hu => by
            rcases A.mem_loc.1 hu with rfl | hu
            · exact le_rfl
            · exact (A.right_lt X u hu).le⟩
        have hneg := (C.isArr _).neg (C.unitSystem _) hfirst (A.place (Sum.inr X)).2
        have hv := A.right_lt X _ hX
        have e : C.arrival (Sum.inr X) = ((C.arrival (Sum.inr X)).1, false) := Prod.ext rfl hneg
        rw [e, signOK_false]
        rcases Y with Y | Y
        · exact (A.left_lt Y y hyY).trans hv
        · obtain ⟨h3, h4⟩ := C.adm.right _ _ hσ
          exact A.right_order Y X h3 h4 _ hyY _ hX
    · change SignOK E (v, b) y
      cases b
      · obtain ⟨i, rfl⟩ := C.adm.minus _ hσ
        rw [signOK_false]; exact A.left_lt i y hyY
      · obtain ⟨i, rfl⟩ := C.adm.plus _ hσ
        rw [signOK_true]; exact A.right_lt i y hyY
  edge a b hab := by
    obtain ⟨j, hj⟩ := A.exists_loc_adj hab
    refine C.exTwo_transfer (j := j) (p := fun w => UsesEdge w a b)
      (exTwo_iff_natCard.2 ((C.unitSystem j).edge_twice a b hj)) ?_ ?_ ?_ ?_
    · intro s hs hp
      change UsesEdge (C.first s.1) a b
      rw [C.first_of_mem hs]; exact hp
    · intro i hp
      change UsesEdge (C.cont _) a b
      rw [cont_place_symm]; exact hp
    · intro s hs
      refine ⟨?_, hs⟩
      change UsesEdge (C.first s.1) a b at hs
      rcases (A.cover s.1.1).1 s.2 with h | ⟨j', hj'⟩
      · obtain ⟨⟨x, b⟩, hs'⟩ := s
        obtain rfl : x = v := h
        rw [first_center] at hs; simp at hs
      · rw [C.first_of_mem hj'] at hs
        rwa [A.mem_loc_of_adj hj ((C.arm_loc hj').adj_of_usesEdge hs)]
    · intro Y hY
      exact ⟨A.mem_loc_of_adj (UsesEdge.rel hY (C.cont_path_loc Y).isChain) hj, hY⟩
  term x hx := by
    by_cases hxv : x = v
    · subst hxv
      refine ⟨Sum.inl (C.orig (C.σ.symm (Sum.inr false))),
        Sum.inl (C.orig (C.σ.symm (Sum.inr true))), fun e => ?_, fun t => ⟨?_, ?_⟩⟩
      · simpa using C.σ.symm.injective (C.orig_injective (Sum.inl_injective e))
      · rintro ⟨h3, h4⟩
        rcases t with s | Y
        · -- a start whose first part ends at `v` is the start of a source
          have h5 : ∃ z, C.orig z = s := by
            change (C.first s.1).getLast? = _ at h3
            rcases (A.cover s.1.1).1 s.2 with h | ⟨j, hj⟩
            · exact ⟨Sum.inr s.1.2, Subtype.ext (Prod.ext h.symm rfl)⟩
            · rw [C.first_of_mem hj] at h3
              obtain ⟨i, hi⟩ := ((C.isArr j).iff s.1).2
                ⟨(A.mem_loc_ne.2 hj).1, (A.mem_loc_ne.2 hj).2, h3⟩
              exact ⟨Sum.inl (A.place.symm ⟨j, i⟩),
                Subtype.ext ((C.arrival_place_symm j i).trans hi)⟩
          obtain ⟨z, rfl⟩ := h5
          rcases hz : C.σ z with Y | (_ | _)
          · exact absurd (congrArg (fun z => Sum.inl (C.orig z)) (C.σ.eq_symm_apply.2 hz)) (h4 Y)
          · left; rw [← hz, Equiv.symm_apply_apply]
          · right; rw [← hz, Equiv.symm_apply_apply]
        · exact absurd h3 ((C.unitSystem _).dep_last_ne _)
      · have key : ∀ b Y, (Sum.inl (C.orig (C.σ.symm (Sum.inr b))) : E.Port ⊕ Place l r) ≠
            Sum.inl (C.own Y) := fun b Y e => by
          simpa using C.σ.symm.injective (C.orig_injective (Sum.inl_injective e))
        rintro (rfl | rfl)
        · exact ⟨C.first_orig_last _, key _⟩
        · exact ⟨C.first_orig_last _, key _⟩
    · obtain ⟨j, hj⟩ := ((A.cover x).1 hx).resolve_left hxv
      refine C.exTwo_transfer (j := j) (p := fun w => w.getLast? = some x)
        (exTwo_iff_natCard.2 ((C.unitSystem j).term_twice x (A.mem_loc_ne.2 hj).1 hxv)) ?_ ?_ ?_ ?_
      · intro s hs hp
        refine ⟨?_, fun Y e => hxv ?_⟩
        · change (C.first s.1).getLast? = _
          rw [C.first_of_mem hs]; exact hp
        · rw [← C.first_of_mem hs, Sum.inl_injective e] at hp
          exact Option.some_injective _ (hp.symm.trans (C.first_orig_last _))
      · intro i hp
        refine ⟨?_, by simp⟩
        change (C.cont _).getLast? = _
        rw [cont_place_symm]; exact hp
      · rintro s ⟨hs, -⟩
        refine ⟨?_, hs⟩
        change (C.first s.1).getLast? = _ at hs
        rcases (A.cover s.1.1).1 s.2 with h | ⟨j', hj'⟩
        · obtain ⟨⟨y, b⟩, hs'⟩ := s
          obtain rfl : y = v := h
          rw [first_center] at hs
          exact absurd (Option.some_injective _ hs).symm hxv
        · rw [C.first_of_mem hj'] at hs
          have h3 := (C.arm_loc hj').mem_verts (A.mem_loc_ne.2 hj').1 x (List.mem_of_getLast? hs)
          rwa [A.part_disjoint _ _ x hj ((A.mem_loc.1 h3).resolve_left hxv)]
      · rintro Y ⟨hY, -⟩
        refine ⟨?_, hY⟩
        have h3 := (C.cont_path_loc Y).mem_verts (A.mem_loc.2 (Or.inl rfl)) x
          (List.mem_of_getLast? hY)
        exact A.part_disjoint _ _ x ((A.mem_loc.1 h3).resolve_left hxv) hj
  eq_cont := h1
  eq_first := h2

/-- The terminal vertex that belongs to a label of `A_σ`: the last vertex of the path at the
departure of a target, and `v` for the stop. -/
def labelLast : Place l r ⊕ Unit → Option V := Sum.elim (fun Y => (C.cont Y).getLast?) fun _ => some v

/-- The terminal vertex of the arm of a source is the one that belongs to the label of the source. -/
theorem last_orig {τ : Start V → List V} (h : IsAssembly E C.first C.cont C.own τ)
    (x : Source l r) :
    (τ (C.orig x).1).getLast? = C.labelLast (rowLabel (stopCl l r) (C.σ x)) := by
  rcases hx : C.σ x with Y | b
  · have h1 : C.own Y = C.orig x := congrArg C.orig (C.σ.symm_apply_eq.2 hx.symm)
    rw [← h1, h.last_own]; rfl
  · rw [h.eq_first _ fun Y e => ?_, C.first_orig_last]
    · rfl
    · have := C.orig_injective e
      rw [← this, C.σ_src] at hx; cases hx

end Choice

end Eppdc.Star
