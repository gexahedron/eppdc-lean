module

public import Eppdc.Star.Compose

/-!
# Composition of units (Lemma `branch:composition`)

* `linkGraph A γ`: the graph whose vertices are the groups of the sources and targets and the main
  groups of the units, two of them being adjacent if a port of one is linked to a port of the other.
* `composition`: Lemma `branch:composition`.
-/

@[expose] public section

namespace Eppdc.Star

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

variable {V : Type u} [DecidableEq V] {E : OGraph V} {v : V} {l r : ℕ} {ι κ : Type*}

/-! ### The ports -/

/-- The sources and targets and all ports of the units. -/
abbrev AllPort (A : Arrangement E v l r ι) : Type _ :=
  (Source l r ⊕ Place l r) ⊕ Σ j, FPort (A.loc j) v (A.width j)

/-- The artificial ports: `(Sum.inl X, false)` is the source `X`, `(Sum.inl X, true)` is `E_X`,
`(Sum.inr X, false)` is the target `X^*` and `(Sum.inr X, true)` is `F_X`. -/
abbrev ArtPort (l r : ℕ) : Type := (Place l r ⊕ Place l r) × Bool

/-- Every port is a start of `E` or an artificial port. -/
def splitPort (A : Arrangement E v l r ι) : AllPort A → E.Port ⊕ ArtPort l r
  | Sum.inl (Sum.inl (Sum.inl X)) => Sum.inr (Sum.inl X, false)
  | Sum.inl (Sum.inl (Sum.inr b)) => Sum.inl ⟨(v, b), A.center_mem⟩
  | Sum.inl (Sum.inr X) => Sum.inr (Sum.inr X, false)
  | Sum.inr ⟨j, Sum.inl (Sum.inl s)⟩ => Sum.inl ⟨s.1, A.loc_subset j s.2.1⟩
  | Sum.inr ⟨j, Sum.inl (Sum.inr i)⟩ => Sum.inr (Sum.inr (A.place.symm ⟨j, i⟩), true)
  | Sum.inr ⟨j, Sum.inr i⟩ => Sum.inr (Sum.inl (A.place.symm ⟨j, i⟩), true)

theorem splitPort_bijective (A : Arrangement E v l r ι) : Function.Bijective (splitPort A) := by
  constructor
  · rintro (((X | b) | X) | ⟨j, (s | i) | i⟩) (((X' | b') | X') | ⟨j', (s' | i') | i'⟩) h <;>
      simp only [splitPort, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, and_true,
        true_and, and_false, Subtype.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
        EmbeddingLike.apply_eq_iff_eq] at h
    · rw [h]
    · rw [h]
    · exact absurd (congrArg Prod.fst h).symm s'.2.2
    · rw [h]
    · exact absurd (congrArg Prod.fst h) s.2.2
    · obtain ⟨s, hs⟩ := s
      obtain ⟨s', hs'⟩ := s'
      simp only at h
      subst h
      obtain rfl := A.part_disjoint j j' _ (A.mem_loc_ne.1 hs) (A.mem_loc_ne.1 hs')
      rfl
    · cases h; rfl
    · cases h; rfl
  · rintro (⟨⟨x, b⟩, hx⟩ | ⟨X | X, _ | _⟩)
    · by_cases h : x = v
      · subst h; exact ⟨Sum.inl (Sum.inl (Sum.inr b)), rfl⟩
      · obtain ⟨j, hj⟩ := ((A.cover x).1 hx).resolve_left h
        exact ⟨Sum.inr ⟨j, Sum.inl (Sum.inl ⟨(x, b), A.mem_loc_ne.2 hj⟩)⟩, rfl⟩
    · exact ⟨Sum.inl (Sum.inl (Sum.inl X)), rfl⟩
    · exact ⟨Sum.inr ⟨_, Sum.inr (A.place X).2⟩, by simp [splitPort]⟩
    · exact ⟨Sum.inl (Sum.inr X), rfl⟩
    · exact ⟨Sum.inr ⟨_, Sum.inl (Sum.inr (A.place X).2)⟩, by simp [splitPort]⟩

/-- The identification of the starts of `E` and the artificial ports with the set of all ports. -/
noncomputable def portEquiv (A : Arrangement E v l r ι) : E.Port ⊕ ArtPort l r ≃ AllPort A :=
  (Equiv.ofBijective _ (splitPort_bijective A)).symm

theorem portEquiv_eq (A : Arrangement E v l r ι) {x : E.Port ⊕ ArtPort l r} {p : AllPort A}
    (h : splitPort A p = x) : portEquiv A x = p :=
  (Equiv.symm_apply_eq _).2 h.symm

section Values

variable (A : Arrangement E v l r ι)

theorem portEquiv_source (X : Place l r) :
    portEquiv A (Sum.inr (Sum.inl X, false)) = Sum.inl (Sum.inl (Sum.inl X)) := portEquiv_eq A rfl

theorem portEquiv_target (X : Place l r) :
    portEquiv A (Sum.inr (Sum.inr X, false)) = Sum.inl (Sum.inr X) := portEquiv_eq A rfl

theorem portEquiv_arrival (X : Place l r) : portEquiv A (Sum.inr (Sum.inl X, true)) =
    Sum.inr ⟨A.unitAt X, Sum.inr (A.place X).2⟩ :=
  portEquiv_eq A (by simp [splitPort, Arrangement.unitAt])

theorem portEquiv_departure (X : Place l r) : portEquiv A (Sum.inr (Sum.inr X, true)) =
    Sum.inr ⟨A.unitAt X, Sum.inl (Sum.inr (A.place X).2)⟩ :=
  portEquiv_eq A (by simp [splitPort, Arrangement.unitAt])

/-- The matching `M ∪ Λ`, where `Λ` consists of the linked pairs `{E_X, X}` and `{F_X, X^*}`. -/
noncomputable def starMatching (M : PerfMatching E.Port) : PerfMatching (AllPort A) :=
  linkMatching (portEquiv A) M (boolPairs _)

theorem starMatching_source (M : PerfMatching E.Port) (X : Place l r) :
    (starMatching A M).mate (Sum.inl (Sum.inl (Sum.inl X))) =
      Sum.inr ⟨A.unitAt X, Sum.inr (A.place X).2⟩ := by
  rw [← portEquiv_source, starMatching, linkMatching_inr, ← portEquiv_arrival]; rfl

theorem starMatching_target (M : PerfMatching E.Port) (X : Place l r) :
    (starMatching A M).mate (Sum.inl (Sum.inr X)) =
      Sum.inr ⟨A.unitAt X, Sum.inl (Sum.inr (A.place X).2)⟩ := by
  rw [← portEquiv_target, starMatching, linkMatching_inr, ← portEquiv_departure]; rfl

end Values

/-! ### The graph of groups -/

/-- The graph of `branch:composition`: its vertices are the groups `P_t` of sources and targets
(`γ z = t` says that `z` belongs to `P_t`) and the main groups of the units, and two groups are
adjacent if a port of one is linked to a port of the other.  The main group of a unit contains all
departures, and it contains the arrival ports if the unit is fully linked. -/
def linkGraph (A : Arrangement E v l r ι) (γ : Source l r ⊕ Place l r → κ) :
    SimpleGraph (κ ⊕ ι) :=
  SimpleGraph.fromRel fun a b => ∃ X, b = Sum.inr (A.unitAt X) ∧
    (a = Sum.inl (γ (Sum.inr X)) ∨ (A.IsFull X ∧ a = Sum.inl (γ (Sum.inl (Sum.inl X)))))

theorem linkGraph_target (A : Arrangement E v l r ι) (γ : Source l r ⊕ Place l r → κ)
    (X : Place l r) : (linkGraph A γ).Adj (Sum.inl (γ (Sum.inr X))) (Sum.inr (A.unitAt X)) :=
  ⟨by simp, Or.inl ⟨X, rfl, Or.inl rfl⟩⟩

theorem linkGraph_source (A : Arrangement E v l r ι) (γ : Source l r ⊕ Place l r → κ)
    {X : Place l r} (h : A.IsFull X) :
    (linkGraph A γ).Adj (Sum.inl (γ (Sum.inl (Sum.inl X)))) (Sum.inr (A.unitAt X)) :=
  ⟨by simp, Or.inl ⟨X, rfl, Or.inr ⟨h, rfl⟩⟩⟩

/-- A set of vertices that is closed under the links contains every vertex of a component. -/
theorem linkGraph_closed {A : Arrangement E v l r ι} {γ : Source l r ⊕ Place l r → κ}
    {X : κ ⊕ ι → Prop} (h1 : ∀ x, X (Sum.inl (γ (Sum.inr x))) ↔ X (Sum.inr (A.unitAt x)))
    (h2 : ∀ x, A.IsFull x → (X (Sum.inl (γ (Sum.inl (Sum.inl x)))) ↔ X (Sum.inr (A.unitAt x))))
    {a b : κ ⊕ ι} (h : (linkGraph A γ).Reachable a b) (ha : X a) : X b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | cons e _ ih =>
    refine ih ?_
    rcases e.2 with ⟨x, rfl, rfl | ⟨hx, rfl⟩⟩ | ⟨x, rfl, rfl | ⟨hx, rfl⟩⟩
    · exact (h1 x).1 ha
    · exact (h2 x hx).1 ha
    · exact (h1 x).2 ha
    · exact (h2 x hx).2 ha

/-! ### Closing -/

namespace Choice

variable {A : Arrangement E v l r ι} (C : Choice A)

/-- The function `τ` of the proof of `branch:composition` ("The terminal matching"). -/
def portLast (τ : Start V → List V) : AllPort A → Option V
  | Sum.inl z => C.labelLast (portLabel (stopCl l r) C.σ z)
  | Sum.inr ⟨_, Sum.inl (Sum.inl s)⟩ => (τ s.1).getLast?
  | Sum.inr ⟨j, Sum.inl (Sum.inr i)⟩ => (C.U j (Sum.inr i)).getLast?
  | Sum.inr ⟨j, Sum.inr i⟩ => (τ (C.arr j i)).getLast?

/-- **"The terminal matching" in the proof of `branch:composition`.**  If the union of `A_σ` and of
the matchings `A(U j, β j)` closes `M ∪ Λ`, then the concatenated system closes `M`. -/
theorem sysCloses {τ : Start V → List V} (h : IsAssembly E C.first C.cont C.own τ)
    {M : PerfMatching E.Port} {B : PerfMatching (AllPort A)}
    (hB1 : ∀ z, B.mate (Sum.inl z) = Sum.inl ((assignMatching C.σ).mate z))
    {W : ∀ j, PerfMatching (FPort (A.loc j) v (A.width j))}
    (hB2 : ∀ j x, B.mate (Sum.inr ⟨j, x⟩) = Sum.inr ⟨j, (W j).mate x⟩)
    (hW : ∀ j, IsUnitMatching (C.U j) (C.arr j) (W j))
    (hc : B.Closes (starMatching A M)) : SysCloses E τ M := by
  rw [sysCloses_iff_famCloses]
  -- the paths of the main groups are not continued
  have hmain : ∀ j (x : UPort (A.loc j) v (A.width j)),
      (∀ i, Sum.map Subtype.val id x ≠ Sum.inl (C.arr j i)) →
      C.portLast τ (Sum.inr ⟨j, Sum.inl x⟩) = (pathAt (C.U j) x).getLast? := by
    rintro j (s | i) hx
    · have hs := A.mem_loc_ne.1 s.2
      have hv := ((C.unitSystem j).main_iff (C.isArr j)).1 hx
      change (τ (⟨s.1, A.mem_of_part hs⟩ : E.Port).1).getLast? = _
      rw [h.eq_first _ fun Y e => ?_]
      · change (C.first s.1).getLast? = _
        rw [C.first_of_mem hs]; rfl
      · have h1 := C.first_orig_last (C.src Y)
        change (C.first (C.own Y).1).getLast? = _ at h1
        rw [e] at h1
        change (C.first s.1).getLast? = _ at h1
        rw [C.first_of_mem hs] at h1
        exact hv h1
    · rfl
  refine famCloses_of_links (portEquiv A) hc (τ := C.portLast τ) ?_ ?_ ?_
  · rintro (z | ⟨j, x | i⟩)
    · rw [hB1]
      exact congrArg C.labelLast (portLabel_mate (stopCl l r) C.σ z)
    · rw [hB2]
      by_cases hx : ∀ i, Sum.map Subtype.val id x ≠ Sum.inl (C.arr j i)
      · obtain ⟨y, h1, h2⟩ := (hW j).other x hx
        have hv := ((C.unitSystem j).main_iff (C.isArr j)).1 hx
        rw [h1, hmain j x hx,
          hmain j y (((C.unitSystem j).main_iff (C.isArr j)).2 (by rw [h2]; exact hv)), h2]
      · push Not at hx
        obtain ⟨i, hi⟩ := hx
        obtain ⟨h', h1⟩ := (hW j).arrival i
        have hx' : x = Sum.inl ⟨C.arr j i, h'⟩ := by
          rcases x with s | j'
          · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective hi))
          · cases hi
        rw [hx', ← h1, mate_mate, h1]; rfl
    · rw [hB2]
      obtain ⟨h', h1⟩ := (hW j).arrival i
      rw [h1]; rfl
  · have hs : ∀ X, C.portLast τ (portEquiv A (Sum.inr (Sum.inl X, false))) =
        C.portLast τ (portEquiv A (Sum.inr (Sum.inl X, true))) := fun X => by
      rw [portEquiv_source, portEquiv_arrival]
      exact (C.last_orig h (Sum.inl X)).symm
    have ht : ∀ X, C.portLast τ (portEquiv A (Sum.inr (Sum.inr X, false))) =
        C.portLast τ (portEquiv A (Sum.inr (Sum.inr X, true))) := fun X => by
      rw [portEquiv_target, portEquiv_departure]; rfl
    rintro ⟨X | X, _ | _⟩
    · exact (hs X).symm
    · exact hs X
    · exact (ht X).symm
    · exact ht X
  · rintro ⟨⟨x, b⟩, hx⟩
    by_cases hxv : x = v
    · subst hxv
      have e := portEquiv_eq A (x := Sum.inl ⟨(x, b), hx⟩) (p := Sum.inl (Sum.inl (Sum.inr b))) rfl
      rw [e]
      exact C.last_orig h (Sum.inr b)
    · obtain ⟨j, hj⟩ := ((A.cover x).1 hx).resolve_left hxv
      have e := portEquiv_eq A (x := Sum.inl ⟨(x, b), hx⟩)
        (p := Sum.inr ⟨j, Sum.inl (Sum.inl ⟨(x, b), A.mem_loc_ne.2 hj⟩)⟩) rfl
      rw [e]; rfl

end Choice

/-- **Lemma `branch:composition` (Composition of units).**  Consider an arrangement at `v`.  Let the
set of all sources and targets be partitioned into the groups `P_t = {z | γ z = t}`, and for every
`t` let `𝒜 t` be a flexible (nonempty) set of perfect matchings of `P_t`.  Suppose that for all
choices `B t ∈ 𝒜 t` the union of the `B t` is the matching `A_σ` of an admissible assignment `σ`,
and that the graph of the groups `P_t` and of the main groups of the units is connected.  Then the
order of `E` is flexible.  (`FlexibleExt` contains the remark after the proof of the lemma; see
`Arrangement.FlexibleExt.isFlexible`.) -/
theorem composition [Finite κ] (A : Arrangement E v l r ι) (γ : Source l r ⊕ Place l r → κ)
    {𝒜 : ∀ t, Set (PerfMatching {z // γ z = t})} (hflex : ∀ t, Flexible (𝒜 t))
    (hne : ∀ t, (𝒜 t).Nonempty)
    (hadm : ∀ B : ∀ t, PerfMatching {z // γ z = t}, (∀ t, B t ∈ 𝒜 t) →
      ∃ σ, A.Admissible σ ∧ (sigma B).map (Equiv.sigmaFiberEquiv γ) = assignMatching σ)
    (hconn : (linkGraph A γ).Preconnected) : A.FlexibleExt := by
  classical
  intro M
  have hι : Finite ι := A.finite_index
  choose g 𝒢 g1 g2 g3 g4 g5 g6 using fun j => (A.isUnit j).exists_groups
  -- the groups
  let Q : κ ⊕ (Σ j, Option (Fin (A.width j))) → Type _ := fun c => match c with
    | Sum.inl t => ULift.{u} {z // γ z = t}
    | Sum.inr c => {x : FPort (A.loc c.1) v (A.width c.1) // g c.1 x = c.2}
  have hfinS : ∀ j, Finite (FPort (A.loc j) v (A.width j)) := fun j => by
    have : Finite {s : Start V // s.1 ∈ (A.loc j).verts ∧ s.1 ≠ v} :=
      Finite.of_injective (fun s => (⟨s.1, s.2.1⟩ : (A.loc j).Port)) fun _ _ h =>
        Subtype.ext (congrArg (fun x : (A.loc j).Port => x.1) h)
    infer_instance
  have hQ : ∀ c, Finite (Q c) := by
    rintro (t | c)
    · exact inferInstanceAs (Finite (ULift _))
    · have := hfinS c.1
      exact inferInstanceAs (Finite (Subtype _))
  let e : (Σ c, Q c) ≃ AllPort A :=
    { toFun := fun p => match p with
        | ⟨Sum.inl _, z⟩ => Sum.inl z.down.1
        | ⟨Sum.inr c, x⟩ => Sum.inr ⟨c.1, x.1⟩
      invFun := fun p => match p with
        | Sum.inl z => ⟨Sum.inl (γ z), ⟨⟨z, rfl⟩⟩⟩
        | Sum.inr ⟨j, x⟩ => ⟨Sum.inr ⟨j, g j x⟩, ⟨x, rfl⟩⟩
      left_inv := by
        rintro ⟨t | ⟨j, o⟩, x⟩
        · obtain ⟨⟨z, rfl⟩⟩ := x; rfl
        · change {x : FPort (A.loc j) v (A.width j) // g j x = o} at x
          obtain ⟨x, rfl⟩ := x; rfl
      right_inv := by rintro (z | ⟨j, x⟩) <;> rfl }
  let 𝒬 : ∀ c, Set (PerfMatching (Q c)) := fun c => match c with
    | Sum.inl t => {B | B.map Equiv.ulift ∈ 𝒜 t}
    | Sum.inr c => 𝒢 c.1 c.2
  have hne' : Nonempty (AllPort A) := ⟨Sum.inl (Sum.inl (Sum.inr true))⟩
  obtain ⟨B, hB, hc⟩ := exists_closes_of_groups e (𝒜 := 𝒬) (M := starMatching A M)
    (by
      rintro (t | c)
      · exact (flexible_preimage_map Equiv.ulift).2 (hflex t)
      · exact g1 c.1 c.2)
    (by
      rintro (t | c)
      · obtain ⟨B, hB⟩ := hne t
        exact ⟨B.map Equiv.ulift.symm, by
          change (B.map Equiv.ulift.symm).map Equiv.ulift ∈ 𝒜 t
          rwa [map_map_symm]⟩
      · exact g2 c.1 c.2)
    (by
      intro X ⟨p₀, hp₀⟩ hcl
      have hcl' : ∀ p, X (e.symm p).1 ↔ X (e.symm ((starMatching A M).mate p)).1 := fun p =>
        ⟨hcl p, fun h => by have := hcl _ h; rwa [mate_mate] at this⟩
      have hs : ∀ x, X (Sum.inl (γ (Sum.inl (Sum.inl x)))) ↔
          X (Sum.inr ⟨A.unitAt x, g _ (Sum.inr (A.place x).2)⟩) := fun x => by
        have := hcl' (Sum.inl (Sum.inl (Sum.inl x)))
        rwa [starMatching_source] at this
      have ht : ∀ x, X (Sum.inl (γ (Sum.inr x))) ↔ X (Sum.inr ⟨A.unitAt x, none⟩) := fun x => by
        have := hcl' (Sum.inl (Sum.inr x))
        rw [starMatching_target] at this
        have h2 : (e.symm (Sum.inr ⟨A.unitAt x, Sum.inl (Sum.inr (A.place x).2)⟩)).1 =
            Sum.inr ⟨A.unitAt x, none⟩ := congrArg
            (fun o => (Sum.inr ⟨A.unitAt x, o⟩ : κ ⊕ (Σ j, Option (Fin (A.width j))))) (g3 _ _)
        rwa [h2] at this
      let Z : κ ⊕ ι → Prop := Sum.elim (fun t => X (Sum.inl t)) fun j => X (Sum.inr ⟨j, none⟩)
      have hZ : ∀ a b, Z a → Z b := fun a b => linkGraph_closed (X := Z) ht (fun x hx => by
        have := hs x
        rw [g5 _ hx] at this
        exact this) (hconn a b)
      -- every group is a main group, or it is linked to a group of sources and targets
      have hgr : ∀ p, ∃ a, X (e.symm p).1 ↔ Z a := by
        rintro (z | ⟨j, x⟩)
        · exact ⟨Sum.inl (γ z), Iff.rfl⟩
        · have e1 : (e.symm (Sum.inr ⟨j, x⟩)).1 = Sum.inr ⟨j, g j x⟩ := rfl
          rcases g4 j x with h | ⟨i, h⟩
          · exact ⟨Sum.inr j, by rw [e1, h]; exact Iff.rfl⟩
          · refine ⟨Sum.inl (γ (Sum.inl (Sum.inl (A.place.symm ⟨j, i⟩)))), ?_⟩
            rw [e1, h]
            have h2 := hs (A.place.symm ⟨j, i⟩)
            have h3 : ∀ y : Σ j, Fin (A.width j), y = ⟨j, i⟩ →
                (⟨y.1, g y.1 (Sum.inr y.2)⟩ : Σ j, Option (Fin (A.width j))) =
                  ⟨j, g j (Sum.inr i)⟩ := by rintro _ rfl; rfl
            have h4 := h3 (A.place (A.place.symm ⟨j, i⟩)) (Equiv.apply_symm_apply _ _)
            exact ((h2.trans (by rw [← h4]; rfl)).symm)
      intro p
      obtain ⟨a, ha⟩ := hgr p₀
      obtain ⟨b, hb⟩ := hgr p
      exact hb.2 (hZ a b (ha.1 hp₀)))
  -- the assignment and the unit systems of this choice
  obtain ⟨σ, hσ, hσB⟩ := hadm (fun t => (B (Sum.inl t)).map Equiv.ulift) fun t => hB (Sum.inl t)
  choose U hU arr harr hW using fun j => g6 j (fun o => B (Sum.inr ⟨j, o⟩)) fun o =>
    hB (Sum.inr ⟨j, o⟩)
  let C : Choice A := ⟨σ, hσ, U, hU, arr, harr⟩
  obtain ⟨τ, h1, h2⟩ := exists_assembled C.first C.cont C.own_injective
  have h3 := C.isAssembly h1 h2
  refine ⟨τ, h3.isSystem, C.sysCloses h3 (B := (sigma B).map e) (fun z => ?_) (W := _)
    (fun j x => ?_) hW hc, fun j => ⟨U j, hU j, fun s hs => ?_⟩⟩
  · change _ = Sum.inl ((assignMatching σ).mate z)
    rw [← hσB]; rfl
  · rfl
  · have := h3.first_prefix ⟨s, A.mem_of_part hs⟩
    rwa [show C.first s = U j (Sum.inl s) from C.first_of_mem hs] at this

end Eppdc.Star
