module

public import Eppdc.Matchings.Choices
public import Mathlib.Logic.Equiv.Sum

/-!
# Contraction inside one set of ports

The whole set of ports is one type `S` and its two parts are given by a predicate
`p : S → Prop` (for a `Finset` or a `Set` `T` take `p := (· ∈ T)`).

* `PerfMatching.restrict A p h`: the pairs of `A` inside `{x // p x}`, where `p` is closed
  under `A.mate`.
* `PerfMatching.glue A₁ B`: the union of a matching of `{x // p x}` and a matching of
  `{x // ¬ p x}`.
* `NoCycleOn M B`: the multigraph `(S, M ⊔ B)` has no cycle.
* `PerfMatching.inducedOn M B`: the induced matching `M / B` of `{x // p x}`.
* `PerfMatching.glue_closes_iff`, `PerfMatching.closes_iff_restrict`: Lemma `lem:contract` in
  this form.
-/

@[expose] public section

namespace Eppdc

variable {S : Type*} {p : S → Prop}

/-- The decomposition of `S` into the ports with `p` and the ports without `p`. -/
noncomputable def splitPred (p : S → Prop) : {x // p x} ⊕ {x // ¬ p x} ≃ S :=
  @Equiv.sumCompl S p (Classical.decPred p)

@[simp] theorem splitPred_inl (x : {x // p x}) : splitPred p (Sum.inl x) = x.1 := rfl

@[simp] theorem splitPred_inr (x : {x // ¬ p x}) : splitPred p (Sum.inr x) = x.1 := rfl

theorem splitPred_symm_of_pos {x : S} (h : p x) : (splitPred p).symm x = Sum.inl ⟨x, h⟩ :=
  (splitPred p).symm_apply_eq.2 rfl

theorem splitPred_symm_of_neg {x : S} (h : ¬ p x) : (splitPred p).symm x = Sum.inr ⟨x, h⟩ :=
  (splitPred p).symm_apply_eq.2 rfl

namespace PerfMatching

/-! ### Restriction and gluing -/

/-- The pairs of `A` inside a set `{x // p x}` of ports that is a union of pairs of `A`. -/
def restrict (A : PerfMatching S) (p : S → Prop) (h : ∀ x, p x → p (A.mate x)) :
    PerfMatching {x // p x} where
  mate x := ⟨A.mate x.1, h x.1 x.2⟩
  mate_mate x := Subtype.ext (A.mate_mate x.1)
  mate_ne x hx := A.mate_ne x.1 (congrArg Subtype.val hx)

@[simp] theorem restrict_mate_val (A : PerfMatching S) (h : ∀ x, p x → p (A.mate x))
    (x : {x // p x}) : ((A.restrict p h).mate x).1 = A.mate x.1 := rfl

/-- The complement of a union of pairs is a union of pairs. -/
theorem closed_compl {A : PerfMatching S} (h : ∀ x, p x → p (A.mate x)) :
    ∀ x, ¬ p x → ¬ p (A.mate x) := fun x hx hp => hx (A.mate_mate x ▸ h _ hp)

/-- The union of a perfect matching of the ports with `p` and one of the ports without `p`. -/
noncomputable def glue (A₁ : PerfMatching {x // p x}) (B : PerfMatching {x // ¬ p x}) :
    PerfMatching S := (A₁.sum B).map (splitPred p)

theorem glue_mate_pos (A₁ : PerfMatching {x // p x}) (B : PerfMatching {x // ¬ p x})
    (x : {x // p x}) : (glue A₁ B).mate x.1 = (A₁.mate x).1 :=
  map_mate_apply (splitPred p) (A₁.sum B) (Sum.inl x)

theorem glue_mate_neg (A₁ : PerfMatching {x // p x}) (B : PerfMatching {x // ¬ p x})
    (x : {x // ¬ p x}) : (glue A₁ B).mate x.1 = (B.mate x).1 :=
  map_mate_apply (splitPred p) (A₁.sum B) (Sum.inr x)

theorem glue_closed (A₁ : PerfMatching {x // p x}) (B : PerfMatching {x // ¬ p x}) :
    ∀ x, p x → p ((glue A₁ B).mate x) := fun x hx => by
  rw [glue_mate_pos A₁ B ⟨x, hx⟩]; exact (A₁.mate _).2

/-- `glue` is characterised by its two restrictions. -/
theorem glue_eq_iff {A₁ : PerfMatching {x // p x}} {B : PerfMatching {x // ¬ p x}}
    {A : PerfMatching S} : glue A₁ B = A ↔
      (∀ x : {x // p x}, A.mate x.1 = (A₁.mate x).1) ∧
      ∀ x : {x // ¬ p x}, A.mate x.1 = (B.mate x).1 := by
  constructor
  · rintro rfl
    exact ⟨glue_mate_pos A₁ B, glue_mate_neg A₁ B⟩
  · rintro ⟨h1, h2⟩
    ext x
    by_cases h : p x
    · rw [glue_mate_pos A₁ B ⟨x, h⟩, h1 ⟨x, h⟩]
    · rw [glue_mate_neg A₁ B ⟨x, h⟩, h2 ⟨x, h⟩]

@[simp] theorem glue_restrict (A : PerfMatching S) (h : ∀ x, p x → p (A.mate x))
    (h' : ∀ x, ¬ p x → ¬ p (A.mate x)) :
    glue (A.restrict p h) (A.restrict (fun x => ¬ p x) h') = A :=
  glue_eq_iff.2 ⟨fun _ => rfl, fun _ => rfl⟩

@[simp] theorem restrict_glue (A₁ : PerfMatching {x // p x}) (B : PerfMatching {x // ¬ p x})
    (h : ∀ x, p x → p ((glue A₁ B).mate x)) : (glue A₁ B).restrict p h = A₁ := by
  ext x
  exact glue_mate_pos A₁ B x

@[simp] theorem restrict_compl_glue (A₁ : PerfMatching {x // p x})
    (B : PerfMatching {x // ¬ p x}) (h : ∀ x, ¬ p x → ¬ p ((glue A₁ B).mate x)) :
    (glue A₁ B).restrict (fun x => ¬ p x) h = B := by
  ext x
  exact glue_mate_neg A₁ B x

open Classical in
/-- The map on all ports that moves along the pairs of `B` and fixes the ports with `p`. -/
noncomputable def extMate (B : PerfMatching {x // ¬ p x}) (z : S) : S :=
  if h : p z then z else (B.mate ⟨z, h⟩).1

theorem extMate_pos (B : PerfMatching {x // ¬ p x}) {z : S} (h : p z) : B.extMate z = z :=
  dite_eq_left h

theorem extMate_neg (B : PerfMatching {x // ¬ p x}) {z : S} (h : ¬ p z) :
    B.extMate z = (B.mate ⟨z, h⟩).1 := dite_eq_right h

theorem extMate_involutive (B : PerfMatching {x // ¬ p x}) : Function.Involutive B.extMate := by
  intro z
  by_cases h : p z
  · rw [extMate_pos B h, extMate_pos B h]
  · rw [extMate_neg B h, extMate_neg B (B.mate ⟨z, h⟩).2]
    simp

end PerfMatching

open PerfMatching

/-- `x` and `y` lie in the same component of the multigraph `(S, M ⊔ B)`, where `B` is a
perfect matching of the ports without `p`. -/
def ChainConn (M : PerfMatching S) (B : PerfMatching {x // ¬ p x}) : S → S → Prop :=
  AltReach M.mate B.extMate

/-- The multigraph `(S, M ⊔ B)` has no cycle, where `B` is a perfect matching of the ports
without `p`: every port is connected to a port with `p`. -/
def NoCycleOn (M : PerfMatching S) (B : PerfMatching {x // ¬ p x}) : Prop :=
  ∀ y : S, ∃ x, p x ∧ ChainConn M B y x

theorem ChainConn.symm {M : PerfMatching S} {B : PerfMatching {x // ¬ p x}} {x y : S}
    (h : ChainConn M B x y) : ChainConn M B y x :=
  AltReach.symm M.involutive B.extMate_involutive h

theorem chainConn_iff_altConn {M : PerfMatching S} {B : PerfMatching {x // ¬ p x}}
    {x y : {x // p x} ⊕ {x // ¬ p x}} :
    ChainConn M B (splitPred p x) (splitPred p y) ↔
      AltConn (M.map (splitPred p).symm) B x y := by
  have hb : ∀ z, splitPred p (Sum.map id B.mate z) = B.extMate (splitPred p z) := by
    rintro (z | z)
    · exact (extMate_pos B z.2).symm
    · exact (extMate_neg B z.2).symm
  have hm : ∀ z, splitPred p ((M.map (splitPred p).symm).mate z) = M.mate (splitPred p z) := by
    intro z; simp
  constructor
  · intro h
    have := AltReach.lift (f' := (M.map (splitPred p).symm).mate) (g' := Sum.map id B.mate)
      (splitPred p).symm ?_ ?_ h
    · rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    · intro a
      obtain ⟨a, rfl⟩ := (splitPred p).surjective a
      rw [← hm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact AltReach.left _ _ _
    · intro a
      obtain ⟨a, rfl⟩ := (splitPred p).surjective a
      rw [← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact AltReach.right _ _ _
  · exact AltReach.lift (splitPred p) (fun a => hm a ▸ AltReach.left _ _ _)
      (fun a => hb a ▸ AltReach.right _ _ _)

/-- The one-type form of `NoCycle`. -/
theorem noCycleOn_iff_noCycle {M : PerfMatching S} {B : PerfMatching {x // ¬ p x}} :
    NoCycleOn M B ↔ NoCycle (M.map (splitPred p).symm) B := by
  constructor
  · intro h y
    obtain ⟨x, hx, hc⟩ := h y.1
    exact ⟨⟨x, hx⟩, (chainConn_iff_altConn (x := Sum.inr y) (y := Sum.inl ⟨x, hx⟩)).1 hc⟩
  · intro h y
    by_cases hy : p y
    · exact ⟨y, hy, AltReach.refl _⟩
    · obtain ⟨x, hx⟩ := h ⟨y, hy⟩
      exact ⟨x.1, x.2, (chainConn_iff_altConn (x := Sum.inr ⟨y, hy⟩) (y := Sum.inl x)).2 hx⟩

/-- `(S, M ⊔ B)` has no cycle iff no nonempty set of ports without `p` is a union of pairs of
`M` and a union of pairs of `B`. -/
theorem noCycleOn_iff_closed_sets {M : PerfMatching S} {B : PerfMatching {x // ¬ p x}} :
    NoCycleOn M B ↔ ∀ X : Set S, (∀ x ∈ X, ¬ p x) → (∀ x ∈ X, M.mate x ∈ X) →
      (∀ x (h : ¬ p x), x ∈ X → (B.mate ⟨x, h⟩).1 ∈ X) → X = ∅ := by
  constructor
  · intro h X hX hM hB
    refine Set.eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨x, hx, hc⟩ := h y
    refine hX x (AltReach.induct (P := (· ∈ X)) hc hy hM fun a ha => ?_) hx
    rw [extMate_neg B (hX a ha)]
    exact hB a _ ha
  · intro h y
    by_contra hy
    push Not at hy
    have := h {z | ChainConn M B y z} (fun x hx hp => hy x hp hx)
      (fun x hx => AltReach.trans hx (AltReach.left _ _ _))
      (fun x hp hx => AltReach.trans hx (extMate_neg B hp ▸ AltReach.right _ _ _))
    exact (this ▸ (show y ∈ {z | ChainConn M B y z} from AltReach.refl y) : y ∈ (∅ : Set S))

namespace PerfMatching

variable [Finite S]

/-- The matching `M / B` of the ports with `p` that `M` induces after contracting the perfect
matching `B` of the ports without `p`. -/
noncomputable def inducedOn (M : PerfMatching S) (B : PerfMatching {x // ¬ p x}) :
    PerfMatching {x // p x} := (M.map (splitPred p).symm).induced B

/-- The mate of `x` in `M / B` is the other port with `p` in the component of `x` in
`(S, M ⊔ B)`. -/
theorem inducedOn_mate_eq_iff {M : PerfMatching S} {B : PerfMatching {x // ¬ p x}}
    {x y : {x // p x}} : (M.inducedOn B).mate x = y ↔ y ≠ x ∧ ChainConn M B x.1 y.1 :=
  induced_mate_eq_iff.trans (and_congr_right fun _ =>
    (chainConn_iff_altConn (x := Sum.inl x) (y := Sum.inl y)).symm)

/-- A pair of `M` whose two ports have `p` is a pair of `M / B`. -/
theorem inducedOn_mate_of_pos {M : PerfMatching S} (B : PerfMatching {x // ¬ p x})
    {x : {x // p x}} (h : p (M.mate x.1)) : (M.inducedOn B).mate x = ⟨M.mate x.1, h⟩ :=
  inducedOn_mate_eq_iff.2
    ⟨fun h' => M.mate_ne x.1 (congrArg Subtype.val h'), AltReach.left _ _ _⟩

/-- **Lemma `lem:contract` (Contraction), one set of ports.**  Let `A₁` be a perfect matching
of the ports with `p` (at least one) and `B` a perfect matching of the other ports.  Then
`A₁ ∪ B` closes `M` iff `(S, M ⊔ B)` has no cycle and `A₁` closes `M / B`. -/
theorem glue_closes_iff (hp : ∃ x, p x) {A₁ : PerfMatching {x // p x}}
    {B : PerfMatching {x // ¬ p x}} {M : PerfMatching S} :
    (glue A₁ B).Closes M ↔ NoCycleOn M B ∧ A₁.Closes (M.inducedOn B) := by
  have : Nonempty {x // p x} := let ⟨x, hx⟩ := hp; ⟨⟨x, hx⟩⟩
  rw [noCycleOn_iff_noCycle, inducedOn, ← sum_closes_iff, ← closes_map (splitPred p),
    map_map_symm]
  rfl

/-- If `(S, M ⊔ B)` has no cycle, then a flexible set of matchings of the (at least one) other
ports has a member `A₁` for which `A₁ ∪ B` closes `M`. -/
theorem exists_glue_closes_of_noCycleOn (hp : ∃ x, p x) {𝒜 : Set (PerfMatching {x // p x})}
    (h𝒜 : Flexible 𝒜) {B : PerfMatching {x // ¬ p x}} {M : PerfMatching S}
    (hn : NoCycleOn M B) : ∃ A₁ ∈ 𝒜, (glue A₁ B).Closes M :=
  let ⟨A₁, hA₁, hc⟩ := h𝒜 (M.inducedOn B)
  ⟨A₁, hA₁, (glue_closes_iff hp).2 ⟨hn, hc⟩⟩

/-- **Lemma `lem:choices`, two groups inside one set of ports.** -/
theorem exists_glue_closes {𝒜 : Set (PerfMatching {x // p x})}
    {ℬ : Set (PerfMatching {x // ¬ p x})} (h𝒜 : Flexible 𝒜) (hℬ : Flexible ℬ)
    (hne : ℬ.Nonempty) {M : PerfMatching S} (hM : ∃ x, p x ∧ ¬ p (M.mate x)) :
    ∃ A ∈ 𝒜, ∃ B ∈ ℬ, (glue A B).Closes M := by
  obtain ⟨x, hx, hx'⟩ := hM
  obtain ⟨A, hA, B, hB, hc⟩ := exists_sum_closes h𝒜 hℬ hne
    (M := M.map (splitPred p).symm) ⟨⟨x, hx⟩, ⟨M.mate x, hx'⟩, by
      simp [splitPred_symm_of_neg hx']⟩
  refine ⟨A, hA, B, hB, ?_⟩
  rw [← closes_map (splitPred p), map_map_symm] at hc
  exact hc

/-- **Lemma `finite:suppress` (i) (Suppression).**  Let `A` and `M` be perfect matchings of
`S`, and let the ports with `p` be a nonempty union of pairs of `A`; let `B` be the set of the
other pairs of `A`.  Then `A` closes `M` iff `(S, M ⊔ B)` has no cycle and `A \ B` closes
`M / B`. -/
theorem closes_iff_restrict (hp : ∃ x, p x) {A M : PerfMatching S}
    (h : ∀ x, p x → p (A.mate x)) :
    A.Closes M ↔ NoCycleOn M (A.restrict (fun x => ¬ p x) (closed_compl h)) ∧
      (A.restrict p h).Closes
        (M.inducedOn (A.restrict (fun x => ¬ p x) (closed_compl h))) := by
  rw [← glue_closes_iff hp, glue_restrict]

/-- **Lemma `finite:suppress` (i)** with the hypothesis of the paper that `(S, M ⊔ B)` has no
cycle. -/
theorem closes_iff_of_noCycleOn (hp : ∃ x, p x) {A M : PerfMatching S}
    (h : ∀ x, p x → p (A.mate x))
    (hn : NoCycleOn M (A.restrict (fun x => ¬ p x) (closed_compl h))) :
    A.Closes M ↔ (A.restrict p h).Closes
        (M.inducedOn (A.restrict (fun x => ¬ p x) (closed_compl h))) :=
  (closes_iff_restrict hp h).trans (and_iff_right hn)

/-! ### Removing one pair -/

/-- The matching of `S \ {a, b}` obtained from `A` by removing the two different pairs at `a`
and `b` and joining the remaining two ports `A.mate a` and `A.mate b` to a pair. -/
noncomputable def joinPairs (A : PerfMatching S) (a b : S) (hab : a ≠ b) (h : A.mate a ≠ b) :
    PerfMatching {x // x ≠ a ∧ x ≠ b} := by
  classical
  exact
  { mate := fun x =>
      if h1 : A.mate x.1 = a then ⟨A.mate b, fun h' => h (A.mate_eq_comm.1 h'), A.mate_ne b⟩
      else if h2 : A.mate x.1 = b then ⟨A.mate a, A.mate_ne a, h⟩
      else ⟨A.mate x.1, h1, h2⟩
    mate_mate := by
      rintro ⟨x, hx⟩
      by_cases h1 : A.mate x = a
      · simp [h1, hab.symm, ← A.mate_eq_iff.1 h1]
      · by_cases h2 : A.mate x = b
        · simp [h2, hab.symm, ← A.mate_eq_iff.1 h2]
        · simp [h1, h2, hx.1, hx.2]
    mate_ne := by
      rintro ⟨x, hx⟩
      by_cases h1 : A.mate x = a
      · have : x = A.mate a := A.mate_eq_iff.1 h1
        subst this
        simp [hab.symm]
      · by_cases h2 : A.mate x = b
        · have : x = A.mate b := A.mate_eq_iff.1 h2
          subst this
          simp [hab.symm, hab]
        · simp [h1, h2] }

omit [Finite S] in
theorem joinPairs_mate_of_ne (A : PerfMatching S) {a b : S} (hab : a ≠ b) (h : A.mate a ≠ b)
    (x : {x // x ≠ a ∧ x ≠ b}) (h1 : A.mate x.1 ≠ a) (h2 : A.mate x.1 ≠ b) :
    ((A.joinPairs a b hab h).mate x).1 = A.mate x.1 := by
  simp [joinPairs, h1, h2]

omit [Finite S] in
theorem joinPairs_mate_left (A : PerfMatching S) {a b : S} (hab : a ≠ b) (h : A.mate a ≠ b) :
    ((A.joinPairs a b hab h).mate ⟨A.mate a, A.mate_ne a, h⟩).1 = A.mate b := by
  simp [joinPairs]

omit [Finite S] in
theorem joinPairs_mate_right (A : PerfMatching S) {a b : S} (hab : a ≠ b) (h : A.mate a ≠ b) :
    ((A.joinPairs a b hab h).mate
      ⟨A.mate b, fun h' => h (A.mate_eq_comm.1 h'), A.mate_ne b⟩).1 = A.mate a := by
  simp [joinPairs, hab.symm]

omit [Finite S] in
/-- The set `S \ {a, A.mate a}` is a union of pairs of `A`. -/
theorem removePair_closed {A : PerfMatching S} {a b : S} (h : A.mate a = b) :
    ∀ x, (x ≠ a ∧ x ≠ b) → A.mate x ≠ a ∧ A.mate x ≠ b := by
  rintro x ⟨h1, h2⟩
  subst h
  exact ⟨fun h => h2 (A.mate_eq_iff.1 h), fun h => h1 (A.injective h)⟩

/-- The matching `A` without its pair `{a, b}`. -/
def removePair (A : PerfMatching S) (a b : S) (h : A.mate a = b) :
    PerfMatching {x // x ≠ a ∧ x ≠ b} := A.restrict _ (removePair_closed h)

omit [Finite S] in
@[simp] theorem removePair_mate_val (A : PerfMatching S) {a b : S} (h : A.mate a = b)
    (x : {x // x ≠ a ∧ x ≠ b}) : ((A.removePair a b h).mate x).1 = A.mate x.1 := rfl

omit [Finite S] in
/-- **Lemma `finite:suppress` (i), last sentence.**  For a single pair `{a, b}` of `A`, the
multigraph `(S, M ⊔ {{a, b}})` has no cycle exactly when `{a, b}` is not a pair of `M`. -/
theorem noCycleOn_pair_iff {A M : PerfMatching S} {a b : S} (h : A.mate a = b) :
    NoCycleOn M (A.restrict (fun x => ¬ (x ≠ a ∧ x ≠ b)) (closed_compl (removePair_closed h)))
      ↔ M.mate a ≠ b := by
  rw [noCycleOn_iff_closed_sets]
  have hcov : ∀ x, ¬ (x ≠ a ∧ x ≠ b) ↔ x = a ∨ x = b := fun x => by tauto
  constructor
  · intro hX hM
    have := hX {a, b} (fun x hx => (hcov x).2 hx) ?_ ?_
    · exact (this ▸ Or.inl rfl : a ∈ (∅ : Set S))
    · rintro x (rfl | rfl)
      · exact Or.inr hM
      · exact Or.inl (M.mate_eq_comm.1 hM)
    · rintro x - (rfl | rfl)
      · exact Or.inr h
      · exact Or.inl (A.mate_eq_comm.1 h)
  · intro hM X hX hXM hXA
    by_contra hne
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.1 hne
    have ha : a ∈ X := by
      rcases (hcov x).1 (hX x hx) with rfl | rfl
      · exact hx
      · have := hXA _ (hX _ hx) hx
        rwa [restrict_mate_val, A.mate_eq_comm.1 h] at this
    rcases (hcov _).1 (hX _ (hXM a ha)) with h' | h'
    · exact M.mate_ne a h'
    · exact hM h'

/-- The matching `M / {{a, b}}` for a single pair `{a, b}` of `A` that is not a pair of `M`:
the other ports of the pairs of `M` at `a` and `b` are joined. -/
theorem inducedOn_pair {A M : PerfMatching S} {a b : S} (h : A.mate a = b)
    (hM : M.mate a ≠ b) :
    M.inducedOn (A.restrict (fun x => ¬ (x ≠ a ∧ x ≠ b)) (closed_compl (removePair_closed h)))
      = M.joinPairs a b (fun h' => A.mate_ne a (h.trans h'.symm)) hM := by
  have hab : a ≠ b := fun h' => A.mate_ne a (h.trans h'.symm)
  set B := A.restrict (fun x => ¬ (x ≠ a ∧ x ≠ b)) (closed_compl (removePair_closed h)) with hB
  have key : ChainConn M B (M.mate a) (M.mate b) := by
    have h1 : ChainConn M B (M.mate a) a := by
      have := AltReach.left M.mate B.extMate (M.mate a)
      rwa [M.mate_mate] at this
    have h2 : ChainConn M B a b := by
      have := AltReach.right M.mate B.extMate a
      rwa [extMate_neg B (by simp), hB, restrict_mate_val, h] at this
    exact AltReach.trans h1 (AltReach.trans h2 (AltReach.left _ _ _))
  ext1 x
  refine inducedOn_mate_eq_iff.2 ⟨mate_ne _ x, ?_⟩
  by_cases h1 : M.mate x.1 = a
  · obtain rfl : x = ⟨M.mate a, M.mate_ne a, hM⟩ := Subtype.ext (M.mate_eq_iff.1 h1)
    rw [joinPairs_mate_left]
    exact key
  · by_cases h2 : M.mate x.1 = b
    · obtain rfl : x = ⟨M.mate b, fun h' => hM (M.mate_eq_comm.1 h'), M.mate_ne b⟩ :=
        Subtype.ext (M.mate_eq_iff.1 h2)
      rw [joinPairs_mate_right]
      exact key.symm
    · rw [joinPairs_mate_of_ne M hab hM x h1 h2]
      exact AltReach.left _ _ _

/-- **Lemma `finite:suppress` (i), one pair.**  Let `{a, b}` be a pair of `A` that is not a
pair of `M`, and let `S` have a further port.  Then `A` closes `M` iff `A \ {{a, b}}` closes
the matching obtained from `M` by replacing the pairs `{a, a'}`, `{b, b'}` by `{a', b'}`. -/
theorem closes_iff_removePair {A M : PerfMatching S} {a b : S} (h : A.mate a = b)
    (hM : M.mate a ≠ b) :
    A.Closes M ↔ (A.removePair a b h).Closes
      (M.joinPairs a b (fun h' => A.mate_ne a (h.trans h'.symm)) hM) := by
  rw [← inducedOn_pair h hM]
  exact closes_iff_of_noCycleOn ⟨M.mate a, M.mate_ne a, hM⟩ (removePair_closed h)
    ((noCycleOn_pair_iff h).2 hM)

/-- **Lemma `finite:suppress` (ii) (Identification).**  Let `{a, b} ∈ M` and let `{a, a'}` and
`{b, b'}` be two different pairs of `A`.  Then `A` closes `M` iff the matching obtained from `A`
by replacing these two pairs by `{a', b'}` closes `M \ {{a, b}}`. -/
theorem closes_iff_joinPairs {A M : PerfMatching S} {a b : S} (h : M.mate a = b)
    (hA : A.mate a ≠ b) :
    A.Closes M ↔ (A.joinPairs a b (fun h' => M.mate_ne a (h.trans h'.symm)) hA).Closes
      (M.removePair a b h) := by
  rw [closes_comm, closes_iff_removePair h hA, closes_comm]

end PerfMatching

end Eppdc
