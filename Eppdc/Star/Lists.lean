module

public import Eppdc.Star.Composition
public import Eppdc.Matchings.Lists

/-!
# Exchanges of assignments (Lemma `branch:rows`) and lists of allowed values

* `PartialAssignment X T St`: a partial assignment on a set of sources `X` and targets `T`; there is
  no stop if `St` is empty, and there are two copies of one stop if `St` has one element.
* `labelGraph Ω σ`: the graph of `branch:rows` on the labels.
* `exchanges`: Lemma `branch:rows`.
* `Allowed al`: the assignments in which every source `x` has a label `λ` with `al x λ`.
* `flexibleExt_of_lists`: Lemmas `branch:composition` and `branch:rows` for the assignments given by
  lists of allowed values that are chosen independently in the groups.
-/

@[expose] public section

namespace Eppdc.Star

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

/-! ### Partial assignments -/

section Partial

variable {X T St : Type*}

/-- A partial assignment on the set of the sources `X` and the targets `T`: a bijection from the
sources to the targets together with the two copies `(s, false)`, `(s, true)` of the stop `s : St`.
In the paper `St` has at most one element. -/
abbrev PartialAssignment (X T St : Type*) := X ≃ T ⊕ (St × Bool)

/-- The matching of a partial assignment: every target is paired with the source to which it is
assigned, and the two sources that are assigned the stops are paired. -/
def partialMatching (σ : PartialAssignment X T St) : PerfMatching (X ⊕ T) :=
  rowMatching (Equiv.refl _) σ

/-- The label of a value: the target itself, or the common symbol of the two stops. -/
def valueLabel : T ⊕ (St × Bool) → T ⊕ St := rowLabel (Equiv.refl _)

@[simp] theorem valueLabel_inl (y : T) : valueLabel (St := St) (Sum.inl y) = Sum.inl y := rfl

@[simp] theorem valueLabel_inr (s : St × Bool) : valueLabel (T := T) (Sum.inr s) = Sum.inr s.1 := rfl

/-- The graph of `branch:rows` on the set of labels: two different labels `λ`, `μ` are adjacent if
there are a source with label `λ` and a source with label `μ` such that exchanging the values of
these two sources gives a member of `Ω`. -/
def labelGraph (Ω : Set (PartialAssignment X T St)) (σ : PartialAssignment X T St) :
    SimpleGraph (T ⊕ St) := exchangeGraph (Equiv.refl _) (fun _ => ()) Ω σ

theorem labelGraph_adj [DecidableEq X] {Ω : Set (PartialAssignment X T St)}
    {σ : PartialAssignment X T St} {a b : T ⊕ St} : (labelGraph Ω σ).Adj a b ↔ a ≠ b ∧
      ∃ x x', valueLabel (σ x) = a ∧ valueLabel (σ x') = b ∧ (Equiv.swap x x').trans σ ∈ Ω := by
  constructor
  · rintro ⟨h, x, x', -, h1, h2, h3⟩
    exact ⟨h, x, x', h2, h3, exchangeable_iff.1 h1⟩
  · rintro ⟨h, x, x', h1, h2, h3⟩
    exact ⟨h, x, x', rfl, exchangeable_iff.2 h3, h1, h2⟩

/-- **Lemma `branch:rows` (Exchanges of assignments).**  Let `Ω` be a nonempty set of partial
assignments such that for every `σ ∈ Ω` the graph on the set of labels is connected.  Then the set
of the matchings of the members of `Ω` is flexible. -/
theorem exchanges [Finite X] [Finite T] {Ω : Set (PartialAssignment X T St)} (hne : Ω.Nonempty)
    (h : ∀ σ ∈ Ω, (labelGraph Ω σ).Preconnected) : Flexible (partialMatching '' Ω) :=
  flexible_rows (Equiv.refl _) (fun _ => ()) hne h

end Partial

/-! ### Assignments given by lists -/

section Lists

variable {l r : ℕ} {κ : Type*}

/-- The label of a value of an assignment: a target or the stop. -/
abbrev label (w : Place l r ⊕ Bool) : Place l r ⊕ Unit := rowLabel (stopCl l r) w

/-- The assignments in which the label of every source belongs to the list of this source. -/
def Allowed (al : Source l r → Place l r ⊕ Unit → Prop) : Set (Assignment l r) :=
  {σ | ∀ x, al x (label (σ x))}

/-- The values of the sources `x` and `x'` have the same label, or they may be exchanged. -/
def Step (al : Source l r → Place l r ⊕ Unit → Prop) (σ : Assignment l r) (x x' : Source l r) :
    Prop :=
  label (σ x) = label (σ x') ∨ (al x (label (σ x')) ∧ al x' (label (σ x)))

theorem Allowed.swap {al : Source l r → Place l r ⊕ Unit → Prop} {σ : Assignment l r}
    (h : σ ∈ Allowed al) {x x' : Source l r} (h1 : al x (label (σ x'))) (h2 : al x' (label (σ x))) :
    (Equiv.swap x x').trans σ ∈ Allowed al := by
  intro z
  rw [Equiv.trans_apply]
  by_cases e1 : z = x
  · rw [e1, Equiv.swap_apply_left]; exact h1
  by_cases e2 : z = x'
  · rw [e2, Equiv.swap_apply_right]; exact h2
  · rw [Equiv.swap_apply_of_ne_of_ne e1 e2]; exact h z

section Groups

variable (γ : Source l r ⊕ Place l r → κ) (t₀ : κ)

/-- The sources of a group. -/
abbrev GSource (t : κ) : Type := {x : Source l r // γ (Sum.inl x) = t}

/-- The targets of a group. -/
abbrev GTarget (t : κ) : Type := {y : Place l r // γ (Sum.inr y) = t}

/-- The stop, if it belongs to the group. -/
abbrev GStop (t : κ) : Type := {_u : Unit // t₀ = t}

/-- The values in a group as values of an assignment. -/
def gval {t : κ} : GTarget γ t ⊕ (GStop t₀ t × Bool) → Place l r ⊕ Bool :=
  Sum.map Subtype.val Prod.snd

/-- The labels in a group as labels of an assignment. -/
def glab {t : κ} : GTarget γ t ⊕ GStop t₀ t → Place l r ⊕ Unit := Sum.map Subtype.val fun _ => ()

theorem gval_injective {t : κ} : Function.Injective (gval γ t₀ (t := t)) := by
  rintro (y | ⟨s, b⟩) (y' | ⟨s', b'⟩) h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective h))
  · cases h
  · cases h
  · obtain rfl : b = b' := Sum.inr_injective h
    rw [Subsingleton.elim s s']

theorem glab_injective {t : κ} : Function.Injective (glab γ t₀ (t := t)) := by
  rintro (y | s) (y' | s') h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective h))
  · cases h
  · cases h
  · rw [Subsingleton.elim s s']

theorem label_gval {t : κ} (w : GTarget γ t ⊕ (GStop t₀ t × Bool)) :
    label (gval γ t₀ w) = glab γ t₀ (valueLabel w) := by
  rcases w with y | ⟨s, b⟩ <;> rfl

/-- The group of a value. -/
def vgroup : Place l r ⊕ Bool → κ := Sum.elim (fun y => γ (Sum.inr y)) fun _ => t₀

theorem vgroup_gval {t : κ} (w : GTarget γ t ⊕ (GStop t₀ t × Bool)) :
    vgroup γ t₀ (gval γ t₀ w) = t := by
  rcases w with y | ⟨s, b⟩
  · exact y.2
  · exact s.2

theorem exists_gval {t : κ} {w : Place l r ⊕ Bool} (h : vgroup γ t₀ w = t) :
    ∃ w', gval γ t₀ (t := t) w' = w := by
  rcases w with y | b
  · exact ⟨Sum.inl ⟨y, h⟩, rfl⟩
  · exact ⟨Sum.inr (⟨(), h⟩, b), rfl⟩

/-- The partial assignments on the group `t` that are induced by the assignments in `Allowed al`. -/
def groupSet (al : Source l r → Place l r ⊕ Unit → Prop) (t : κ) :
    Set (PartialAssignment (GSource γ t) (GTarget γ t) (GStop t₀ t)) :=
  {f | ∃ σ ∈ Allowed al, ∀ x, gval γ t₀ (f x) = σ x.1}

variable {γ t₀} {al : Source l r → Place l r ⊕ Unit → Prop}

theorem vgroup_of_al (h1 : ∀ x y, al x (Sum.inl y) → γ (Sum.inl x) = γ (Sum.inr y))
    (h2 : ∀ x, al x (Sum.inr ()) → γ (Sum.inl x) = t₀) {x : Source l r} {w : Place l r ⊕ Bool}
    (h : al x (label w)) : vgroup γ t₀ w = γ (Sum.inl x) := by
  rcases w with y | b
  · exact (h1 x y h).symm
  · exact (h2 x h).symm

theorem groupSet_nonempty (h1 : ∀ x y, al x (Sum.inl y) → γ (Sum.inl x) = γ (Sum.inr y))
    (h2 : ∀ x, al x (Sum.inr ()) → γ (Sum.inl x) = t₀) (hne : (Allowed al).Nonempty) (t : κ) :
    (groupSet γ t₀ al t).Nonempty := by
  obtain ⟨σ, hσ⟩ := hne
  have key : ∀ x : GSource γ t, ∃ w', gval γ t₀ (t := t) w' = σ x.1 := fun x =>
    exists_gval γ t₀ ((vgroup_of_al h1 h2 (hσ x.1)).trans x.2)
  choose f hf using key
  refine ⟨Equiv.ofBijective f ⟨fun x x' h => ?_, fun w => ?_⟩, σ, hσ, hf⟩
  · exact Subtype.ext (σ.injective (by rw [← hf, ← hf, h]))
  · have hx : γ (Sum.inl (σ.symm (gval γ t₀ w))) = t := by
      rw [← vgroup_of_al h1 h2 (hσ _), Equiv.apply_symm_apply, vgroup_gval]
    exact ⟨⟨_, hx⟩, gval_injective γ t₀ (by rw [hf]; exact Equiv.apply_symm_apply _ _)⟩

theorem groupSet_connected (h1 : ∀ x y, al x (Sum.inl y) → γ (Sum.inl x) = γ (Sum.inr y))
    (h2 : ∀ x, al x (Sum.inr ()) → γ (Sum.inl x) = t₀)
    (hconn : ∀ σ ∈ Allowed al, ∀ x x', γ (Sum.inl x) = γ (Sum.inl x') →
      Relation.ReflTransGen (Step al σ) x x') {t : κ}
    {f : PartialAssignment (GSource γ t) (GTarget γ t) (GStop t₀ t)} (hf : f ∈ groupSet γ t₀ al t) :
    (labelGraph (groupSet γ t₀ al t) f).Preconnected := by
  classical
  obtain ⟨σ, hσ, hfσ⟩ := hf
  have hlab : ∀ x : GSource γ t, glab γ t₀ (valueLabel (f x)) = label (σ x.1) := fun x => by
    rw [← hfσ, label_gval]
  have hsurj : ∀ a : GTarget γ t ⊕ GStop t₀ t, ∃ x, valueLabel (f x) = a := by
    rintro (y | s)
    · exact ⟨f.symm (Sum.inl y), by rw [Equiv.apply_symm_apply]; rfl⟩
    · exact ⟨f.symm (Sum.inr (s, true)), by rw [Equiv.apply_symm_apply]; rfl⟩
  have key : ∀ (x : GSource γ t) (z : Source l r), Relation.ReflTransGen (Step al σ) x.1 z →
      ∃ hz : γ (Sum.inl z) = t, (labelGraph (groupSet γ t₀ al t) f).Reachable (valueLabel (f x))
        (valueLabel (f ⟨z, hz⟩)) := by
    intro x z h
    induction h with
    | refl => exact ⟨x.2, SimpleGraph.Reachable.refl _⟩
    | @tail a b _ hab ih =>
      obtain ⟨ha, ih⟩ := ih
      have hb : γ (Sum.inl b) = t := by
        rcases hab with h | ⟨h, -⟩
        · have h3 := hσ b
          rw [← h] at h3
          rw [← vgroup_of_al h1 h2 h3, vgroup_of_al h1 h2 (hσ a), ha]
        · rw [← vgroup_of_al h1 h2 (hσ b), vgroup_of_al h1 h2 h, ha]
      refine ⟨hb, ih.trans ?_⟩
      by_cases hl : valueLabel (f ⟨a, ha⟩) = valueLabel (f ⟨b, hb⟩)
      · rw [hl]
      · refine SimpleGraph.Adj.reachable (labelGraph_adj.2 ⟨hl, _, _, rfl, rfl, ?_⟩)
        obtain ⟨h3, h4⟩ := hab.resolve_left fun h => hl (glab_injective γ t₀ (by
          rw [hlab, hlab]; exact h))
        refine ⟨_, Allowed.swap hσ h3 h4, fun z => ?_⟩
        rw [Equiv.trans_apply, Equiv.trans_apply, hfσ]
        exact congrArg σ
          (Subtype.val_injective.swap_apply (⟨a, ha⟩ : GSource γ t) ⟨b, hb⟩ z).symm
  intro a b
  obtain ⟨x, rfl⟩ := hsurj a
  obtain ⟨x', rfl⟩ := hsurj b
  exact (key x x'.1 (hconn σ hσ _ _ (x.2.trans x'.2.symm))).2

/-- The ports of a group. -/
def groupPort (γ : Source l r ⊕ Place l r → κ) (t : κ) :
    GSource γ t ⊕ GTarget γ t ≃ {z // γ z = t} where
  toFun := Sum.elim (fun x => ⟨Sum.inl x.1, x.2⟩) fun y => ⟨Sum.inr y.1, y.2⟩
  invFun z := match z with
    | ⟨Sum.inl x, h⟩ => Sum.inl ⟨x, h⟩
    | ⟨Sum.inr y, h⟩ => Sum.inr ⟨y, h⟩
  left_inv := by rintro (x | y) <;> rfl
  right_inv := by rintro ⟨x | y, h⟩ <;> rfl

/-- Independent choices of partial assignments in the groups form an allowed assignment. -/
theorem exists_glued
    (f : ∀ t, PartialAssignment (GSource γ t) (GTarget γ t) (GStop t₀ t))
    (hf : ∀ t, f t ∈ groupSet γ t₀ al t) :
    ∃ σ ∈ Allowed al, (sigma fun t => (partialMatching (f t)).map (groupPort γ t)).map
      (Equiv.sigmaFiberEquiv γ) = assignMatching σ := by
  let m : Source l r → Place l r ⊕ Bool := fun x => gval γ t₀ (f _ ⟨x, rfl⟩)
  have hm : ∀ t (x : GSource γ t), m x.1 = gval γ t₀ (f t x) := by
    rintro _ ⟨x, rfl⟩; rfl
  have hg : ∀ x, vgroup γ t₀ (m x) = γ (Sum.inl x) := fun x => vgroup_gval γ t₀ _
  have hinj : Function.Injective m := by
    intro x x' h
    have h3 : γ (Sum.inl x') = γ (Sum.inl x) := by rw [← hg, ← hg, h]
    have h4 := hm _ ⟨x', h3⟩
    have h5 := gval_injective γ t₀ (h.trans h4)
    exact congrArg Subtype.val ((f _).injective h5)
  obtain ⟨σ₀, -⟩ := hf (γ (Sum.inl (Sum.inr true)))
  let σ : Assignment l r :=
    Equiv.ofBijective m ⟨hinj, (Finite.injective_iff_surjective_of_equiv σ₀).1 hinj⟩
  refine ⟨σ, fun x => ?_, ?_⟩
  · obtain ⟨σ', hσ', h3⟩ := hf (γ (Sum.inl x))
    have h4 : σ x = σ' x := h3 ⟨x, rfl⟩
    rw [h4]; exact hσ' x
  · symm
    refine rowMatching_eq (stopCl l r) σ fun z => ?_
    have key : ∀ t (w : GSource γ t ⊕ GTarget γ t),
        portLabel (stopCl l r) σ (groupPort γ t w).1 =
          glab γ t₀ (portLabel (Equiv.refl _) (f t) w) := by
      rintro t (x | y)
      · change label (m x.1) = glab γ t₀ (valueLabel (f t x))
        rw [hm, label_gval]
      · rfl
    obtain ⟨⟨t, z⟩, rfl⟩ := (Equiv.sigmaFiberEquiv γ).surjective z
    obtain ⟨w, rfl⟩ := (groupPort γ t).surjective z
    rw [map_mate_apply]
    change portLabel _ σ (((partialMatching (f t)).map (groupPort γ t)).mate (groupPort γ t w)).1 =
      portLabel _ σ (groupPort γ t w).1
    rw [map_mate_apply, key, key]
    exact congrArg _ (portLabel_mate (Equiv.refl _) (f t) w)

end Groups

variable {V : Type u} [DecidableEq V] {E : OGraph V} {v : V} {ι : Type*}

/-- **Lemmas `branch:composition` and `branch:rows` for lists of allowed values.**  The set of all
sources and targets is partitioned into the groups `{z | γ z = t}`, and the stop belongs to the group
`t₀`.  The relation `al x a` says that the source `x` may be assigned the label `a`; the label then
belongs to the group of `x`.  Suppose that all allowed assignments are admissible, that there is one,
and that in every allowed assignment any two sources of a group are connected by exchanges and by
equality of labels.  If the graph of groups is connected, then the order of `E` is flexible. -/
theorem flexibleExt_of_lists [Finite κ] (A : Arrangement E v l r ι)
    (γ : Source l r ⊕ Place l r → κ) (t₀ : κ) {al : Source l r → Place l r ⊕ Unit → Prop}
    (h1 : ∀ x y, al x (Sum.inl y) → γ (Sum.inl x) = γ (Sum.inr y))
    (h2 : ∀ x, al x (Sum.inr ()) → γ (Sum.inl x) = t₀)
    (hadm : ∀ σ ∈ Allowed al, A.Admissible σ) (hne : (Allowed al).Nonempty)
    (hconn : ∀ σ ∈ Allowed al, ∀ x x', γ (Sum.inl x) = γ (Sum.inl x') →
      Relation.ReflTransGen (Step al σ) x x')
    (hlink : (linkGraph A γ).Preconnected) : A.FlexibleExt := by
  refine composition A γ (𝒜 := fun t => PerfMatching.map (groupPort γ t) ''
    (partialMatching '' groupSet γ t₀ al t)) (fun t => ?_) (fun t => ?_) (fun B hB => ?_) hlink
  · exact (flexible_image_map _).2 (exchanges (groupSet_nonempty h1 h2 hne t)
      fun f hf => groupSet_connected h1 h2 hconn hf)
  · exact ((groupSet_nonempty h1 h2 hne t).image _).image _
  · have : ∀ t, ∃ f ∈ groupSet γ t₀ al t, (partialMatching f).map (groupPort γ t) = B t := by
      intro t
      obtain ⟨_, ⟨f, hf, rfl⟩, h⟩ := hB t
      exact ⟨f, hf, h⟩
    choose f hf hfB using this
    obtain ⟨σ, hσ, h⟩ := exists_glued f hf
    refine ⟨σ, hadm σ hσ, ?_⟩
    rw [← h]
    exact congrArg (fun B => (sigma B).map (Equiv.sigmaFiberEquiv γ)) (funext fun t => (hfB t).symm)

/-- The admissibility of all allowed assignments in terms of the lists. -/
theorem admissible_of_lists {A : Arrangement E v l r ι} {al : Source l r → Place l r ⊕ Unit → Prop}
    (hp : ∀ i, ¬ al (Sum.inr true) (Sum.inl (Sum.inl i)))
    (hm : ∀ i, ¬ al (Sum.inr false) (Sum.inl (Sum.inr i)))
    (hr : ∀ j i, al (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inr i)) →
      i < j ∧ A.unitAt (Sum.inr i) ≠ A.unitAt (Sum.inr j))
    (hl : ∀ j i, al (Sum.inl (Sum.inl j)) (Sum.inl (Sum.inl i)) →
      j < i ∧ A.unitAt (Sum.inl i) ≠ A.unitAt (Sum.inl j)) :
    ∀ σ ∈ Allowed al, A.Admissible σ := by
  intro σ hσ
  have key : ∀ x X, σ x = Sum.inl X → al x (Sum.inl X) := fun x X h => by
    have := hσ x
    rwa [h] at this
  refine ⟨fun X h => ?_, fun X h => ?_, fun j i h => hr j i (key _ _ h),
    fun j i h => hl j i (key _ _ h)⟩
  · rcases X with i | i
    · exact absurd (key _ _ h) (hp i)
    · exact ⟨i, rfl⟩
  · rcases X with i | i
    · exact ⟨i, rfl⟩
    · exact absurd (key _ _ h) (hm i)

/-- With one group the graph of groups is connected, because every main group contains a
departure. -/
theorem linkGraph_unit (A : Arrangement E v l r ι) :
    (linkGraph A fun _ => ()).Preconnected := by
  have key : ∀ a, (linkGraph A fun _ => ()).Reachable (Sum.inl ()) a := by
    rintro (⟨⟩ | j)
    · exact SimpleGraph.Reachable.refl _
    · obtain ⟨X, rfl⟩ := A.unitAt_surjective j
      exact (linkGraph_target A (fun _ => ()) X).reachable
  exact fun a b => (key a).symm.trans (key b)

/-- Pigeonhole principle: if the sources `f a`, for `a : α`, can only be assigned stops and targets
`g b`, for `b : β`, and if `β` has fewer elements than `α`, then one of these sources is assigned a
stop. -/
theorem exists_stop {α β : Type*} [Fintype α] [Fintype β] (σ : Assignment l r) {f : α → Source l r}
    (hf : Function.Injective f) {g : β → Place l r} (hcard : Fintype.card β < Fintype.card α)
    (h : ∀ a y, σ (f a) = Sum.inl y → ∃ b, g b = y) : ∃ a b, σ (f a) = Sum.inr b := by
  by_contra hno
  push Not at hno
  have : ∀ a, ∃ b, σ (f a) = Sum.inl (g b) := fun a => by
    rcases hy : σ (f a) with y | b
    · obtain ⟨b, rfl⟩ := h a y hy; exact ⟨b, rfl⟩
    · exact absurd hy (hno a b)
  choose c hc using this
  have hinj : Function.Injective c := fun a a' e => hf (σ.injective (by rw [hc, hc, e]))
  exact absurd (Fintype.card_le_of_injective c hinj) (not_le.2 hcard)

/-- Two sources that are assigned stops have the same label. -/
theorem step_stop {al : Source l r → Place l r ⊕ Unit → Prop} {σ : Assignment l r}
    {x x' : Source l r} {b b' : Bool} (h : σ x = Sum.inr b) (h' : σ x' = Sum.inr b') :
    Step al σ x x' := Or.inl (by rw [h, h']; rfl)

/-! ### Rows with all bijections -/

/-- The lists of rows in which all bijections are allowed: the source `x` may be assigned all targets
of its row `ρ x`, and a stop if `st (ρ x)` holds. -/
def rowList {R : Type*} (ρ : Source l r → R) (ρ' : Place l r → R) (st : R → Prop)
    (x : Source l r) (a : Place l r ⊕ Unit) : Prop := Sum.elim (fun y => ρ x = ρ' y) (fun _ => st (ρ x)) a

/-- Two sources of a row may exchange their values. -/
theorem step_of_row {R : Type*} {ρ : Source l r → R} {ρ' : Place l r → R} {st : R → Prop}
    {σ : Assignment l r} (hσ : σ ∈ Allowed (rowList ρ ρ' st)) {x x' : Source l r} (h : ρ x = ρ x') :
    Step (rowList ρ ρ' st) σ x x' := by
  have key : ∀ x x', ρ x = ρ x' → rowList ρ ρ' st x (label (σ x')) := by
    intro x x' h
    have := hσ x'
    rcases hw : σ x' with y | b <;> rw [hw] at this
    · exact h.trans this
    · exact (congrArg st h).mpr this
  exact Or.inr ⟨key _ _ h, key _ _ h.symm⟩

end Lists

end Eppdc.Star
