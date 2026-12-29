module

public import Eppdc.Matchings.Basic

/-!
# Contraction (Lemma `lem:contract`)

For a perfect matching `M` of `S₁ ⊕ S₂` and a perfect matching `B` of `S₂`:

* `AltConn M B` is the relation "in the same component of `(S₁ ⊕ S₂, M ⊔ B)`";
* `NoCycle M B` says that this multigraph has no cycle component, that is, every port of `S₂`
  is connected to a port of `S₁`;
* `PerfMatching.induced M B` is the induced matching `M / B` of `S₁`.
-/

@[expose] public section

namespace Eppdc

variable {S₁ S₂ : Type*}

/-- `x` and `y` lie in the same component of the multigraph on `S₁ ⊕ S₂` with edge set
`M ⊔ B`, where `B` is a perfect matching of `S₂`. -/
def AltConn (M : PerfMatching (S₁ ⊕ S₂)) (B : PerfMatching S₂) : S₁ ⊕ S₂ → S₁ ⊕ S₂ → Prop :=
  AltReach M.mate (Sum.map id B.mate)

/-- The multigraph on `S₁ ⊕ S₂` with edge set `M ⊔ B` has no cycle: every port of `S₂` is
connected to a port of `S₁` by a walk along pairs of `M` and `B`. -/
def NoCycle (M : PerfMatching (S₁ ⊕ S₂)) (B : PerfMatching S₂) : Prop :=
  ∀ y : S₂, ∃ x : S₁, AltConn M B (Sum.inr y) (Sum.inl x)

namespace AltConn

variable {M : PerfMatching (S₁ ⊕ S₂)} {B : PerfMatching S₂} {x y z : S₁ ⊕ S₂}

theorem involutive_right (B : PerfMatching S₂) :
    Function.Involutive (Sum.map id B.mate : S₁ ⊕ S₂ → S₁ ⊕ S₂) := by
  rintro (x | x) <;> simp

theorem refl (x : S₁ ⊕ S₂) : AltConn M B x x := AltReach.refl x

theorem trans (h : AltConn M B x y) (h' : AltConn M B y z) : AltConn M B x z :=
  AltReach.trans h h'

theorem symm (h : AltConn M B x y) : AltConn M B y x :=
  AltReach.symm M.involutive (involutive_right B) h

/-- A pair of `M`. -/
theorem mate (M : PerfMatching (S₁ ⊕ S₂)) (B : PerfMatching S₂) (x : S₁ ⊕ S₂) :
    AltConn M B x (M.mate x) := AltReach.left _ _ x

/-- A pair of `B`. -/
theorem inr_mate (M : PerfMatching (S₁ ⊕ S₂)) (B : PerfMatching S₂) (y : S₂) :
    AltConn M B (Sum.inr y) (Sum.inr (B.mate y)) := AltReach.right _ _ (Sum.inr y)

/-- Walks along `M` and `B` are walks of `Γ(A₁ ∪ B, M)`. -/
theorem toReach (A₁ : PerfMatching S₁) (h : AltConn M B x y) :
    AltReach (A₁.sum B).mate M.mate x y := by
  refine AltReach.lift id (AltReach.right _ _) ?_ h
  rintro (a | a)
  · exact AltReach.refl _
  · exact AltReach.left (A₁.sum B).mate M.mate (Sum.inr a)

end AltConn

namespace PerfMatching

variable [Finite S₁] [Finite S₂]

theorem exists_induced (M : PerfMatching (S₁ ⊕ S₂)) (B : PerfMatching S₂) (x : S₁) :
    ∃ y : S₁, y ≠ x ∧ ∀ z : S₁, AltConn M B (Sum.inl x) (Sum.inl z) ↔ z = x ∨ z = y := by
  obtain ⟨y, hne, hfix, hr, hu⟩ := exists_partner M.involutive
    (AltConn.involutive_right (S₁ := S₁) B) M.mate_ne (x := Sum.inl x) rfl
  rcases y with y | y
  · refine ⟨y, fun h => hne (h ▸ rfl), fun z => ⟨fun h => ?_, ?_⟩⟩
    · simpa using hu _ h rfl
    · rintro (rfl | rfl)
      · exact AltReach.refl _
      · exact hr
  · exact absurd (Sum.inr_injective hfix) (B.mate_ne y)

/-- The matching `M / B` of `S₁` induced by `M` after contracting `B`: it pairs the two ends
of every path component of `(S₁ ⊕ S₂, M ⊔ B)`. -/
noncomputable def induced (M : PerfMatching (S₁ ⊕ S₂)) (B : PerfMatching S₂) :
    PerfMatching S₁ where
  mate x := (exists_induced M B x).choose
  mate_mate x := by
    obtain ⟨h1, h2⟩ := (exists_induced M B x).choose_spec
    obtain ⟨-, h4⟩ := (exists_induced M B (exists_induced M B x).choose).choose_spec
    exact (((h4 x).1 ((h2 _).2 (Or.inr rfl)).symm).resolve_left h1.symm).symm
  mate_ne x := (exists_induced M B x).choose_spec.1

/-- **Specification of `M / B`.**  Two ports of `S₁` are joined by a walk along pairs of `M`
and `B` iff they are equal or paired by `M / B`. -/
theorem altConn_inl_iff {M : PerfMatching (S₁ ⊕ S₂)} {B : PerfMatching S₂} {x y : S₁} :
    AltConn M B (Sum.inl x) (Sum.inl y) ↔ y = x ∨ y = (M.induced B).mate x :=
  (exists_induced M B x).choose_spec.2 y

theorem altConn_induced (M : PerfMatching (S₁ ⊕ S₂)) (B : PerfMatching S₂) (x : S₁) :
    AltConn M B (Sum.inl x) (Sum.inl ((M.induced B).mate x)) := altConn_inl_iff.2 (Or.inr rfl)

/-- The mate of `x` in `M / B` is the other port of `S₁` in the component of `x`. -/
theorem induced_mate_eq_iff {M : PerfMatching (S₁ ⊕ S₂)} {B : PerfMatching S₂} {x y : S₁} :
    (M.induced B).mate x = y ↔ y ≠ x ∧ AltConn M B (Sum.inl x) (Sum.inl y) := by
  rw [altConn_inl_iff]
  constructor
  · rintro rfl
    exact ⟨mate_ne _ _, Or.inr rfl⟩
  · rintro ⟨h, h'⟩
    exact (h'.resolve_left h).symm

/-- A pair of `M` that lies in `S₁` is a pair of `M / B`. -/
theorem induced_mate_of_inl {M : PerfMatching (S₁ ⊕ S₂)} (B : PerfMatching S₂) {x y : S₁}
    (h : M.mate (Sum.inl x) = Sum.inl y) : (M.induced B).mate x = y := by
  refine induced_mate_eq_iff.2 ⟨?_, h ▸ AltConn.mate M B _⟩
  rintro rfl
  exact M.mate_ne _ h

/-- A walk of `Γ(A₁ ∪ B, M)` between ports of `S₁` gives a walk of `Γ(A₁, M / B)`. -/
theorem reach_induced_iff {A₁ : PerfMatching S₁} {M : PerfMatching (S₁ ⊕ S₂)}
    {B : PerfMatching S₂} {x y : S₁} :
    AltReach (A₁.sum B).mate M.mate (Sum.inl x) (Sum.inl y) ↔
      AltReach A₁.mate (M.induced B).mate x y := by
  constructor
  · intro h
    refine h.induct (P := fun z => ∀ u : S₁, AltConn M B z (Sum.inl u) →
      AltReach A₁.mate (M.induced B).mate x u) ?_ ?_ ?_ y (AltConn.refl _)
    · intro u hu
      rcases altConn_inl_iff.1 hu with rfl | rfl
      · exact AltReach.refl _
      · exact AltReach.right _ _ _
    · rintro (a | a) ha u hu
      · have h1 := (ha a (AltConn.refl _)).trans (AltReach.left A₁.mate (M.induced B).mate a)
        rcases altConn_inl_iff.1 hu with rfl | rfl
        · exact h1
        · exact h1.trans (AltReach.right _ _ _)
      · exact ha u ((AltConn.inr_mate M B a).trans hu)
    · intro a ha u hu
      exact ha u ((AltConn.mate M B a).trans hu)
  · exact AltReach.lift Sum.inl
      (fun a => AltReach.left (A₁.sum B).mate M.mate (Sum.inl a))
      (fun a => (altConn_induced M B a).toReach A₁)

omit [Finite S₁] [Finite S₂] in
/-- A walk of `Γ(A₁ ∪ B, M)` leaves the component of `(S₁ ⊕ S₂, M ⊔ B)` it starts in only
through a port of `S₁`. -/
theorem altConn_or_of_reach {A₁ : PerfMatching S₁} {M : PerfMatching (S₁ ⊕ S₂)}
    {B : PerfMatching S₂} {z w : S₁ ⊕ S₂} (h : AltReach (A₁.sum B).mate M.mate z w) :
    AltConn M B z w ∨ ∃ x : S₁, AltConn M B z (Sum.inl x) := by
  refine h.induct (P := fun w => AltConn M B z w ∨ ∃ x : S₁, AltConn M B z (Sum.inl x))
    (Or.inl (AltConn.refl _)) ?_ ?_
  · rintro (a | a) (ha | ha)
    · exact Or.inr ⟨a, ha⟩
    · exact Or.inr ha
    · exact Or.inl (ha.trans (AltConn.inr_mate M B a))
    · exact Or.inr ha
  · rintro a (ha | ha)
    · exact Or.inl (ha.trans (AltConn.mate M B a))
    · exact Or.inr ha

/-- **Lemma `lem:contract` (Contraction).**  If `S₁` is nonempty, then `A₁ ∪ B` closes `M` iff
`(S₁ ⊕ S₂, M ⊔ B)` has no cycle and `A₁` closes the induced matching `M / B`. -/
theorem sum_closes_iff [Nonempty S₁] {A₁ : PerfMatching S₁} {M : PerfMatching (S₁ ⊕ S₂)}
    {B : PerfMatching S₂} :
    (A₁.sum B).Closes M ↔ NoCycle M B ∧ A₁.Closes (M.induced B) := by
  constructor
  · intro h
    refine ⟨fun y => ?_, fun x y => reach_induced_iff.1 (h _ _)⟩
    obtain ⟨x⟩ := ‹Nonempty S₁›
    rcases altConn_or_of_reach (h (Sum.inr y) (Sum.inl x)) with h' | h'
    · exact ⟨x, h'⟩
    · exact h'
  · rintro ⟨hn, hc⟩
    have key : ∀ z, ∃ x : S₁, AltReach (A₁.sum B).mate M.mate z (Sum.inl x) := by
      rintro (z | z)
      · exact ⟨z, AltReach.refl _⟩
      · obtain ⟨x, hx⟩ := hn z
        exact ⟨x, hx.toReach A₁⟩
    intro z w
    obtain ⟨x, hx⟩ := key z
    obtain ⟨y, hy⟩ := key w
    exact hx.trans ((reach_induced_iff.2 (hc x y)).trans (reach_symm hy))

omit [Finite S₁] [Finite S₂] in
/-- The equivalence relation "in the same component of `(S₁ ⊕ S₂, M ⊔ B)`". -/
def altSetoid (M : PerfMatching (S₁ ⊕ S₂)) (B : PerfMatching S₂) : Setoid (S₁ ⊕ S₂) where
  r := AltConn M B
  iseqv := ⟨AltConn.refl, AltConn.symm, AltConn.trans⟩

omit [Finite S₁] [Finite S₂] in
/-- The cycle components of `(S₁ ⊕ S₂, M ⊔ B)`: the components without a port of `S₁`. -/
def CycleComponent (M : PerfMatching (S₁ ⊕ S₂)) (B : PerfMatching S₂) : Type _ :=
  {c : Quotient (altSetoid M B) // ∀ x : S₁, c ≠ Quotient.mk _ (Sum.inl x)}

/-- **Lemma `lem:contract`, component count.**  The number of components of `Γ(A₁ ∪ B, M)` is
the number of components of `Γ(A₁, M / B)` plus the number of cycles of
`(S₁ ⊕ S₂, M ⊔ B)`. -/
theorem numComponents_sum (A₁ : PerfMatching S₁) (M : PerfMatching (S₁ ⊕ S₂))
    (B : PerfMatching S₂) :
    numComponents (A₁.sum B) M =
      numComponents A₁ (M.induced B) + Nat.card (CycleComponent M B) := by
  have : Finite (CycleComponent M B) := Subtype.finite
  let F : Quotient (componentSetoid A₁ (M.induced B)) ⊕ CycleComponent M B →
      Quotient (componentSetoid (A₁.sum B) M) :=
    Sum.elim
      (Quotient.map' Sum.inl fun _ _ h => reach_induced_iff.2 h)
      (fun c => Quotient.map' (s₁ := altSetoid M B) id (fun _ _ h => AltConn.toReach A₁ h) c.1)
  have hF : Function.Bijective F := by
    constructor
    · rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
      · induction a using Quotient.inductionOn
        induction b using Quotient.inductionOn
        exact congrArg _ (Quotient.sound (reach_induced_iff.1 (Quotient.exact h)))
      · induction a using Quotient.inductionOn with | _ a
        induction b using Quotient.inductionOn with | _ b
        exfalso
        rcases altConn_or_of_reach (reach_symm (Quotient.exact h)) with h' | ⟨x, h'⟩
        · exact hb a (Quotient.sound h')
        · exact hb x (Quotient.sound h')
      · induction a using Quotient.inductionOn with | _ a
        induction b using Quotient.inductionOn with | _ b
        exfalso
        rcases altConn_or_of_reach (Quotient.exact h) with h' | ⟨x, h'⟩
        · exact ha b (Quotient.sound h')
        · exact ha x (Quotient.sound h')
      · induction a using Quotient.inductionOn with | _ a
        induction b using Quotient.inductionOn with | _ b
        rcases altConn_or_of_reach (Quotient.exact h) with h' | ⟨x, h'⟩
        · exact congrArg _ (Subtype.ext (Quotient.sound h'))
        · exact absurd (Quotient.sound h') (ha x)
    · intro c
      induction c using Quotient.inductionOn with | _ z
      by_cases hz : ∃ x : S₁, AltConn M B z (Sum.inl x)
      · obtain ⟨x, hx⟩ := hz
        exact ⟨Sum.inl (Quotient.mk _ x), Quotient.sound (reach_symm (hx.toReach A₁))⟩
      · exact ⟨Sum.inr ⟨Quotient.mk _ z, fun x h => hz ⟨x, Quotient.exact h⟩⟩, rfl⟩
  rw [numComponents, numComponents, ← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective F hF)).symm

end PerfMatching

end Eppdc
