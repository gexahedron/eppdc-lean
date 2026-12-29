module

public import Eppdc.Joining.Trees
public import Eppdc.Matchings.Exchange
public import Eppdc.DenseStatements

/-!
# Closing an exterior matching: collapse, lift and exchanges for families of terminal vertices

The operations of the third appendix rename ports and add or remove a few of them.  Here a system
enters only through the function `t : S → U` that gives the terminal vertex of the path at a port.

* `Rch t M x y`: the ports `x` and `y` lie in the same component of `Γ(A(t), M)`.
* `famCloses_of_collapse`: transfer of closing along a map that contracts connected sets.
* `famCloses_of_lift`: transfer of closing along a map that replaces edges by paths.
* `exists_famCloses_of_exchange`: Lemma `lem:exchange` for families of terminal vertices.
-/

@[expose] public section

namespace Eppdc.Double

open Eppdc.Joining PerfMatching

variable {S T U : Type*} {t : S → U} {t' : T → U} {M : PerfMatching S} {M' : PerfMatching T}

/-- The ports `x` and `y` are joined by steps between ports with equal terminal vertices and
steps along `M`. -/
def Rch (t : S → U) (M : PerfMatching S) (x y : S) : Prop :=
  Relation.ReflTransGen (fun a b => t a = t b ∨ b = M.mate a) x y

theorem Rch.refl (x : S) : Rch t M x x := Relation.ReflTransGen.refl

theorem Rch.trans {x y z : S} (h : Rch t M x y) (h' : Rch t M y z) : Rch t M x z :=
  Relation.ReflTransGen.trans h h'

theorem Rch.of_eq {x y : S} (h : t x = t y) : Rch t M x y := Relation.ReflTransGen.single (Or.inl h)

theorem Rch.mate (x : S) : Rch t M x (M.mate x) := Relation.ReflTransGen.single (Or.inr rfl)

theorem Rch.of_mate {x y : S} (h : M.mate x = y) : Rch t M x y := h ▸ Rch.mate x

theorem Rch.symm {x y : S} (h : Rch t M x y) : Rch t M y x := by
  induction h with
  | refl => exact Rch.refl _
  | tail _ hs ih =>
    refine Rch.trans ?_ ih
    rcases hs with hs | rfl
    · exact Rch.of_eq hs.symm
    · exact Rch.of_mate (M.mate_mate _)

theorem famCloses_iff_rch : FamCloses t M ↔ ∀ x y, Rch t M x y := Iff.rfl

/-- If `c` maps every step of `Γ(A(t'), M')` to a connected set of `Γ(A(t), M)` and every port is
an image, then closing is transferred from `t'` to `t`. -/
theorem famCloses_of_collapse (c : T → S) (hc : Function.Surjective c)
    (ht : ∀ x y, t' x = t' y → Rch t M (c x) (c y)) (hM : ∀ x, Rch t M (c x) (c (M'.mate x)))
    (h : FamCloses t' M') : FamCloses t M := by
  have key : ∀ x y, Rch t' M' x y → Rch t M (c x) (c y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Rch.refl _
    | tail _ hs ih =>
      refine ih.trans ?_
      rcases hs with hs | rfl
      · exact ht _ _ hs
      · exact hM _
  intro x y
  obtain ⟨x, rfl⟩ := hc x
  obtain ⟨y, rfl⟩ := hc y
  exact key x y (h x y)

/-- The same if the map need not be surjective but every port is connected to an image. -/
theorem famCloses_of_lift (c : T → S) (hc : ∀ x, ∃ y, Rch t M x (c y))
    (ht : ∀ x y, t' x = t' y → Rch t M (c x) (c y)) (hM : ∀ x, Rch t M (c x) (c (M'.mate x)))
    (h : FamCloses t' M') : FamCloses t M := by
  have key : ∀ x y, Rch t' M' x y → Rch t M (c x) (c y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Rch.refl _
    | tail _ hs ih =>
      refine ih.trans ?_
      rcases hs with hs | rfl
      · exact ht _ _ hs
      · exact hM _
  intro x y
  obtain ⟨x', hx⟩ := hc x
  obtain ⟨y', hy⟩ := hc y
  exact hx.trans ((key x' y' (h x' y')).trans hy.symm)

/-- The family `t₂` arises from `t₁` by an exchange between `u` and `w`. -/
def ExchL (t₁ t₂ : S → U) (u w : U) : Prop :=
  u ≠ w ∧ ∃ a b, t₁ a = u ∧ t₁ b = w ∧ t₂ a = w ∧ t₂ b = u ∧ ∀ c, c ≠ a → c ≠ b → t₂ c = t₁ c

/-- **Lemma `lem:exchange`** for families of terminal vertices: if at every member the exchanges
within the set connect all terminal vertices, then every exterior matching is closed by a
member. -/
theorem exists_famCloses_of_exchange [Finite S] {𝒯 : Set (S → U)} (hne : 𝒯.Nonempty)
    (hp : ∀ t ∈ 𝒯, Paired t)
    (hc : ∀ t ∈ 𝒯, ∀ x y : S,
      Relation.ReflTransGen (fun u w => ∃ t' ∈ 𝒯, ExchL t t' u w) (t x) (t y))
    (M : PerfMatching S) : ∃ t ∈ 𝒯, FamCloses t M := by
  have hflex : Flexible {A : PerfMatching S | ∃ t, ∃ h : t ∈ 𝒯, A = (hp t h).matching} := by
    refine flexible_of_exchange ?_ ?_
    · obtain ⟨t, ht⟩ := hne
      exact ⟨_, t, ht, rfl⟩
    · rintro A ⟨t, ht, rfl⟩ x y
      set 𝒜 := {A : PerfMatching S | ∃ t, ∃ h : t ∈ 𝒯, A = (hp t h).matching} with h𝒜
      have same : ∀ {x y}, t x = t y → Relation.ReflTransGen
          (fun a b => b = (hp t ht).matching.mate a ∨ ExchangeAdj 𝒜 (hp t ht).matching a b) x y := by
        intro x y hxy
        rcases (hp t ht).eq_iff.1 hxy.symm with rfl | h
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (Or.inl h)
      have key : ∀ u w, Relation.ReflTransGen (fun u w => ∃ t' ∈ 𝒯, ExchL t t' u w) u w →
          ∀ x y, t x = u → t y = w → Relation.ReflTransGen
          (fun a b => b = (hp t ht).matching.mate a ∨ ExchangeAdj 𝒜 (hp t ht).matching a b) x y := by
        intro u w huw
        induction huw using Relation.ReflTransGen.head_induction_on with
        | refl => intro x y hx hy; exact same (hx.trans hy.symm)
        | head hs _ ih =>
          intro x y hx hy
          obtain ⟨t', ht', hne', a, b, ha, hb, ha', hb', hab⟩ := hs
          refine ((same (hx.trans ha.symm)).tail (Or.inr ?_)).trans (ih b y hb hy)
          have hba : b ≠ a := fun e => hne' (by rw [← ha, ← hb, e])
          have hbm : b ≠ (hp t ht).matching.mate a := fun e => hne' (by
            rw [← ha, ← hb, e, (hp t ht).apply_mate])
          refine ⟨hba, hbm, _, ⟨t', ht', rfl⟩, ?_, fun z h1 h2 h3 h4 => ?_⟩
          · intro e
            have h5 := (hp t' ht').apply_mate a
            rw [e, ha'] at h5
            have h6 : (hp t ht).matching.mate a ≠ a := (hp t ht).matching.mate_ne a
            rw [hab _ h6 (Ne.symm hbm), (hp t ht).apply_mate, ha] at h5
            exact hne' h5
          · rw [(hp t' ht').mate_eq_iff]
            have h6 : (hp t ht).matching.mate z ≠ a := fun e => h2 (by
              rw [← e, PerfMatching.mate_mate])
            have h7 : (hp t ht).matching.mate z ≠ b := fun e => h4 (by
              rw [← e, PerfMatching.mate_mate])
            exact ⟨(hp t ht).matching.mate_ne z, by
              rw [hab z h1 h3, hab _ h6 h7, (hp t ht).apply_mate]⟩
      exact key _ _ (hc t ht x y) x y rfl rfl
  obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := hflex M
  exact ⟨t, ht, famCloses_of_closes (hp t ht).apply_mate h⟩

end Eppdc.Double
