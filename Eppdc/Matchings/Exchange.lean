module

public import Eppdc.Matchings.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Max

/-!
# Exchanges (Lemma `lem:exchange`)

* `ExchangeAdj 𝒜 A x y`: the pairs of `A` at the ports `x` and `y` are different and some
  `A' ∈ 𝒜` other than `A` agrees with `A` outside these two pairs.
* `flexible_of_exchange`: the lemma, with connectedness stated on ports.
* `flexible_of_exchange_graph`: the lemma with the pairs of `A` labelled by the vertices of a
  connected graph.
-/

@[expose] public section

namespace Eppdc

variable {S : Type*}

/-- The pairs of `A` that contain `x` and `y` are different and adjacent in the graph `X(A)` of
`lem:exchange`: some `A' ∈ 𝒜` with `A' ≠ A` agrees with `A` outside the four ports of these
two pairs. -/
def ExchangeAdj (𝒜 : Set (PerfMatching S)) (A : PerfMatching S) (x y : S) : Prop :=
  y ≠ x ∧ y ≠ A.mate x ∧ ∃ A' ∈ 𝒜, A' ≠ A ∧
    ∀ z, z ≠ x → z ≠ A.mate x → z ≠ y → z ≠ A.mate y → A'.mate z = A.mate z

namespace PerfMatching

/-- If `x` and `y` lie in different components of `Γ(A, M)`, `A' ≠ A`, and `A'` agrees with `A`
outside the pairs of `x` and `y`, then the components of `x` and `y` are merged in
`Γ(A', M)` and all other connections persist. -/
theorem reach_of_exchange [Finite S] {A A' M : PerfMatching S} {x y : S}
    (hxy : ¬ AltReach A.mate M.mate x y) (hne : A' ≠ A)
    (hag : ∀ z, z ≠ x → z ≠ A.mate x → z ≠ y → z ≠ A.mate y → A'.mate z = A.mate z) :
    AltReach A'.mate M.mate x y ∧
      ∀ u v, AltReach A.mate M.mate u v → AltReach A'.mate M.mate u v := by
  classical
  have hyx : y ≠ x := fun h => hxy (h ▸ AltReach.refl _)
  have hyAx : y ≠ A.mate x := fun h => hxy (h ▸ AltReach.left _ _ _)
  have hAyx : A.mate y ≠ x := fun h => hyAx (A.mate_eq_iff.1 h)
  -- the involution `b` that agrees with `A` outside the two pairs and fixes their ports
  let F : S → Prop := fun z => z = x ∨ z = A.mate x ∨ z = y ∨ z = A.mate y
  have hFA : ∀ z, F (A.mate z) ↔ F z := by
    intro z
    simp only [F, A.mate_eq_iff, mate_mate']
    tauto
  let b : S → S := fun z => if F z then z else A.mate z
  have hbF : ∀ z, F z → b z = z := fun z h => ite_eq_left h
  have hbN : ∀ z, ¬ F z → b z = A.mate z := fun z h => ite_eq_right h
  have hb : Function.Involutive b := by
    intro z
    by_cases h : F z
    · rw [hbF z h, hbF z h]
    · rw [hbN z h, hbN _ (fun h' => h ((hFA z).1 h')), mate_mate]
  have hbfix : ∀ z, b z = z → F z := by
    intro z hz
    by_contra h
    rw [hbN z h] at hz
    exact A.mate_ne z hz
  -- walks along `M` and `b` are walks for `A` and for `A'`
  have hbA : ∀ {u v}, AltReach M.mate b u v → AltReach A.mate M.mate u v := by
    intro u v
    refine AltReach.lift id (AltReach.right _ _) (fun a => ?_)
    by_cases h : F a
    · rw [hbF a h]; exact AltReach.refl _
    · rw [hbN a h]; exact AltReach.left _ _ _
  have hbA' : ∀ {u v}, AltReach M.mate b u v → AltReach A'.mate M.mate u v := by
    intro u v
    refine AltReach.lift id (AltReach.right _ _) (fun a => ?_)
    by_cases h : F a
    · rw [hbF a h]; exact AltReach.refl _
    · have : A'.mate a = A.mate a := by
        simp only [F, not_or] at h
        exact hag a h.1 h.2.1 h.2.2.1 h.2.2.2
      rw [hbN a h, ← this]; exact AltReach.left _ _ _
  -- deleting the pair of `x` from its cycle leaves a path between the ports of the pair
  have hxx : AltReach A'.mate M.mate x (A.mate x) := by
    obtain ⟨u, hu, hbu, hr, -⟩ := exists_partner M.involutive hb M.mate_ne (hbF x (Or.inl rfl))
    rcases hbfix u hbu with rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · exact hbA' hr
    · exact absurd (hbA hr) hxy
    · refine absurd ((hbA hr).trans ?_) hxy
      exact reach_symm (AltReach.left _ _ _)
  have hyy : AltReach A'.mate M.mate y (A.mate y) := by
    obtain ⟨u, hu, hbu, hr, -⟩ := exists_partner M.involutive hb M.mate_ne
      (hbF y (Or.inr (Or.inr (Or.inl rfl))))
    rcases hbfix u hbu with rfl | rfl | rfl | rfl
    · exact absurd (reach_symm (hbA hr)) hxy
    · exact absurd ((AltReach.left _ _ _).trans (reach_symm (hbA hr))) hxy
    · exact absurd rfl hu
    · exact hbA' hr
  -- the new pair at `x` joins the two pairs
  have hstep := AltReach.left A'.mate M.mate x
  have hF' : F (A'.mate x) := by
    by_contra h
    have h0 := h
    simp only [F, not_or] at h
    have h1 := hag _ h.1 h.2.1 h.2.2.1 h.2.2.2
    rw [mate_mate] at h1
    exact h0 ((hFA _).1 (Or.inl h1.symm))
  have hmain : AltReach A'.mate M.mate x y := by
    rcases hF' with h | h | h | h
    · exact absurd h (A'.mate_ne x)
    · -- then `A' = A`
      exfalso
      have hy' : A'.mate y = A.mate y := by
        by_contra hy
        have hF'' : F (A'.mate y) := by
          by_contra h
          have h0 := h
          simp only [F, not_or] at h
          have h1 := hag _ h.1 h.2.1 h.2.2.1 h.2.2.2
          rw [mate_mate] at h1
          exact h0 ((hFA _).1 (Or.inr (Or.inr (Or.inl h1.symm))))
        rcases hF'' with h' | h' | h' | h'
        · rw [mate_eq_iff, h] at h'; exact hyAx h'
        · rw [← h, mate_inj] at h'; exact hyx h'
        · exact A'.mate_ne y h'
        · exact hy h'
      apply hne
      ext z
      by_cases h1 : z = x
      · rw [h1, h]
      by_cases h2 : z = A.mate x
      · rw [h2, mate_mate, ← h, mate_mate]
      by_cases h3 : z = y
      · rw [h3, hy']
      by_cases h4 : z = A.mate y
      · rw [h4, mate_mate, ← hy', mate_mate]
      exact hag z h1 h2 h3 h4
    · rwa [h] at hstep
    · rw [h] at hstep; exact hstep.trans (reach_symm hyy)
  refine ⟨hmain, fun u v => AltReach.lift id (fun a => ?_) (AltReach.right _ _)⟩
  change AltReach _ _ a (A.mate a)
  by_cases h1 : a = x
  · rw [h1]; exact hxx
  by_cases h2 : a = A.mate x
  · rw [h2, mate_mate]; exact reach_symm hxx
  by_cases h3 : a = y
  · rw [h3]; exact hyy
  by_cases h4 : a = A.mate y
  · rw [h4, mate_mate]; exact reach_symm hyy
  rw [← hag a h1 h2 h3 h4]
  exact AltReach.left _ _ _

end PerfMatching

open PerfMatching in
/-- **Lemma `lem:exchange` (Exchanges).**  Let `𝒜` be a nonempty set of perfect matchings of a
finite set of ports.  If for every `A ∈ 𝒜` any two ports are connected by steps that pass to
the other port of a pair of `A` or to a port of an exchange-adjacent pair (that is, the graph
`X(A)` on the pairs of `A` is connected), then `𝒜` is flexible. -/
theorem flexible_of_exchange [Finite S] {𝒜 : Set (PerfMatching S)} (hne : 𝒜.Nonempty)
    (h : ∀ A ∈ 𝒜, ∀ x y : S,
      Relation.ReflTransGen (fun a b => b = A.mate a ∨ ExchangeAdj 𝒜 A a b) x y) :
    Flexible 𝒜 := by
  intro M
  -- choose `A` with as many connected pairs of ports as possible
  obtain ⟨A, hA, hmax⟩ := (Set.toFinite 𝒜).toFinset.exists_max_image
    (fun A => {p : S × S | AltReach A.mate M.mate p.1 p.2}.ncard) (by simpa using hne)
  simp only [Set.Finite.mem_toFinset] at hA hmax
  refine ⟨A, hA, fun x y => ?_⟩
  by_contra hxy
  have hstep : ∃ a b, ExchangeAdj 𝒜 A a b ∧ ¬ AltReach A.mate M.mate a b := by
    by_contra hno
    push Not at hno
    apply hxy
    change AltReach A.mate M.mate x y
    have := h A hA x y
    clear hxy
    induction this with
    | refl => exact AltReach.refl _
    | tail _ hs ih =>
      rcases hs with rfl | hs
      · exact ih.trans (AltReach.left _ _ _)
      · exact ih.trans (hno _ _ hs)
  obtain ⟨a, b, ⟨-, -, A', hA', hne', hag⟩, hab⟩ := hstep
  obtain ⟨h1, h2⟩ := reach_of_exchange hab hne' hag
  refine absurd (hmax A' hA') (not_le.2 (Set.ncard_lt_ncard ?_ (Set.toFinite _)))
  exact ⟨fun p hp => h2 _ _ hp, fun hsub => hab (hsub (show (a, b) ∈ _ from h1))⟩

/-- **Lemma `lem:exchange`, labelled form.**  Suppose that for every `A ∈ 𝒜` the pairs of `A`
are labelled by the vertices of a connected graph `H` (`f x = f y` only if `x` and `y` lie in
the same pair) and that adjacent labels `u`, `w` carry exchange-adjacent pairs.  Then the
nonempty set `𝒜` is flexible.  (For systems, `V` is the vertex set and `f` gives the terminal
vertex of the arm of a start.) -/
theorem flexible_of_exchange_graph [Finite S] {V : Type*} {𝒜 : Set (PerfMatching S)}
    (hne : 𝒜.Nonempty)
    (h : ∀ A ∈ 𝒜, ∃ (f : S → V) (H : SimpleGraph V), H.Preconnected ∧
      (∀ x y, f x = f y → y = x ∨ y = A.mate x) ∧
      ∀ u w, H.Adj u w → ∃ x y, f x = u ∧ f y = w ∧ ExchangeAdj 𝒜 A x y) :
    Flexible 𝒜 := by
  refine flexible_of_exchange hne fun A hA x y => ?_
  obtain ⟨f, H, hH, hf, hadj⟩ := h A hA
  have same : ∀ {x y}, f x = f y →
      Relation.ReflTransGen (fun a b => b = A.mate a ∨ ExchangeAdj 𝒜 A a b) x y := by
    intro x y hxy
    rcases hf x y hxy with rfl | h
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl h)
  have key : ∀ {u w : V}, H.Walk u w → ∀ x y, f x = u → f y = w →
      Relation.ReflTransGen (fun a b => b = A.mate a ∨ ExchangeAdj 𝒜 A a b) x y := by
    intro u w p
    induction p with
    | nil => intro x y hx hy; exact same (hx.trans hy.symm)
    | cons e _ ih =>
      intro x y hx hy
      obtain ⟨a, b, ha, hb, hab⟩ := hadj _ _ e
      exact ((same (hx.trans ha.symm)).tail (Or.inr hab)).trans (ih b y hb hy)
  obtain ⟨p⟩ := hH (f x) (f y)
  exact key p x y rfl rfl

end Eppdc
