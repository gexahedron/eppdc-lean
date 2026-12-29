module

public import Eppdc.Branch

/-!
# Linked groups

* `exists_linked`: Lemma `cuts:linked` (i).
* `exists_linked_upTo`: Lemma `cuts:linked` (ii).
* `exists_link_split`: the form in which the lemma is used for relays: the pair of ports whose paths
  end at the cut vertex is split, and the two halves are linked to two ports of the other group.
-/

@[expose] public section

namespace Eppdc.Relay

open Eppdc PerfMatching Joining Branch

variable {S S' S₁ S₂ P : Type*}

/-- **Lemma `cuts:linked` (i) (Linked groups).**  The ports of `S` (outside the links) and of `S'`
(the artificial ports) are distributed over finitely many groups `Q i` by `e`; `Λ` is the set of
links.  If every `𝒜 i` is flexible and the graph on the groups given by the pairs of `M ∪ Λ` is
connected, then there are `A i ∈ 𝒜 i` such that their union `A` has no cycle with `Λ` and `A / Λ`
closes `M`.  (The sets are assumed to be nonempty, which is automatic for groups of even size.) -/
theorem exists_linked {κ : Type*} [Finite κ] {Q : κ → Type*} [∀ i, Finite (Q i)] [Finite S]
    [Finite S'] [Nonempty S] (e : S ⊕ S' ≃ Σ i, Q i) {𝒜 : ∀ i, Set (PerfMatching (Q i))}
    (hf : ∀ i, Flexible (𝒜 i)) (hne : ∀ i, (𝒜 i).Nonempty) (M : PerfMatching S)
    (Λ : PerfMatching S') (hc : (groupGraph (linkMatching e M Λ)).Connected) :
    ∃ A : ∀ i, PerfMatching (Q i), (∀ i, A i ∈ 𝒜 i) ∧ NoCycle ((sigma A).map e.symm) Λ ∧
      (((sigma A).map e.symm).induced Λ).Closes M := by
  obtain ⟨A, hA, h⟩ := exists_sigma_closes hf hne hc
  refine ⟨A, hA, suppress ?_⟩
  rw [← closes_map e, map_map_symm]
  exact h

/-- **Lemma `cuts:linked` (ii) (Linked groups, one excluded pair).**  There are two groups, `𝒜₂` is
flexible, `|S₁| ≥ 4`, and `𝒜₁` closes every perfect matching that does not contain `{i, d}`.  If
`M ∪ Λ` pairs `d` and some port `j ∉ {i, d}` of `S₁` with ports of `S₂`, then there are
`A₁ ∈ 𝒜₁` and `A₂ ∈ 𝒜₂` such that `A₁ ∪ A₂` has no cycle with `Λ` and `(A₁ ∪ A₂) / Λ` closes `M`. -/
theorem exists_linked_upTo [Finite S₁] [Finite S₂] [Finite S] [Finite S'] [Nonempty S]
    [Nonempty (PerfMatching S₂)] (e : S ⊕ S' ≃ S₁ ⊕ S₂) (hS : 4 ≤ Nat.card S₁) {i d j : S₁}
    (hid : i ≠ d) (hji : j ≠ i) (hjd : j ≠ d) {𝒜₁ : Set (PerfMatching S₁)}
    (h₁ : FlexibleUpTo i d 𝒜₁) {𝒜₂ : Set (PerfMatching S₂)} (h₂ : Flexible 𝒜₂)
    (M : PerfMatching S) (Λ : PerfMatching S')
    (hd : ∃ y, (linkMatching e M Λ).mate (Sum.inl d) = Sum.inr y)
    (hj : ∃ y, (linkMatching e M Λ).mate (Sum.inl j) = Sum.inr y) :
    ∃ A₁ ∈ 𝒜₁, ∃ A₂ ∈ 𝒜₂, NoCycle ((A₁.sum A₂).map e.symm) Λ ∧
      (((A₁.sum A₂).map e.symm).induced Λ).Closes M := by
  obtain ⟨A₁, hA₁, A₂, hA₂, h⟩ := exists_sum_closes_of_upTo hS hid hji hjd h₁ h₂ hd hj
  refine ⟨A₁, hA₁, A₂, hA₂, suppress ?_⟩
  rw [← closes_map e, map_map_symm]
  exact h

/-! ### Two linked ports -/

/-- The terminal vertices after splitting: `t₁` is a family with two distinguished ports `α, β`,
`t₂` a family with two ports `γ, δ` whose paths are continued by the paths at `α` and `β`. -/
def splitEnd {U : Type*} [DecidableEq S₂] (t₁ : S₁ → U) (t₂ : S₂ → U) (α β : S₁) (γ δ : S₂) :
    {s : S₁ // s ≠ α ∧ s ≠ β} ⊕ S₂ → U :=
  Sum.elim (fun s => t₁ s.1) fun s => if s = γ then t₁ α else if s = δ then t₁ β else t₂ s

/-- **Splitting a pair and linking the halves**, the combination of `lem:split` and
`cuts:linked` (i) used in `cuts:compose` and `cuts:stack`.  `𝒯₁` and `𝒯₂` are sets of families of
terminal vertices.  Every perfect matching is closed by a member, and the members of `𝒯₂` are paired
families that take the value `v`.  Then every perfect matching `M` of the ports other than `α, β` is
closed by a family in which the two paths of a member of `𝒯₂` that end at `v` are continued by the
paths at `α` and `β` of a member of `𝒯₁`. -/
theorem exists_link_split {U : Type*} [Finite S₁] [Finite S₂] [DecidableEq S₂] {α β : S₁}
    (hαβ : α ≠ β) {v : U} {𝒯₁ : Set (S₁ → U)} {𝒯₂ : Set (S₂ → U)}
    [Nonempty (PerfMatching S₂)]
    (p₁ : ∀ t ∈ 𝒯₁, Paired t) (p₂ : ∀ t ∈ 𝒯₂, Paired t) (hv : ∀ t ∈ 𝒯₂, ∃ s, t s = v)
    (h₁ : ∀ M, ∃ t ∈ 𝒯₁, FamCloses t M) (h₂ : ∀ M, ∃ t ∈ 𝒯₂, FamCloses t M)
    (M : PerfMatching ({s : S₁ // s ≠ α ∧ s ≠ β} ⊕ S₂)) :
    ∃ t₁ ∈ 𝒯₁, ∃ t₂ ∈ 𝒯₂, ∃ γ δ, γ ≠ δ ∧ t₂ γ = v ∧ t₂ δ = v ∧
      FamCloses (splitEnd t₁ t₂ α β γ δ) M := by
  classical
  let 𝒜₁ : Set (PerfMatching S₁) := {A | ∃ t, ∃ h : t ∈ 𝒯₁, A = (p₁ t h).matching}
  let 𝒜₂ : Set (PerfMatching S₂) := {A | ∃ t, ∃ h : t ∈ 𝒯₂, A = (p₂ t h).matching}
  have f₁ : Flexible 𝒜₁ := fun M => by
    obtain ⟨t, ht, h⟩ := h₁ M
    exact ⟨_, ⟨t, ht, rfl⟩, (p₁ t ht).closes_iff.2 h⟩
  have f₂ : Flexible 𝒜₂ := fun M => by
    obtain ⟨t, ht, h⟩ := h₂ M
    exact ⟨_, ⟨t, ht, rfl⟩, (p₂ t ht).closes_iff.2 h⟩
  -- a port of every member of `𝒜₂` whose path ends at `v`
  have hg : ∀ A : PerfMatching S₂, ∃ g : S₂, ∀ h : A ∈ 𝒜₂, ∃ t ∈ 𝒯₂, t g = v ∧ ∀ s, t (A.mate s) = t s := by
    intro A
    by_cases h : A ∈ 𝒜₂
    · obtain ⟨t, ht, rfl⟩ := h
      obtain ⟨s, hs⟩ := hv t ht
      exact ⟨s, fun _ => ⟨t, ht, hs, (p₂ t ht).apply_mate⟩⟩
    · obtain ⟨t, ht, -⟩ := h₂ A
      obtain ⟨s, hs⟩ := hv t ht
      exact ⟨s, fun h' => absurd h' h⟩
  choose g hg using hg
  have f₃ := flexible_split f₂ g
  -- the links
  let c : ({s : S₁ // s ≠ α ∧ s ≠ β} ⊕ S₂) ⊕ (Bool × Bool) → S₁ ⊕ (S₂ ⊕ Bool) :=
    Sum.elim (Sum.elim (fun s => Sum.inl s.1) fun s => Sum.inr (Sum.inl s))
      fun x => if x.2 then Sum.inr (Sum.inr x.1) else Sum.inl (if x.1 then β else α)
  have hc : Function.Bijective c := by
    constructor
    · rintro ((⟨s, hs⟩ | s) | ⟨_ | _, _ | _⟩) ((⟨s', hs'⟩ | s') | ⟨_ | _, _ | _⟩) h <;>
        first
          | rfl
          | exact absurd (Sum.inl_injective h) hs.1
          | exact absurd (Sum.inl_injective h) hs.2
          | exact absurd (Sum.inl_injective h).symm hs'.1
          | exact absurd (Sum.inl_injective h).symm hs'.2
          | exact absurd (Sum.inl_injective h) hαβ
          | exact absurd (Sum.inl_injective h).symm hαβ
          | (cases h; done)
          | (cases h; rfl)
    · rintro (s | s | b)
      · by_cases h1 : s = α
        · exact ⟨Sum.inr (false, false), by simp [c, h1]⟩
        by_cases h2 : s = β
        · exact ⟨Sum.inr (true, false), by simp [c, h2]⟩
        exact ⟨Sum.inl (Sum.inl ⟨s, h1, h2⟩), rfl⟩
      · exact ⟨Sum.inl (Sum.inr s), rfl⟩
      · exact ⟨Sum.inr (b, true), rfl⟩
  let e := Equiv.ofBijective c hc
  have hlink := linkMatching_inr e M (boolPairs Bool) (false, false)
  obtain ⟨A₁, ⟨t₁, ht₁, rfl⟩, B, ⟨A₂, hA₂, hB⟩, hcl⟩ := exists_sum_closes
    (M := linkMatching e M (boolPairs Bool)) f₁ f₃ (by
      obtain ⟨A, hA⟩ := f₂.nonempty
      exact ⟨_, A, hA, Or.inl rfl⟩) ⟨α, Sum.inr false, hlink⟩
  obtain ⟨t₂, ht₂, htv, htm⟩ := hg A₂ hA₂
  -- the two names of the pair
  obtain ⟨γ, hγ, hγ', hB⟩ : ∃ γ, t₂ γ = v ∧ t₂ (A₂.mate γ) = v ∧ B = splitPair A₂ γ := by
    rcases hB with h | h
    · exact ⟨_, htv, (htm _).trans htv, h⟩
    · exact ⟨_, (htm _).trans htv, by rw [htm, htm, htv], h⟩
  refine ⟨t₁, ht₁, t₂, ht₂, γ, A₂.mate γ, (A₂.mate_ne γ).symm, hγ, hγ', ?_⟩
  let τ : S₁ ⊕ (S₂ ⊕ Bool) → U := Sum.elim t₁ (Sum.elim
    (fun s => if s = γ then t₁ α else if s = A₂.mate γ then t₁ β else t₂ s)
    fun b => t₁ (if b then β else α))
  refine famCloses_of_links e hcl (τ := τ) ?_ ?_ ?_
  · rintro (s | s | b)
    · exact (p₁ t₁ ht₁).apply_mate s
    · rw [sum_mate_inr, hB]
      by_cases h1 : s = γ
      · subst h1; simp [τ]
      by_cases h2 : s = A₂.mate γ
      · subst h2; simp [τ]
      · rw [splitPair_of_ne h1 h2]
        have h3 : A₂.mate s ≠ γ := fun h => h2 (A₂.mate_eq_iff.1 h)
        have h4 : A₂.mate s ≠ A₂.mate γ := fun h => h1 (A₂.injective h)
        simp [τ, h1, h2, h3, htm]
    · rw [sum_mate_inr, hB]
      cases b <;> simp [τ]
  · rintro ⟨_ | _, _ | _⟩ <;> rfl
  · rintro (s | s) <;> rfl

end Eppdc.Relay
