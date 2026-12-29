module

public import Eppdc.Matchings.Contract
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Independent choices (Lemma `lem:choices`)

* `exists_sum_closes`: two groups of ports.
* `exists_sigma_closes`: a finite family of groups whose group graph is connected.

A flexible set on an odd number of ports is vacuous and may be empty, so the nonemptiness of
the flexible sets (automatic for an even number of ports, see `Flexible.nonempty_of_even`) is
a hypothesis here.
-/

@[expose] public section

namespace Eppdc

namespace PerfMatching

variable {S₁ S₂ : Type*}

/-- If `A₁` closes `M / B` and `M` has a pair joining the two groups, then `(S₁ ⊕ S₂, M ⊔ A₁)`
has no cycle (stated after interchanging the two groups). -/
theorem noCycle_of_closes_induced [Finite S₁] [Finite S₂] {M : PerfMatching (S₁ ⊕ S₂)}
    {B : PerfMatching S₂} {A₁ : PerfMatching S₁} (h : A₁.Closes (M.induced B))
    (hM : ∃ x y, M.mate (Sum.inl x) = Sum.inr y) :
    NoCycle (M.map (Equiv.sumComm S₁ S₂)) A₁ := by
  intro x
  by_contra hx
  push Not at hx
  obtain ⟨x₀, y₀, hxy⟩ := hM
  -- the walk from `x` to `x₀` in `Γ(A₁, M / B)` is a walk along `M` and `A₁`
  have key : AltConn (M.map (Equiv.sumComm S₁ S₂)) A₁ (Sum.inr x) (Sum.inr x₀) := by
    have h0 : AltReach A₁.mate (M.induced B).mate x x₀ := h x x₀
    refine h0.induct (P := fun z => AltConn (M.map (Equiv.sumComm S₁ S₂)) A₁
      (Sum.inr x) (Sum.inr z)) (AltConn.refl _) ?_ ?_
    · intro a ha
      exact ha.trans (AltConn.inr_mate _ _ a)
    · intro a ha
      have h1 := ha.trans (AltConn.mate _ _ (Sum.inr a))
      rcases hMa : M.mate (Sum.inl a) with b | b
      · rw [induced_mate_of_inl B hMa]
        simpa [hMa] using h1
      · exact absurd (by simpa [hMa] using h1) (hx b)
  have h2 := key.trans (AltConn.mate _ _ (Sum.inr x₀))
  exact hx y₀ (by simpa [hxy] using h2)

/-- The step of the proof of `lem:choices`: if `A₁` closes `M / B` and `M` has a pair joining
the two groups, then `A₁` can be completed by a member of any flexible set on the second
group to a matching that closes `M`. -/
theorem exists_right_closes [Finite S₁] [Finite S₂] {M : PerfMatching (S₁ ⊕ S₂)}
    {B : PerfMatching S₂} {A₁ : PerfMatching S₁} (h : A₁.Closes (M.induced B))
    {𝒜₂ : Set (PerfMatching S₂)} (h₂ : Flexible 𝒜₂)
    (hM : ∃ x y, M.mate (Sum.inl x) = Sum.inr y) : ∃ A₂ ∈ 𝒜₂, (A₁.sum A₂).Closes M := by
  have hn := noCycle_of_closes_induced h hM
  obtain ⟨A₂, hA₂, hc₂⟩ := h₂ ((M.map (Equiv.sumComm S₁ S₂)).induced A₁)
  have : Nonempty S₂ := let ⟨_, y, _⟩ := hM; ⟨y⟩
  refine ⟨A₂, hA₂, ?_⟩
  rw [← closes_map (Equiv.sumComm S₁ S₂), sum_map_sumComm]
  exact sum_closes_iff.2 ⟨hn, hc₂⟩

/-- **Lemma `lem:choices` (Independent choices), two groups.**  Let `𝒜₁` and `𝒜₂` be flexible
sets on finite sets of ports, `𝒜₂` nonempty, and let `M` have a pair joining the two groups.
Then `A₁ ∪ A₂` closes `M` for some `A₁ ∈ 𝒜₁` and `A₂ ∈ 𝒜₂`. -/
theorem exists_sum_closes [Finite S₁] [Finite S₂] {𝒜₁ : Set (PerfMatching S₁)}
    {𝒜₂ : Set (PerfMatching S₂)} (h₁ : Flexible 𝒜₁) (h₂ : Flexible 𝒜₂) (hne : 𝒜₂.Nonempty)
    {M : PerfMatching (S₁ ⊕ S₂)} (hM : ∃ x y, M.mate (Sum.inl x) = Sum.inr y) :
    ∃ A₁ ∈ 𝒜₁, ∃ A₂ ∈ 𝒜₂, (A₁.sum A₂).Closes M := by
  obtain ⟨B, -⟩ := hne
  obtain ⟨A₁, hA₁, hc₁⟩ := h₁ (M.induced B)
  exact ⟨A₁, hA₁, exists_right_closes hc₁ h₂ hM⟩

/-! ### Families of groups -/

/-- The group graph of `M`: two groups `i ≠ j` are adjacent if `M` has a pair with one port in
group `i` and the other in group `j`. -/
def groupGraph {κ : Type*} {T : κ → Type*} (M : PerfMatching (Σ i, T i)) : SimpleGraph κ where
  Adj i j := i ≠ j ∧ ∃ (x : T i) (y : T j), M.mate ⟨i, x⟩ = ⟨j, y⟩
  symm := ⟨by
    rintro i j ⟨h, x, y, hxy⟩
    exact ⟨h.symm, y, x, M.mate_eq_comm.1 hxy⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem groupGraph_adj {κ : Type*} {T : κ → Type*} {M : PerfMatching (Σ i, T i)} {i j : κ} :
    (groupGraph M).Adj i j ↔ i ≠ j ∧ ∃ (x : T i) (y : T j), M.mate ⟨i, x⟩ = ⟨j, y⟩ := Iff.rfl

/-- Splitting off the group `k`. -/
noncomputable def splitGroup {κ : Type*} (T : κ → Type*) (k : κ) :
    (Σ i : {i // i ≠ k}, T i) ⊕ T k ≃ Σ i, T i :=
  Equiv.ofBijective (Sum.elim (fun x => ⟨x.1.1, x.2⟩) (fun x => ⟨k, x⟩)) (by
    classical
    constructor
    · rintro (⟨⟨i, hi⟩, x⟩ | x) (⟨⟨j, hj⟩, y⟩ | y) h
      · obtain ⟨h1, h2⟩ := Sigma.mk.inj h
        dsimp only at h1
        subst h1
        cases h2
        rfl
      · exact absurd (congrArg Sigma.fst h) hi
      · exact absurd (congrArg Sigma.fst h).symm hj
      · cases (Sigma.mk.inj h).2
        rfl
    · rintro ⟨i, x⟩
      by_cases hi : i = k
      · subst hi
        exact ⟨Sum.inr x, rfl⟩
      · exact ⟨Sum.inl ⟨⟨i, hi⟩, x⟩, rfl⟩)

@[simp] theorem splitGroup_inl {κ : Type*} (T : κ → Type*) (k : κ) (i : {i // i ≠ k})
    (x : T i) : splitGroup T k (Sum.inl ⟨i, x⟩) = ⟨i.1, x⟩ := rfl

@[simp] theorem splitGroup_inr {κ : Type*} (T : κ → Type*) (k : κ) (x : T k) :
    splitGroup T k (Sum.inr x) = ⟨k, x⟩ := rfl

private theorem exists_sigma_closes_aux (n : ℕ) : ∀ {κ : Type*} [Finite κ] {T : κ → Type*}
    [∀ i, Finite (T i)] {𝒜 : ∀ i, Set (PerfMatching (T i))}, Nat.card κ = n →
    (∀ i, Flexible (𝒜 i)) → (∀ i, (𝒜 i).Nonempty) → ∀ {M : PerfMatching (Σ i, T i)},
    (groupGraph M).Connected → ∃ A : ∀ i, PerfMatching (T i), (∀ i, A i ∈ 𝒜 i) ∧
      (sigma A).Closes M := by
  classical
  induction n with
  | zero =>
    intro κ _ T _ 𝒜 hn _ _ M hM
    have := hM.nonempty
    exact absurd hn Nat.card_pos.ne'
  | succ n ih =>
    intro κ _ T _ 𝒜 hn hf hne M hM
    -- a group `k` whose removal keeps the group graph connected
    rcases subsingleton_or_nontrivial κ with hs | hnt
    · obtain ⟨k⟩ := hM.nonempty
      have : Unique κ := ⟨⟨k⟩, fun _ => Subsingleton.elim _ _⟩
      let e : (Σ i, T i) ≃ T default := Equiv.uniqueSigma T
      obtain ⟨A, hA, hc⟩ := hf default (M.map e)
      refine ⟨fun i => Unique.eq_default i ▸ A, fun i => ?_, ?_⟩
      · obtain rfl := Unique.eq_default i
        exact hA
      · rw [← closes_map e]
        convert hc using 1
        refine map_eq_of_comm e ?_
        rintro ⟨i, x⟩
        obtain rfl := Unique.eq_default i
        rfl
    · obtain ⟨k, hk⟩ := hM.exists_connected_induce_compl_singleton_of_finite_nontrivial
      obtain ⟨B, -⟩ := hne k
      let e := splitGroup T k
      let N : PerfMatching ((Σ i : {i // i ≠ k}, T i) ⊕ T k) := M.map e.symm
      have hNe : N.map e = M := map_map_symm e M
      have hNM : ∀ z, M.mate (e z) = e (N.mate z) := fun z => by rw [← hNe, map_mate_apply]
      -- the group graph of the induced matching is connected
      have hconn : (groupGraph (N.induced B)).Connected := by
        refine SimpleGraph.Connected.mono (G := (groupGraph M).comap Subtype.val) ?_ hk
        rintro ⟨i, hi⟩ ⟨j, hj⟩ ⟨hij, x, y, hxy⟩
        refine ⟨fun h => hij (congrArg Subtype.val h), x, y, ?_⟩
        refine induced_mate_of_inl B (e.injective ?_)
        rw [← hNM]
        exact hxy
      have hcard : Nat.card {i // i ≠ k} = n := by
        have := Fintype.ofFinite κ
        rw [Nat.card_eq_fintype_card] at hn ⊢
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        omega
      obtain ⟨A', hA', hc'⟩ := ih (𝒜 := fun i : {i // i ≠ k} => 𝒜 i) hcard (fun i => hf i)
        (fun i => hne i) hconn
      -- some pair of `M` leaves the group `k`
      have hlink : ∃ x y, N.mate (Sum.inl x) = Sum.inr y := by
        obtain ⟨j, hj⟩ : ∃ j, (groupGraph M).Adj k j := by
          obtain ⟨j, hj⟩ := exists_ne k
          obtain ⟨w⟩ := hM.preconnected k j
          cases w with
          | nil => exact absurd rfl hj
          | cons h _ => exact ⟨_, h⟩
        obtain ⟨hkj, y, x, hxy⟩ := hj
        refine ⟨⟨⟨j, hkj.symm⟩, x⟩, y, e.injective ?_⟩
        rw [← hNM]
        exact M.mate_eq_comm.1 hxy
      obtain ⟨Ak, hAk, hc⟩ := exists_right_closes hc' (hf k) hlink
      refine ⟨fun i => if h : i = k then h ▸ Ak else A' ⟨i, h⟩, fun i => ?_, ?_⟩
      · by_cases h : i = k
        · subst h; simpa using hAk
        · simpa [h] using hA' ⟨i, h⟩
      · rw [← closes_map e, hNe] at hc
        convert hc using 1
        refine (map_eq_of_comm e ?_).symm
        rintro (⟨⟨i, hi⟩, x⟩ | x)
        · simp [e, hi]
        · simp [e]

/-- **Lemma `lem:choices` (Independent choices), general form.**  Let `𝒜 i` be a nonempty
flexible set on the finite group `T i` of ports, for `i` in a finite type, and let the group
graph of `M` be connected.  Then there are `A i ∈ 𝒜 i` whose union closes `M`. -/
theorem exists_sigma_closes {κ : Type*} [Finite κ] {T : κ → Type*} [∀ i, Finite (T i)]
    {𝒜 : ∀ i, Set (PerfMatching (T i))} (hf : ∀ i, Flexible (𝒜 i))
    (hne : ∀ i, (𝒜 i).Nonempty) {M : PerfMatching (Σ i, T i)} (hM : (groupGraph M).Connected) :
    ∃ A : ∀ i, PerfMatching (T i), (∀ i, A i ∈ 𝒜 i) ∧ (sigma A).Closes M :=
  exists_sigma_closes_aux _ rfl hf hne hM

end PerfMatching

end Eppdc
