module

public import Eppdc.Double.Transport
public import Eppdc.Double.Two

/-!
# Two contacts and cuts

The vertices of the clique are `0, …, n`, and the attaching vertex `c` is represented by the number
`n + 1`, which gets the smallest rank.

* `nearGraph n`: the complete graph on `0, …, n` without the edge `0n`.
* `cGraph n Z`: the complete graph on `0, …, n` together with `c`, whose contacts are the elements of
  `Z`.
* `LowState`: a strong double system on `cGraph n Z` together with the information that is needed for
  the next cut.
* `lowState_start` (Lemma `double:two`), `LowState.step` (Lemma `double:cut`).
* `doubleCase_of_lowState`: the renaming of `c, 0, …, n` as `1, …, n + 2`.
* `NearFamily`, `doubleCase_low`: Lemma `double:restrict` as a hypothesis and Proposition
  `double:low`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Eppdc.Double

open Eppdc.Joining

/-- The complete graph on `0, …, n` without the edge `0n`. -/
def nearGraph (n : ℕ) : OGraph ℕ := mkGraph 0 (n + 1) fun u w => !(u == 0 && w == n)

theorem mem_nearGraph {n u : ℕ} : u ∈ (nearGraph n).verts ↔ u ≤ n := by
  rw [nearGraph, mem_mkGraph]; omega

theorem adj_nearGraph {n u w : ℕ} : (nearGraph n).graph.Adj u w ↔
    u ≠ w ∧ u ≤ n ∧ w ≤ n ∧ ¬ (min u w = 0 ∧ max u w = n) := by
  change (u ≠ w ∧ (0 ≤ u ∧ u < 0 + (n + 1)) ∧ (0 ≤ w ∧ w < 0 + (n + 1)) ∧
    (!(min u w == 0 && max u w == n)) = true) ↔ _
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by omega, by omega, by tauto⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by omega, by omega, by tauto⟩

/-- The complete graph on `0, …, n` together with the smallest vertex `c`, represented by `n + 1`,
whose contacts are the elements of `Z`. -/
def cGraph (n : ℕ) (Z : Finset ℕ) : OGraph ℕ where
  graph :=
    { Adj := fun u w => u ≠ w ∧ u ≤ n + 1 ∧ w ≤ n + 1 ∧ (max u w = n + 1 → min u w ∈ Z)
      symm := ⟨fun u w h => ⟨h.1.symm, h.2.2.1, h.2.1, by
        rw [min_comm, max_comm]; exact h.2.2.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  verts := insert (n + 1) (nearGraph n).verts
  rank := fun u => if u = n + 1 then -1 else (u : ℤ)
  rank_injOn := by
    intro u _ w _ h
    by_cases h1 : u = n + 1 <;> by_cases h2 : w = n + 1 <;>
      simp only [h1, h2, ite_true, ite_false] at h ⊢ <;> omega
  adj_mem := fun u w h => by
    rw [Finset.mem_insert, Finset.mem_insert, mem_nearGraph, mem_nearGraph]
    omega

theorem mem_cGraph {n u : ℕ} {Z : Finset ℕ} : u ∈ (cGraph n Z).verts ↔ u ≤ n + 1 := by
  change u ∈ insert (n + 1) (nearGraph n).verts ↔ _
  rw [Finset.mem_insert, mem_nearGraph]; omega

theorem adj_cGraph {n u w : ℕ} {Z : Finset ℕ} : (cGraph n Z).graph.Adj u w ↔
    u ≠ w ∧ u ≤ n + 1 ∧ w ≤ n + 1 ∧ (max u w = n + 1 → min u w ∈ Z) := Iff.rfl

theorem rank_cGraph {n u : ℕ} {Z : Finset ℕ} (h : u ≤ n) : (cGraph n Z).rank u = (u : ℤ) :=
  ite_eq_right (by omega)

theorem rank_cGraph_c {n : ℕ} {Z : Finset ℕ} : (cGraph n Z).rank (n + 1) = -1 := ite_eq_left rfl

theorem isTwoContacts_near {n : ℕ} (hn : 1 ≤ n) :
    IsTwoContacts (nearGraph n) (cGraph n {0, n}) (n + 1) n 0 where
  verts := rfl
  new := fun h => by have := mem_nearGraph.1 h; omega
  lt := fun u hu => by
    rw [rank_cGraph_c, rank_cGraph (mem_nearGraph.1 hu)]; omega
  rank := fun u hu => rank_cGraph (mem_nearGraph.1 hu)
  adj := fun u w => by
    rw [adj_cGraph, adj_nearGraph, Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases h5 : max u w = n + 1
      · have := h4 h5
        omega
      · omega
    · intro h
      omega

theorem isAddEdge_cGraph {n z : ℕ} {Z : Finset ℕ} (hz : z ≤ n) :
    IsAddEdge (cGraph n Z) (cGraph n (insert z Z)) (n + 1) z where
  verts := rfl
  rank := rfl
  adj := fun u w => by
    rw [adj_cGraph, adj_cGraph, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases h5 : max u w = n + 1
      · rcases h4 h5 with h6 | h6
        · right; omega
        · exact Or.inl ⟨h1, h2, h3, fun _ => h6⟩
      · exact Or.inl ⟨h1, h2, h3, fun h => absurd h h5⟩
    · rintro (⟨h1, h2, h3, h4⟩ | h)
      · exact ⟨h1, h2, h3, fun h => Or.inr (h4 h)⟩
      · exact ⟨by omega, by omega, by omega, fun _ => Or.inl (by omega)⟩

/-- The situation after some cuts: there is a strong double system for the set `Z` of contacts in
which `i⁻` is an arrival, the path at `i⁻` without its last letter `c` satisfies `PP`, and the arms
`L_j` with `3 ≤ j < i` are those of a member of `𝔖`. -/
def LowState (n : ℕ) (𝔖 : Set (Start ℕ → List ℕ)) (Z : Finset ℕ) (i : ℕ)
    (PP : List ℕ → Prop) : Prop :=
  ∃ 𝔇 : Set (Start ℕ → List ℕ), StrongDouble (cGraph n Z) (n + 1) 𝔇 ∧ ∀ U ∈ 𝔇,
    (∃ P, PP P ∧ U (i, false) = P ++ [n + 1]) ∧
      ∃ σ ∈ 𝔖, ∀ j, 3 ≤ j → j < i → U (j, false) = σ (j, false)

variable {n i j z : ℕ} {𝔖 : Set (Start ℕ → List ℕ)} {Z : Finset ℕ} {PP PP' : List ℕ → Prop}

/-- **Two contacts**: the application of Lemma `double:two` to a flexible set of systems on the
complete graph on `0, …, n` without the edge `0n` in which `R₀` contains `n` and none of the arms
`L_j` with `j ≥ 3` ends at `0`. -/
theorem lowState_start (hn : 3 ≤ n) (hS : FlexibleSet (nearGraph n) 𝔖)
    (h1 : ∀ σ ∈ 𝔖, n ∈ σ (0, true))
    (h2 : ∀ σ ∈ 𝔖, ∀ j, 3 ≤ j → j ≤ n → (σ (j, false)).getLast? ≠ some 0) :
    LowState n 𝔖 {0, n} n fun P => P = [n, 0] := by
  have hr : ∀ u, (nearGraph n).rank u = (u : ℤ) := fun _ => rfl
  refine ⟨_, strongDouble_two (isTwoContacts_near (by omega)) (mem_nearGraph.2 le_rfl)
    (mem_nearGraph.2 (Nat.zero_le _)) (by omega) (fun u _ => ?_) (fun u hu => ?_) ?_ hS h1
    fun σ hσ => h2 σ hσ n hn le_rfl, ?_⟩
  · rw [hr, hr]; omega
  · rw [hr, hr]; exact_mod_cast mem_nearGraph.1 hu
  · rw [adj_nearGraph]
    rintro ⟨-, -, -, h⟩
    exact h (by omega)
  · rintro _ ⟨σ, hσ, k, rfl⟩
    refine ⟨⟨[n, 0], rfl, twoWord_x (by omega) k⟩, σ, hσ, fun j hj hj' => ?_⟩
    refine twoWord_other (by dsimp only; omega) (by dsimp only; omega) (fun e => ?_)
      (h2 σ hσ j hj hj'.le)
    have := congrArg Prod.fst e
    dsimp only at this
    omega

/-- **One cut**: the application of Lemma `double:cut` with `a = i⁻` and `b = j⁻` at the vertex
`z`. -/
theorem LowState.step (H : LowState n 𝔖 Z i PP) (hS : FlexibleSet (nearGraph n) 𝔖) (hj : 3 ≤ j)
    (hji : j < i) (hi : i ≤ n) (hz : z ≤ n) (hzZ : z ∉ Z)
    (h : ∀ P, PP P → ∀ σ ∈ 𝔖, ∃ P' Q, σ (j, false) = P' ++ z :: Q ∧ z ∉ P' ∧
      (∀ u ∈ z :: Q, u < i ∧ u ∉ P) ∧ PP' (P' ++ [z])) :
    LowState n 𝔖 (insert z Z) j PP' := by
  obtain ⟨𝔇, h𝔇, hU⟩ := H
  -- the arm at `j⁻` and its letters
  have hword : ∀ U ∈ 𝔇, ∃ P P' Q, U (i, false) = P ++ [n + 1] ∧ U (j, false) = P' ++ z :: Q ∧
      z ∉ P' ∧ (∀ u ∈ z :: Q, u < i ∧ u ∉ P) ∧ PP' (P' ++ [z]) ∧ n + 1 ∉ U (j, false) := by
    intro U hU'
    obtain ⟨⟨P, hP, e1⟩, σ, hσ, e2⟩ := hU U hU'
    obtain ⟨P', Q, e3, h4, h5, h6⟩ := h P hP σ hσ
    refine ⟨P, P', Q, e1, by rw [e2 j hj hji, e3], h4, h5, h6, fun h7 => ?_⟩
    rw [e2 j hj hji] at h7
    have hjv : j ∈ (nearGraph n).verts := mem_nearGraph.2 (by omega)
    have := ((hS.1 σ hσ).arm (j, false) (OGraph.mem_starts.2 hjv)).mem_verts hjv _ h7
    have := mem_nearGraph.1 this
    omega
  have hdrop : ∀ {P' Q : List ℕ}, z ∉ P' →
      (P' ++ z :: Q).dropWhile (fun u => decide (u ≠ z)) = z :: Q := by
    intro P' Q hP'
    rw [List.dropWhile_append_of_pos fun u hu => by
      simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun e => hP' (e ▸ hu)]
    simp
  refine ⟨_, strongDouble_cut (isAddEdge_cGraph hz) h𝔇 (i := i) (j := j) (mem_cGraph.2 (by omega))
    (mem_cGraph.2 (by omega)) (by omega) (by omega) (by omega) (mem_cGraph.2 (by omega))
    (by omega) (fun h => hzZ ?_) (fun U hU' => ?_) (fun U hU' => ?_) (fun U hU' u hu => ?_), ?_⟩
  · have := (adj_cGraph.1 h).2.2.2 (by omega)
    rwa [min_eq_right (by omega)] at this
  · obtain ⟨P, P', Q, e1, -⟩ := hword U hU'
    rw [e1]; simp
  · obtain ⟨P, P', Q, -, e2, -, -, -, h7⟩ := hword U hU'
    refine ⟨?_, h7⟩
    rw [e2]; simp
  · obtain ⟨P, P', Q, e1, e2, h3, h4, -, h7⟩ := hword U hU'
    rw [e2, hdrop h3] at hu
    obtain ⟨h5, h6⟩ := h4 u hu
    rw [rank_cGraph hi, rank_cGraph (by omega), e1]
    refine ⟨by exact_mod_cast h5, fun h8 => ?_⟩
    rcases List.mem_append.1 h8 with h8 | h8
    · exact h6 h8
    · have : u = n + 1 := by simpa using h8
      omega
  · rintro _ ⟨U, hU', rfl⟩
    obtain ⟨P, P', Q, e1, e2, h3, h4, h5, h7⟩ := hword U hU'
    obtain ⟨-, σ, hσ, e4⟩ := hU U hU'
    refine ⟨⟨P' ++ [z], h5, ?_⟩, σ, hσ, fun k hk hk' => ?_⟩
    · rw [cutWord_b (by omega) h3 e2]; simp
    · rw [cutWord_other, e4 k hk (by omega)]
      · intro e; have := congrArg Prod.fst e; dsimp only at this; omega
      · intro e; have := congrArg Prod.fst e; dsimp only at this; omega

/-- **Renaming** `c, 0, …, n` as `1, 2, …, n + 2`: a strong double system on `cGraph n Z` settles the
pair `(n + 2, |Z|)`. -/
theorem doubleCase_of_lowState (H : LowState n 𝔖 Z i PP) (hZ : ∀ z ∈ Z, z ≤ n) (hnZ : n ∈ Z)
    (hn : 4 ≤ n) (hc : Z.card ≤ n) : DoubleCase (n + 2) Z.card := by
  classical
  obtain ⟨𝔇, h𝔇, -⟩ := H
  let φ : ℕ → ℕ := fun u => if u = n + 1 then 1 else u + 2
  have hφ : Function.Injective φ := by
    intro a b h
    simp only [φ] at h
    split_ifs at h <;> omega
  have hinj : Function.Injective fun u : ℕ => u + 2 := fun a b h => by simpa using h
  obtain ⟨𝔖', h𝔖', -⟩ := strongDouble_transport (φ := φ) (D := cGraph n Z)
    (D' := dGraph (n + 2) (Z.image fun u => u + 2)) hφ.injOn (by
      ext u
      rw [mem_dGraph, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases e : u = 1
        · exact ⟨n + 1, mem_cGraph.2 le_rfl, by simp [φ, e]⟩
        · refine ⟨u - 2, mem_cGraph.2 (by omega), ?_⟩
          simp only [φ]
          rw [ite_eq_right (by omega)]
          omega
      · rintro ⟨w, hw, rfl⟩
        have := mem_cGraph.1 hw
        simp only [φ]
        split_ifs <;> omega)
    (by
      intro u hu w hw
      have hu' := mem_cGraph.1 hu
      have hw' := mem_cGraph.1 hw
      rw [adj_cGraph]
      change (φ u ≠ φ w ∧ (1 ≤ φ u ∧ φ u < 1 + (n + 2)) ∧ (1 ≤ φ w ∧ φ w < 1 + (n + 2)) ∧
        decide (min (φ u) (φ w) ≠ 1 ∨ max (φ u) (φ w) ∈ Z.image fun u => u + 2) = true) ↔ _
      rw [decide_eq_true_eq, hφ.ne_iff]
      have hone : ∀ k, k + 2 ∈ (Z.image fun u => u + 2) ↔ k ∈ Z := fun k =>
        hinj.mem_finset_image
      by_cases e1 : u = n + 1
      · by_cases e2 : w = n + 1
        · constructor
          · rintro ⟨h, -⟩; omega
          · rintro ⟨h, -⟩; omega
        · have f1 : φ u = 1 := ite_eq_left e1
          have f2 : φ w = w + 2 := ite_eq_right e2
          rw [f1, f2, max_eq_right (by omega), min_eq_left (by omega), hone,
            max_eq_left (by omega), min_eq_right (by omega)]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩
            exact ⟨h1, hu', hw', fun _ => h4.resolve_left fun h => h rfl⟩
          · rintro ⟨h1, h2, h3, h4⟩
            exact ⟨h1, by omega, by omega, Or.inr (h4 e1)⟩
      · by_cases e2 : w = n + 1
        · have f1 : φ u = u + 2 := ite_eq_right e1
          have f2 : φ w = 1 := ite_eq_left e2
          rw [f1, f2, max_eq_left (by omega), min_eq_right (by omega), hone,
            max_eq_right (by omega), min_eq_left (by omega)]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩
            exact ⟨h1, hu', hw', fun _ => h4.resolve_left fun h => h rfl⟩
          · rintro ⟨h1, h2, h3, h4⟩
            exact ⟨h1, by omega, by omega, Or.inr (h4 e2)⟩
        · have f1 : φ u = u + 2 := ite_eq_right e1
          have f2 : φ w = w + 2 := ite_eq_right e2
          rw [f1, f2]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩
            exact ⟨h1, hu', hw', fun h => absurd h (by omega)⟩
          · rintro ⟨h1, h2, h3, h4⟩
            exact ⟨h1, by omega, by omega, Or.inl (by omega)⟩)
    (by
      intro u hu w hw
      have hu' := mem_cGraph.1 hu
      have hw' := mem_cGraph.1 hw
      change ((φ u : ℕ) : ℤ) < ((φ w : ℕ) : ℤ) ↔ _
      by_cases e1 : u = n + 1 <;> by_cases e2 : w = n + 1
      · rw [e1, e2]; simp
      · rw [e1, rank_cGraph_c, rank_cGraph (by omega)]
        simp only [φ, e2, ite_true, ite_false]; omega
      · rw [e2, rank_cGraph_c, rank_cGraph (by omega)]
        simp only [φ, e1, ite_true, ite_false]; omega
      · rw [rank_cGraph (by omega), rank_cGraph (by omega)]
        simp only [φ, e1, e2, ite_false]; omega) h𝔇
  have hφc : φ (n + 1) = 1 := ite_eq_left rfl
  rw [hφc] at h𝔖'
  refine ⟨Z.image fun u => u + 2, fun u hu => ?_, Finset.mem_image_of_mem _ hnZ,
    Finset.card_image_of_injective _ hinj, 𝔖', h𝔖', fun τ hτ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    have := hZ z hz
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · omega
  · omega

/-! ### Large cliques: Proposition `double:low` -/

/-- **The properties of the set `𝔑'_n` that are needed for Proposition `double:low`**, that is, the
statement of Lemma `double:restrict`: `𝔖` is a flexible set of systems on the natural order of the
complete graph on `0, …, n` without the edge `0n` such that in every member

* `R₀` contains `n`,
* one of the arms at `1⁻` and `2⁻` ends at `0`, that is, `0⁻` is paired with `1⁻` or `2⁻`,
* for `12 ≤ j < n` with `j ≡ 0, 1 (mod 4)` the arm `L_j` begins with `j, 0, j - 1`,
* if `11 < n`, then `L₁₁` begins with `11, 1, 9, 0, 10`,
* if `10 < n`, then `L₁₀` is `10, 1, 8, 2, 9, 3, 7, 0, 5` followed by `4, 6` or `6, 4`,
* if `9 < n`, then `L₉` ends at `4`. -/
structure NearFamily (n : ℕ) (𝔖 : Set (Start ℕ → List ℕ)) : Prop where
  flexible : FlexibleSet (nearGraph n) 𝔖
  zero : ∀ σ ∈ 𝔖, n ∈ σ (0, true)
  pair : ∀ σ ∈ 𝔖, (σ (1, false)).getLast? = some 0 ∨ (σ (2, false)).getLast? = some 0
  large : ∀ σ ∈ 𝔖, ∀ j, 12 ≤ j → j < n → j % 4 ≤ 1 → [j, 0, j - 1] <+: σ (j, false)
  eleven : ∀ σ ∈ 𝔖, 11 < n → [11, 1, 9, 0, 10] <+: σ (11, false)
  ten : ∀ σ ∈ 𝔖, 10 < n → σ (10, false) = [10, 1, 8, 2, 9, 3, 7, 0, 5, 4, 6] ∨
    σ (10, false) = [10, 1, 8, 2, 9, 3, 7, 0, 5, 6, 4]
  nine : ∀ σ ∈ 𝔖, 9 < n → (σ (9, false)).getLast? = some 4

/-- If `0⁻` is paired with `1⁻` or `2⁻`, then no arm `L_j` with `j ≥ 3` ends at `0`. -/
theorem last_ne_zero_of_pair {σ : Start ℕ → List ℕ} (hn : 3 ≤ n) (hσ : IsSystem (nearGraph n) σ)
    (h : (σ (1, false)).getLast? = some 0 ∨ (σ (2, false)).getLast? = some 0) (hj : 3 ≤ j)
    (hjn : j ≤ n) : (σ (j, false)).getLast? ≠ some 0 := by
  classical
  intro h3
  have hv : ∀ u, u ≤ n → ∀ ε, ((u, ε) : Start ℕ) ∈ (nearGraph n).starts := fun u hu ε =>
    OGraph.mem_starts.2 (mem_nearGraph.2 hu)
  have h0 : (σ (0, false)).getLast? = some 0 := by
    have : σ (0, false) = [0] := by
      refine arm_eq_singleton (hσ.arm (0, false) (hv 0 (by omega) _)) fun u _ h => ?_
      have h' : (u : ℤ) < ((0 : ℕ) : ℤ) := signOK_false.1 h
      omega
    rw [this]; rfl
  obtain ⟨k, hk, hk'⟩ : ∃ k, (k = 1 ∨ k = 2) ∧ (σ (k, false)).getLast? = some 0 := by
    rcases h with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨2, Or.inr rfl, h⟩
  have hcard := hσ.term_twice 0 (mem_nearGraph.2 (Nat.zero_le _))
  have hsub : ({(0, false), (k, false), (j, false)} : Finset (Start ℕ)) ⊆
      (nearGraph n).starts.filter fun s => (σ s).getLast? = some 0 := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact Finset.mem_filter.2 ⟨hv 0 (by omega) _, h0⟩
    · exact Finset.mem_filter.2 ⟨hv k (by omega) _, hk'⟩
    · exact Finset.mem_filter.2 ⟨hv j hjn _, h3⟩
  have h5 := Finset.card_le_card hsub
  rw [hcard, Finset.card_eq_three.2 ⟨(0, false), (k, false), (j, false), ?_, ?_, ?_, rfl⟩] at h5
  · omega
  · intro e; have := congrArg Prod.fst e; dsimp only at this; omega
  · intro e; have := congrArg Prod.fst e; dsimp only at this; omega
  · intro e; have := congrArg Prod.fst e; dsimp only at this; omega

/-- The set `J_n` of the starts at which the arms are cut. -/
def cutSet (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun j => 9 ≤ j ∧ (j ≤ 11 ∨ j % 4 ≤ 1)

/-- The vertices `z_j`. -/
def cutVertex (j : ℕ) : ℕ := if j = 9 then 4 else if j = 10 then 5 else j - 1

/-- The contacts after the cuts at all elements `j ≥ t` of `J_n`. -/
def contacts (n t : ℕ) : Finset ℕ :=
  {0, n} ∪ ((cutSet n).filter fun j => t ≤ j).image cutVertex

/-- The path at the arrival `i⁻` without its last letter. -/
def arrivalPath (n i : ℕ) (P : List ℕ) : Prop :=
  (i = n ∧ P = [n, 0]) ∨ (12 ≤ i ∧ P = [i, 0, i - 1]) ∨ (i = 11 ∧ P = [11, 1, 9, 0, 10]) ∨
    (i = 10 ∧ P = [10, 1, 8, 2, 9, 3, 7, 0, 5]) ∨ i = 9

theorem mem_cutSet : j ∈ cutSet n ↔ j < n ∧ 9 ≤ j ∧ (j ≤ 11 ∨ j % 4 ≤ 1) := by
  rw [cutSet, Finset.mem_filter, Finset.mem_range]

theorem cutVertex_injOn : Set.InjOn cutVertex (cutSet n) := by
  intro a ha b hb h
  have h1 := mem_cutSet.1 (Finset.mem_coe.1 ha)
  have h2 := mem_cutSet.1 (Finset.mem_coe.1 hb)
  simp only [cutVertex] at h
  split_ifs at h <;> omega

theorem cutVertex_bounds (h : j ∈ cutSet n) : 0 < cutVertex j ∧ cutVertex j < n := by
  have h1 := mem_cutSet.1 h
  simp only [cutVertex]
  split_ifs <;> omega

theorem contacts_succ {t : ℕ} (h : t ∈ cutSet n) :
    contacts n t = insert (cutVertex t) (contacts n (t + 1)) := by
  ext u
  simp only [contacts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (h1 | ⟨a, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inr (Or.inl h1)
    · by_cases e : a = t
      · exact Or.inl (by rw [e])
      · exact Or.inr (Or.inr ⟨a, ⟨h1, by omega⟩, rfl⟩)
  · rintro (h1 | h1 | ⟨a, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inr ⟨t, ⟨h, le_rfl⟩, h1.symm⟩
    · exact Or.inl h1
    · exact Or.inr ⟨a, ⟨h1, by omega⟩, rfl⟩

theorem contacts_succ_of_notMem {t : ℕ} (h : t ∉ cutSet n) :
    contacts n t = contacts n (t + 1) := by
  have : ((cutSet n).filter fun j => t ≤ j) = (cutSet n).filter fun j => t + 1 ≤ j := by
    refine Finset.filter_congr fun a ha => ?_
    have : a ≠ t := fun e => h (e ▸ ha)
    omega
  rw [contacts, contacts, this]

theorem cutVertex_notMem {t : ℕ} (h : t ∈ cutSet n) : cutVertex t ∉ contacts n (t + 1) := by
  have h1 := cutVertex_bounds h
  simp only [contacts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_filter]
  rintro ((h2 | h2) | ⟨a, ⟨h2, h3⟩, h4⟩)
  · omega
  · omega
  · have := cutVertex_injOn (Finset.mem_coe.2 h2) (Finset.mem_coe.2 h) h4
    omega

/-- **The induction in the proof of Proposition `double:low`**: the strong double systems after the
cuts at all elements `j ≥ t` of `J_n`. -/
theorem NearFamily.lowState (H : NearFamily n 𝔖) (hn : 10 ≤ n) : ∀ k t : ℕ, t + k = n → 9 ≤ t →
    ∃ i, t ≤ i ∧ i ≤ n ∧ LowState n 𝔖 (contacts n t) i (arrivalPath n i) := by
  intro k
  induction k with
  | zero =>
    intro t ht _
    obtain rfl : t = n := ht
    refine ⟨t, le_rfl, le_rfl, ?_⟩
    have h1 := lowState_start (by omega) H.flexible H.zero fun σ hσ j hj hjn =>
      last_ne_zero_of_pair (by omega) (H.flexible.1 σ hσ) (H.pair σ hσ) hj hjn
    have h2 : contacts t t = {0, t} := by
      have : ((cutSet t).filter fun j => t ≤ j) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun a ha => ?_
        have := (mem_cutSet.1 ha).1
        omega
      rw [contacts, this]; simp
    rw [h2]
    obtain ⟨𝔇, h3, h4⟩ := h1
    refine ⟨𝔇, h3, fun U hU => ⟨?_, (h4 U hU).2⟩⟩
    obtain ⟨P, hP, e⟩ := (h4 U hU).1
    exact ⟨P, Or.inl ⟨rfl, hP⟩, e⟩
  | succ k ih =>
    intro t ht ht9
    obtain ⟨i, hi, hin, hL⟩ := ih (t + 1) (by omega) (by omega)
    by_cases hmem : t ∈ cutSet n
    · obtain ⟨m1, m2, m3⟩ := mem_cutSet.1 hmem
      have hb := cutVertex_bounds hmem
      refine ⟨t, le_rfl, by omega, ?_⟩
      rw [contacts_succ hmem]
      refine hL.step H.flexible (by omega) (by omega) hin hb.2.le (cutVertex_notMem hmem) ?_
      intro P hP σ hσ
      have harm := (H.flexible.1 σ hσ).arm (t, false)
        (OGraph.mem_starts.2 (mem_nearGraph.2 (by omega)))
      have hsmall : ∀ u ∈ σ (t, false), u ≤ t := by
        intro u hu
        rw [harm.eq_cons] at hu
        rcases List.mem_cons.1 hu with h | h
        · exact h.le
        · have h' : (u : ℤ) < ((t : ℕ) : ℤ) := signOK_false.1 (harm.sign u h)
          omega
      have hnod := harm.nodup
      by_cases c1 : 12 ≤ t
      · obtain ⟨Q, hQ⟩ := H.large σ hσ t c1 m1 (by omega)
        have hz : cutVertex t = t - 1 := by
          simp only [cutVertex]; split_ifs <;> omega
        rw [hz]
        refine ⟨[t, 0], Q, by rw [← hQ]; rfl, by simp; omega, fun u hu => ?_,
          Or.inr (Or.inl ⟨c1, rfl⟩)⟩
        rw [← hQ] at hsmall hnod
        have h1 := hsmall u (by
          change u ∈ t :: 0 :: (t - 1) :: Q
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
        have hnod' : (t :: 0 :: (t - 1) :: Q).Nodup := hnod
        have h2 : u ≠ t := by
          rintro rfl
          exact (List.nodup_cons.1 hnod').1 (List.mem_cons_of_mem _ hu)
        have h3 : u ≠ 0 := by
          rintro rfl
          exact (List.nodup_cons.1 (List.nodup_cons.1 hnod').2).1 hu
        refine ⟨by omega, ?_⟩
        rcases hP with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        · omega
        · omega
        · omega
      obtain rfl | rfl | rfl : t = 11 ∨ t = 10 ∨ t = 9 := by omega
      · obtain ⟨Q, hQ⟩ := H.eleven σ hσ m1
        refine ⟨[11, 1, 9, 0], Q, by rw [← hQ]; rfl, by decide, fun u hu => ?_,
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        have hu' : u ∈ 10 :: Q := hu
        rw [← hQ] at hsmall hnod
        have h1 := hsmall u (by
          change u ∈ 11 :: 1 :: 9 :: 0 :: 10 :: Q
          simp only [List.mem_cons] at hu' ⊢; tauto)
        have hnod' : (11 :: 1 :: 9 :: 0 :: 10 :: Q).Nodup := hnod
        have h2 : u ≠ 11 := by
          rintro rfl
          exact (List.nodup_cons.1 hnod').1 (by simp only [List.mem_cons] at hu' ⊢; tauto)
        have h3 : u ≠ 0 := by
          rintro rfl
          exact (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1
            (List.nodup_cons.1 hnod').2).2).2).1 hu'
        refine ⟨by omega, ?_⟩
        rcases hP with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        · omega
        · omega
        · omega
      · have hP' : ∀ u, u = 4 ∨ u = 5 ∨ u = 6 → u ∉ P := by
          intro u hu
          rcases hP with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, rfl⟩ | ⟨h, -⟩ | h
          · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          · omega
          · omega
        rcases H.ten σ hσ m1 with h | h
        · refine ⟨[10, 1, 8, 2, 9, 3, 7, 0], [4, 6], h, by decide, fun u hu => ?_,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
          have hu' : u = 5 ∨ u = 4 ∨ u = 6 := by simpa [cutVertex] using hu
          exact ⟨by omega, hP' u (by omega)⟩
        · refine ⟨[10, 1, 8, 2, 9, 3, 7, 0], [6, 4], h, by decide, fun u hu => ?_,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
          have hu' : u = 5 ∨ u = 6 ∨ u = 4 := by simpa [cutVertex] using hu
          exact ⟨by omega, hP' u (by omega)⟩
      · obtain ⟨w, hw⟩ := getLast?_eq_some_iff_append.1 (H.nine σ hσ m1)
        rw [hw] at hnod
        refine ⟨w, [], hw, fun h => ?_, fun u hu => ?_, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
        · exact (List.nodup_append.1 hnod).2.2 4 h 4 (by simp) rfl
        · have hu' : u = 4 := by simpa [cutVertex] using hu
          refine ⟨by omega, ?_⟩
          rcases hP with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | h
          · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          · omega
    · refine ⟨i, by omega, hin, ?_⟩
      rw [contacts_succ_of_notMem hmem]
      exact hL

theorem card_contacts (hn : 1 ≤ n) (t : ℕ) :
    (contacts n t).card = ((cutSet n).filter fun j => t ≤ j).card + 2 := by
  rw [contacts, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_pair, add_comm]
  · omega
  · exact cutVertex_injOn.mono fun a ha =>
      Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
  · rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu'
    have := cutVertex_bounds (Finset.mem_filter.1 ha).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    omega

/-- The number of elements of `J_n`. -/
theorem card_cutSet : ∀ k, (cutSet (12 + k)).card = 3 + 2 * (k / 4) + min (k % 4) 2 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k % 4 ≤ 1
    · have : cutSet (12 + (k + 1)) = insert (12 + k) (cutSet (12 + k)) := by
        ext a; rw [Finset.mem_insert, mem_cutSet, mem_cutSet]; omega
      rw [this, Finset.card_insert_of_notMem (by rw [mem_cutSet]; omega), ih]
      omega
    · have : cutSet (12 + (k + 1)) = cutSet (12 + k) := by
        ext a; rw [mem_cutSet, mem_cutSet]; omega
      rw [this, ih]
      omega

/-- **Proposition `double:low`, first part**: for every `p ≤ |J_n|` a set of systems with the
properties of Lemma `double:restrict` settles the pair `(n + 2, p + 2)`. -/
theorem NearFamily.doubleCase (H : NearFamily n 𝔖) (hn : 10 ≤ n) {p : ℕ}
    (hp : p ≤ (cutSet n).card) : DoubleCase (n + 2) (p + 2) := by
  -- a suitable threshold
  have key : ∀ k t, t + k = n → ∀ p ≤ ((cutSet n).filter fun j => t ≤ j).card,
      ∃ t', t ≤ t' ∧ t' ≤ n ∧ ((cutSet n).filter fun j => t' ≤ j).card = p := by
    intro k
    induction k with
    | zero =>
      intro t ht p hp
      have : ((cutSet n).filter fun j => t ≤ j) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun a ha => ?_
        have := (mem_cutSet.1 ha).1
        omega
      rw [this] at hp
      exact ⟨t, le_rfl, by omega, by rw [this]; simp at hp ⊢; omega⟩
    | succ k ih =>
      intro t ht p hp
      by_cases h : p ≤ ((cutSet n).filter fun j => t + 1 ≤ j).card
      · obtain ⟨t', h1, h2, h3⟩ := ih (t + 1) (by omega) p h
        exact ⟨t', by omega, h2, h3⟩
      · refine ⟨t, le_rfl, by omega, ?_⟩
        have h4 : ((cutSet n).filter fun j => t ≤ j) ⊆
            insert t ((cutSet n).filter fun j => t + 1 ≤ j) := by
          intro a ha
          obtain ⟨h5, h6⟩ := Finset.mem_filter.1 ha
          by_cases e : a = t
          · exact Finset.mem_insert.2 (Or.inl e)
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h5, by omega⟩)
        have h5 := (Finset.card_le_card h4).trans (Finset.card_insert_le _ _)
        omega
  have hall : ((cutSet n).filter fun j => 9 ≤ j) = cutSet n :=
    Finset.filter_true_of_mem fun a ha => (mem_cutSet.1 ha).2.1
  obtain ⟨t, h1, h2, h3⟩ := key (n - 9) 9 (by omega) p (by rwa [hall])
  obtain ⟨i, -, -, hL⟩ := H.lowState hn (n - t) t (by omega) h1
  have hcard := card_contacts (n := n) (by omega) t
  rw [h3] at hcard
  have hsub : (cutSet n).card ≤ n - 9 := by
    have : cutSet n ⊆ Finset.Ico 9 n := fun a ha => by
      have := mem_cutSet.1 ha
      exact Finset.mem_Ico.2 ⟨this.2.1, this.1⟩
    simpa using Finset.card_le_card this
  rw [← hcard]
  refine doubleCase_of_lowState hL (fun z hz => ?_) ?_ (by omega) (by omega)
  · simp only [contacts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_filter] at hz
    rcases hz with (h | h) | ⟨a, ⟨h, -⟩, rfl⟩
    · omega
    · omega
    · exact (cutVertex_bounds h).2.le
  · simp [contacts]

/-- **Proposition `double:low`**: for `m ≥ 12` and `2 ≤ d ≤ m - 9 - 2g` with `g = ⌊(m - 11) / 4⌋` the
pair `(m, d)` is settled by a set of systems with the properties of Lemma `double:restrict`. -/
theorem doubleCase_low {m d : ℕ} (hm : 12 ≤ m) (hd : 2 ≤ d) (hd' : d + 9 + 2 * ((m - 11) / 4) ≤ m)
    (H : ∃ 𝔖, NearFamily (m - 2) 𝔖) : DoubleCase m d := by
  obtain ⟨𝔖, H⟩ := H
  have h1 : d - 2 ≤ (cutSet (m - 2)).card := by
    by_cases h : m < 14
    · obtain rfl | rfl : m = 12 ∨ m = 13 := by omega
      · have : (cutSet (12 - 2)).card = 1 := by decide
        omega
      · have : (cutSet (13 - 2)).card = 2 := by decide
        omega
    · have h2 := card_cutSet (m - 14)
      rw [show 12 + (m - 14) = m - 2 by omega] at h2
      omega
  have h2 := H.doubleCase (by omega) h1
  rwa [show m - 2 + 2 = m by omega, show d - 2 + 2 = d by omega] at h2

end Eppdc.Double
