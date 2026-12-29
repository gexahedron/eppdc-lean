module

public import Eppdc.Double.Bounds
public import Eppdc.Double.Assembly
public import Eppdc.Double.SmallLeaf

/-!
# High degrees for large cliques (Proposition `double:high`)

* `LeafFamily`: the properties of the systems `𝔏_m` that are needed.
* `flexible_high`: the systems on `Λ_m` without the edges `1x`, `x ∈ X`.
* `doubleCase_high`: Proposition `double:high`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Eppdc.Double

open Eppdc.Joining

/-- The coefficient of `⟨u, v⟩` in the inventory of `𝓑₁₂^δ`. -/
def leftInv (δ u v : ℕ) : ℕ := blocksInv (leftBoundary δ) u v

/-- **The properties of the systems `𝔏_m` on `Λ_m` that are needed for Proposition `double:high`.**
The arms at `0⁻, …, 11⁻` belong to the left boundary `𝓑₁₂`, whose blocks are `leftBoundary 0`.  The
remaining data are the heads `head (j, false) = μ_j` for `12 ≤ j ≤ m` and `head (j, true) = ρ_j` for
`0 ≤ j ≤ m - 10` with their centres, and the right boundary `𝔅R` at `m⁺, …, (m - 9)⁺` with the
inventory `IR`. -/
structure LeafFamily (m : ℕ) (head : Start ℕ → List ℕ) (centre : Start ℕ → ℕ)
    (𝔅R : Set (Start ℕ → List ℕ)) (IR : ℕ → ℕ → ℕ) : Prop extends
    MiddlePart 6 m head centre 𝔅R IR where
  inv_adj : ∀ u v, (lamGraph m []).graph.Adj u v →
    leftInv 0 u v + middleInv 6 m head IR u v = 2
  inv_not : ∀ u v, ¬ (lamGraph m []).graph.Adj u v →
    leftInv 0 u v + middleInv 6 m head IR u v = 0
  /-- `R₀` contains `m`, already in its head `ρ₀`. -/
  zero : m ∈ head (0, true)
  /-- The heads in a complete group begin with the prefixes of Table `double:t-groups`. -/
  prefixes : ∀ j, 12 ≤ j → j - j % 4 + 3 ≤ m → oldPre j <+: head (j, false)
  /-- The letter `U` does not occur in `μ_W` and is not a neighbour of its centre. -/
  free : ∀ W, 15 ≤ W → W ≤ m → W % 4 = 3 → W - 2 ∉ head (W, false) ∧
    W - 2 ≠ centre (W, false) - 1 ∧ W - 2 ≠ centre (W, false) + 1

/-- The heads after the replacement in the first `t` complete groups. -/
def newHead (head : Start ℕ → List ℕ) (t : ℕ) (s : Start ℕ) : List ℕ :=
  if s.2 = false ∧ 12 ≤ s.1 ∧ s.1 < 12 + 4 * t then
    newPre s.1 ++ (head s).drop (oldPre s.1).length else head s

/-- The union of the sets `{T, V}` for the first `t` complete groups. -/
def groupDeleted : ℕ → List ℕ
  | 0 => []
  | t + 1 => groupDeleted t ++ [12 + 4 * t, 14 + 4 * t]

variable {m δ t : ℕ} {head : Start ℕ → List ℕ} {centre : Start ℕ → ℕ}
  {𝔅R : Set (Start ℕ → List ℕ)} {IR : ℕ → ℕ → ℕ}

theorem mem_groupDeleted {y : ℕ} : ∀ {t : ℕ}, y ∈ groupDeleted t →
    12 ≤ y ∧ y < 12 + 4 * t ∧ y % 2 = 0
  | 0, h => by cases h
  | t + 1, h => by
    rw [groupDeleted, List.mem_append] at h
    rcases h with h | h
    · have := mem_groupDeleted h; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega

theorem nodup_groupDeleted : ∀ t, (groupDeleted t).Nodup
  | 0 => List.nodup_nil
  | t + 1 => by
    rw [groupDeleted, List.nodup_append]
    refine ⟨nodup_groupDeleted t, by simp, fun a ha b hb e => ?_⟩
    have := mem_groupDeleted ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    omega

theorem length_groupDeleted : ∀ t, (groupDeleted t).length = 2 * t
  | 0 => rfl
  | t + 1 => by rw [groupDeleted, List.length_append, length_groupDeleted t]; simp; omega

theorem leftDeleted_facts : ∀ δ < 8, (leftDeleted δ).length = δ ∧ (leftDeleted δ).Nodup ∧
    ∀ y ∈ leftDeleted δ, 2 ≤ y ∧ y < 12 := by decide

/-- The inventory of the prefixes in the first `t` complete groups. -/
theorem sum_prefixes (u v : ℕ) : ∀ t, ∑ j ∈ Finset.Ico 12 (12 + 4 * t), ec (oldPre j) u v =
    ∑ j ∈ Finset.Ico 12 (12 + 4 * t), ec (newPre j) u v +
      2 * ((groupDeleted t).map fun x => (1, x)).count (min u v, max u v)
  | 0 => by simp [groupDeleted]
  | t + 1 => by
    have hs : ∀ f : ℕ → ℕ, ∑ j ∈ Finset.Ico 12 (12 + 4 * (t + 1)), f j =
        ∑ j ∈ Finset.Ico 12 (12 + 4 * t), f j +
          (f (12 + 4 * t + 0) + f (12 + 4 * t + 1) + f (12 + 4 * t + 2) + f (12 + 4 * t + 3)) := by
      intro f
      rw [show 12 + 4 * (t + 1) = 12 + 4 * t + 1 + 1 + 1 + 1 by omega,
        Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
        Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
      simp only [add_zero, add_assoc]
    have h := (group_inventory (H := 12 + 4 * t) (by omega) (by omega)).count_eq
      (min u v, max u v)
    have hr : List.range 4 = [0, 1, 2, 3] := by decide
    rw [hr] at h
    simp only [List.flatMap_cons, List.flatMap_nil, List.count_append, List.append_nil,
      ← ec_eq_count, List.count_cons, List.count_nil] at h
    rw [hs, hs, sum_prefixes u v t, groupDeleted, List.map_append, List.count_append]
    simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil]
    rw [show 12 + 4 * t + 2 = 14 + 4 * t by omega] at h ⊢
    omega

/-- **The replacement in the first `t` groups decreases the inventory** by `2 (1T + 1V)` for each of
these groups. -/
theorem sum_newHead (H : LeafFamily m head centre 𝔅R IR) (ht : 11 + 4 * t ≤ m) (u v : ℕ) :
    ∑ s ∈ middleStarts 6 m, ec (newHead head t s) u v +
      2 * ((groupDeleted t).map fun x => (1, x)).count (min u v, max u v) =
        ∑ s ∈ middleStarts 6 m, ec (head s) u v := by
  let P : Start ℕ → Prop := fun s => s.2 = false ∧ 12 ≤ s.1 ∧ s.1 < 12 + 4 * t
  have hP : ∀ f : ℕ → ℕ, ∑ s ∈ middleStarts 6 m, (if P s then f s.1 else 0) =
      ∑ j ∈ Finset.Ico 12 (12 + 4 * t), f j := by
    intro f
    rw [← Finset.sum_filter]
    have : (middleStarts 6 m).filter P = (Finset.Ico 12 (12 + 4 * t)).image fun j => (j, false) := by
      ext ⟨j, ε⟩
      rw [Finset.mem_filter, mem_middleStarts, Finset.mem_image]
      constructor
      · rintro ⟨-, h1, h2⟩
        exact ⟨j, Finset.mem_Ico.2 h2, Prod.ext rfl h1.symm⟩
      · rintro ⟨i, hi, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        have := Finset.mem_Ico.1 hi
        exact ⟨⟨by dsimp only; omega, Or.inr ⟨rfl, by dsimp only; omega⟩⟩, rfl, this⟩
    rw [this, Finset.sum_image fun a _ b _ e => (Prod.mk.inj e).1]
  have hterm : ∀ s ∈ middleStarts 6 m, ec (newHead head t s) u v +
      (if P s then ec (oldPre s.1) u v else 0) =
        ec (head s) u v + if P s then ec (newPre s.1) u v else 0 := by
    intro s _
    by_cases h : P s
    · rw [newHead, ite_eq_left h, ite_eq_left h, ite_eq_left h]
      obtain ⟨j, ε⟩ := s
      obtain ⟨h1, h2, h3⟩ := h
      obtain rfl : ε = false := h1
      dsimp only at h2 h3 ⊢
      exact ec_replace h2 (H.prefixes j h2 (by omega))
    · rw [newHead, ite_eq_right h, ite_eq_right h, ite_eq_right h]
  have h1 := Finset.sum_congr rfl hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hP fun j => ec (oldPre j) u v,
    hP fun j => ec (newPre j) u v, sum_prefixes u v t] at h1
  omega

theorem isHead_newHead (H : LeafFamily m head centre 𝔅R IR) (ht : 11 + 4 * t ≤ m) {s : Start ℕ}
    (hs : s ∈ middleStarts 6 m) : IsHead s (centre s) (newHead head t s) := by
  by_cases h : s.2 = false ∧ 12 ≤ s.1 ∧ s.1 < 12 + 4 * t
  · rw [newHead, ite_eq_left h]
    obtain ⟨j, ε⟩ := s
    obtain ⟨h1, h2, h3⟩ := h
    obtain rfl : ε = false := h1
    dsimp only at h2 h3 ⊢
    exact (H.isHead _ hs).replace h2 (H.prefixes j h2 (by omega))
      fun h4 => H.free j (by omega) (by omega) h4
  · rw [newHead, ite_eq_right h]
    exact H.isHead s hs

/-- The facts that are contained in `leftCheck_leftBoundary`. -/
theorem left_facts (hδ : δ < 8) : (∀ b ∈ leftBoundary δ, b.ok = true) ∧
    ((leftBoundary δ).flatMap Blk.st).Perm ((List.range' 0 12).map fun i => (i, false)) ∧
    (∀ u v, leftInv δ u v + 2 * ((leftDeleted δ).map fun x => (1, x)).count (min u v, max u v) =
      leftInv 0 u v) ∧
    ((leftBoundary δ).flatMap fun b => lasts b.hd).Perm
      ([0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 6].map some) ∧
    ∀ x ∈ [0, 1, 2, 3, 4, 6], x ∈ linkRound (leftBoundary δ) (linkRound (leftBoundary δ)
      (linkRound (leftBoundary δ) [0])) := by
  have h := leftCheck_leftBoundary δ hδ
  simp only [leftCheck, Bool.and_eq_true, List.isPerm_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨List.all_eq_true.1 h1, h2, fun u v => ?_, h4, fun x hx =>
    List.contains_iff_mem.1 (List.all_eq_true.1 h5 x hx)⟩
  have := h3.count_eq (min u v, max u v)
  rw [List.count_append, List.map_append, List.count_append] at this
  unfold leftInv blocksInv
  omega

theorem count_leftTargets (v : ℕ) :
    ([0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 6].map some).count (some v) =
      if v ≤ 4 then 2 else if v ≤ 6 then 1 else 0 := by
  by_cases h : v ≤ 6
  · have : ∀ v ≤ 6, ([0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 6].map some).count (some v) =
        if v ≤ 4 then 2 else if v ≤ 6 then 1 else 0 := by decide
    exact this v h
  · rw [ite_eq_right (by omega), ite_eq_right h, List.count_eq_zero]
    simp only [List.map_cons, List.map_nil, List.mem_cons, Option.some.injEq, List.not_mem_nil,
      or_false]
    omega

/-- **The systems on `Λ_m` without the edges `1x`, `x ∈ X`** (first part of the proof of Proposition
`double:high`): the left boundary is replaced by `𝓑₁₂^δ` and the heads in the first `t` complete
groups are replaced according to Lemma `double:groups`. -/
theorem flexible_high (hm : 12 ≤ m) (H : LeafFamily m head centre 𝔅R IR) (hδ : δ < 8)
    (ht : 11 + 4 * t ≤ m) : ∃ 𝔖 : Set (Start ℕ → List ℕ),
      FlexibleSet (lamGraph m (leftDeleted δ ++ groupDeleted t)) 𝔖 ∧
        ∀ σ ∈ 𝔖, ∀ s ∈ middleStarts 6 m, ∃ q, q.length = 2 ∧ σ s = newHead head t s ++ q := by
  classical
  obtain ⟨L1, L2, L3, L4, L5⟩ := left_facts hδ
  set Y := leftDeleted δ ++ groupDeleted t with hY
  have hL : LeftSide 6 (leftBoundary δ) := by
    refine ⟨L1, L2, fun v => ?_, fun x hx => L5 x ?_⟩
    · rw [L4.count_eq, count_leftTargets]
      exact if_congr (by omega) rfl rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hM : MiddlePart 6 m (newHead head t) centre 𝔅R IR :=
    ⟨H.centre_mem, H.centre_two, fun s hs => isHead_newHead H ht hs, H.right, H.right_conn⟩
  -- the inventories
  have hsum : ∀ u v, blocksInv (leftBoundary δ) u v + middleInv 6 m (newHead head t) IR u v +
      2 * (Y.map fun x => (1, x)).count (min u v, max u v) =
        leftInv 0 u v + middleInv 6 m head IR u v := by
    intro u v
    rw [hY, List.map_append, List.count_append]
    have h1 := L3 u v
    have h2 := sum_newHead H ht u v
    unfold middleInv
    change leftInv δ u v + _ + _ = _
    omega
  have hYn : (Y.map fun x => ((1 : ℕ), x)).Nodup := by
    refine List.Nodup.map (fun a b e => (Prod.mk.inj e).2) ?_
    obtain ⟨-, h1, h2⟩ := leftDeleted_facts δ hδ
    refine List.nodup_append.2 ⟨h1, nodup_groupDeleted t, fun a ha b hb e => ?_⟩
    have := h2 a ha
    have := mem_groupDeleted hb
    omega
  have hadj : ∀ u v, (lamGraph m Y).graph.Adj u v ↔ (lamGraph m []).graph.Adj u v ∧
      (min u v, max u v) ∉ Y.map fun x => ((1 : ℕ), x) := by
    intro u v
    change (u ≠ v ∧ (0 ≤ u ∧ u < 0 + (m + 1)) ∧ (0 ≤ v ∧ v < 0 + (m + 1)) ∧
      lam Y (min u v) (max u v) = true) ↔ (u ≠ v ∧ (0 ≤ u ∧ u < 0 + (m + 1)) ∧
        (0 ≤ v ∧ v < 0 + (m + 1)) ∧ lam [] (min u v) (max u v) = true) ∧ _
    have h1 : lam Y (min u v) (max u v) = true ↔ lam [] (min u v) (max u v) = true ∧
        (min u v, max u v) ∉ Y.map fun x => ((1 : ℕ), x) := by
      have h2 : (min u v, max u v) ∈ (Y.map fun x => ((1 : ℕ), x)) ↔
          min u v = 1 ∧ max u v ∈ Y := by
        rw [List.mem_map]
        constructor
        · rintro ⟨a, ha, e⟩
          obtain ⟨e1, e2⟩ := Prod.mk.inj e
          exact ⟨e1.symm, e2 ▸ ha⟩
        · rintro ⟨e1, e2⟩
          exact ⟨_, e2, by rw [e1]⟩
      rw [h2]
      by_cases h3 : min u v = 0
      · simp [lam, h3]
      · have h4 : (min u v == 0) = false := beq_false_of_ne h3
        simp only [lam, h4, Bool.cond_false, List.contains_eq_mem, List.not_mem_nil,
          decide_false, Bool.and_false, Bool.not_false, true_and, Bool.not_eq_true',
          Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_and_or]
    rw [h1]
    tauto
  refine Exists.elim (flexible_assembly (D := lamGraph m Y) (Or.inr rfl) (by omega)
    (fun u => mem_lamGraph) (fun _ => rfl) hL hM (fun u v h => ?_) fun u v h => ?_) ?_
  rotate_left 2
  · rintro 𝔖 ⟨h1, h2⟩
    refine ⟨𝔖, h1, fun σ hσ s hs => ?_⟩
    rcases (h2 σ hσ).2 s hs with e | e
    · exact ⟨_, rfl, e⟩
    · exact ⟨_, rfl, e⟩
  · obtain ⟨h1, h2⟩ := (hadj u v).1 h
    have h3 := hsum u v
    rw [H.inv_adj u v h1, List.count_eq_zero_of_not_mem h2] at h3
    omega
  · have h3 := hsum u v
    by_cases h1 : (lamGraph m []).graph.Adj u v
    · have h2 : (min u v, max u v) ∈ Y.map fun x => ((1 : ℕ), x) := by
        by_contra h2
        exact h ((hadj u v).2 ⟨h1, h2⟩)
      rw [H.inv_adj u v h1, List.count_eq_one_of_mem hYn h2] at h3
      omega
    · rw [H.inv_not u v h1] at h3
      omega

/-- **Proposition `double:high`**: for `m ≥ 12` and `m - 8 - 2g ≤ d ≤ m - 1` with
`g = ⌊(m - 11) / 4⌋` the pair `(m, d)` is settled by systems on `Λ_m` with the properties of
`LeafFamily`. -/
theorem doubleCase_high {d : ℕ} (hm : 12 ≤ m) (hd : m ≤ d + 8 + 2 * ((m - 11) / 4))
    (hd' : d + 1 ≤ m) (H : LeafFamily m head centre 𝔅R IR) : DoubleCase m d := by
  obtain ⟨t, δ, ht, hδ, hq⟩ : ∃ t δ, t ≤ (m - 11) / 4 ∧ δ < 8 ∧ δ + 2 * t + d + 1 = m := by
    by_cases h : (m - 1 - d) / 2 ≤ (m - 11) / 4
    · exact ⟨(m - 1 - d) / 2, (m - 1 - d) % 2, h, by omega, by omega⟩
    · exact ⟨(m - 11) / 4, m - 1 - d - 2 * ((m - 11) / 4), le_rfl, by omega, by omega⟩
  have ht' : 11 + 4 * t ≤ m := by omega
  obtain ⟨𝔖, h𝔖, hw⟩ := flexible_high hm H hδ ht'
  obtain ⟨h1, h2, h3⟩ := leftDeleted_facts δ hδ
  have m0 : ((0, true) : Start ℕ) ∈ middleStarts 6 m :=
    mem_middleStarts.2 ⟨Nat.zero_le _, Or.inl ⟨rfl, by dsimp only; omega⟩⟩
  have m1 : ((1, true) : Start ℕ) ∈ middleStarts 6 m :=
    mem_middleStarts.2 ⟨by dsimp only; omega, Or.inl ⟨rfl, by dsimp only; omega⟩⟩
  have hlen : ∀ σ ∈ 𝔖, ∀ s ∈ middleStarts 6 m, 3 ≤ (σ s).length := by
    intro σ hσ s hs
    obtain ⟨q, hq, e⟩ := hw σ hσ s hs
    have h4 := (isHead_newHead H ht' hs).head
    have h5 : 1 ≤ (newHead head t s).length := by
      rw [List.eq_cons_of_mem_head? h4]; simp
    rw [e, List.length_append, hq]
    omega
  refine doubleCase_of_leaf _ (by omega) h𝔖 (fun σ hσ => (hlen σ hσ _ m1).trans' (by omega))
    (fun σ hσ => ⟨hlen σ hσ _ m0, ?_⟩) (fun y hy => ?_) ?_ ?_ (fun h => by omega)
  · obtain ⟨q, -, e⟩ := hw σ hσ _ m0
    rw [e, newHead, ite_eq_right (by simp)]
    exact List.mem_append_left _ H.zero
  · rcases List.mem_append.1 hy with h | h
    · have := h3 y h; omega
    · have := mem_groupDeleted h; omega
  · refine List.nodup_append.2 ⟨h2, nodup_groupDeleted t, fun a ha b hb e => ?_⟩
    have := h3 a ha
    have := mem_groupDeleted hb
    omega
  · rw [List.length_append, h1, length_groupDeleted]
    omega

end Eppdc.Double
