module

public import Eppdc.Double.Assembly
public import Eppdc.Double.Low
public import Eppdc.Double.Tables

/-!
# The restricted systems on the complete graph without one edge (Lemma `double:restrict`)

* `leftTen`: the restriction of the boundary `𝓑₁₀`.
* `NearParts`: the properties of the parts of the systems `𝔑_n` that are needed.
* `nearFamily_of_parts`: Lemma `double:restrict`.
-/

@[expose] public section

namespace Eppdc.Double

open Eppdc.Joining

/-- The restriction (`double:restricted`) of `𝓑₁₀` at the starts `7⁻, 8⁻, 9⁻` to the two
alternatives in which `L₉` ends at `4`. -/
def b10r : Blk :=
  ⟨[(7, false), (8, false), (9, false)],
   [[[7,1,6,0,4,3,2,5], [8,0,7,1,6,2,5,4,3], [9,0,8,1,5,3,6,2,7,4]],
    [[7,1,5,2,6,0,4,3], [8,0,7,1,6,2,3,4,5], [9,0,8,1,6,3,5,2,7,4]]],
   [3,5]⟩

/-- The blocks of the restricted left boundary. -/
def leftTen : List Blk := [outer, b10a, b10b, b10r]

theorem leftSide_leftTen : LeftSide 5 leftTen := by
  have h1 : leftTen.all Blk.ok = true := by decide +kernel
  have h2 : ((leftTen.flatMap Blk.st).isPerm ((List.range' 0 10).map fun i => (i, false))) = true := by
    decide +kernel
  have h3 : ((leftTen.flatMap fun b : Blk => lasts b.hd).isPerm
      ([0, 0, 1, 1, 2, 2, 3, 3, 4, 5].map some)) = true := by decide +kernel
  have h4 : ∀ x ∈ [0, 1, 2, 3, 5], x ∈ linkRound leftTen (linkRound leftTen
      (linkRound leftTen [0])) := by decide +kernel
  refine ⟨List.all_eq_true.1 h1, List.isPerm_iff.1 h2, fun v => ?_, fun x hx => h4 x ?_⟩
  · rw [(List.isPerm_iff.1 h3).count_eq]
    by_cases h : v ≤ 5
    · have : ∀ v ≤ 5, ([0, 0, 1, 1, 2, 2, 3, 3, 4, 5].map some).count (some v) =
          if v + 2 ≤ 5 then 2 else if v ≤ 5 then 1 else 0 := by decide
      exact this v h
    · rw [ite_eq_right (by omega), ite_eq_right h, List.count_eq_zero]
      simp only [List.map_cons, List.map_nil, List.mem_cons, Option.some.injEq, List.not_mem_nil,
        or_false]
      omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- **The properties of the parts of the systems `𝔑_n` that are needed for Lemma
`double:restrict`.**  The arms at `0⁻, …, 9⁻` belong to the left boundary `𝓑₁₀`; the inventory of
`𝓑₁₀` is that of its restriction, which is `blocksInv leftTen`.  The remaining data are the heads
`head (j, false)` for `10 ≤ j ≤ n` and `head (j, true)` for `0 ≤ j ≤ n - 10` with their centres, and
the right boundary `𝔅R` at `n⁺, …, (n - 9)⁺` with the inventory `IR`. -/
structure NearParts (n : ℕ) (head : Start ℕ → List ℕ) (centre : Start ℕ → ℕ)
    (𝔅R : Set (Start ℕ → List ℕ)) (IR : ℕ → ℕ → ℕ) : Prop extends
    MiddlePart 5 n head centre 𝔅R IR where
  inv_adj : ∀ u v, (nearGraph n).graph.Adj u v →
    blocksInv leftTen u v + middleInv 5 n head IR u v = 2
  inv_not : ∀ u v, ¬ (nearGraph n).graph.Adj u v →
    blocksInv leftTen u v + middleInv 5 n head IR u v = 0
  /-- `R₀` contains `n`, already in its head. -/
  zero : n ∈ head (0, true)
  /-- The beginnings of the heads `λ_T` and `λ_U`. -/
  large : ∀ j, 12 ≤ j → j < n → j % 4 ≤ 1 → [j, 0, j - 1] <+: head (j, false)
  /-- The beginning of the head `λ₁₁`. -/
  eleven : 11 < n → [11, 1, 9, 0, 10] <+: head (11, false)
  /-- The head `λ₁₀`. -/
  ten : 10 < n → head (10, false) = [10, 1, 8, 2, 9, 3, 7, 0, 5]
  ten_centre : 10 < n → centre (10, false) = 5

/-- **Lemma `double:restrict`**: the systems that arise from the parts of `𝔑_n` with the restricted
left boundary form a flexible set with the properties that are used in Proposition `double:low`. -/
theorem nearFamily_of_parts {n : ℕ} {head : Start ℕ → List ℕ} {centre : Start ℕ → ℕ}
    {𝔅R : Set (Start ℕ → List ℕ)} {IR : ℕ → ℕ → ℕ} (hn : 10 ≤ n)
    (H : NearParts n head centre 𝔅R IR) : ∃ 𝔖, NearFamily n 𝔖 := by
  obtain ⟨𝔖, h1, h2⟩ := flexible_assembly (D := nearGraph n) (Or.inl rfl) (by omega)
    (fun u => mem_nearGraph) (fun _ => rfl) leftSide_leftTen H.toMiddlePart H.inv_adj H.inv_not
  have hpre : ∀ σ ∈ 𝔖, ∀ s ∈ middleStarts 5 n, head s <+: σ s := by
    intro σ hσ s hs
    rcases (h2 σ hσ).2 s hs with e | e <;> exact ⟨_, e.symm⟩
  have hneg : ∀ j, 10 ≤ j → j ≤ n → ((j, false) : Start ℕ) ∈ middleStarts 5 n := fun j hj hj' =>
    mem_middleStarts.2 ⟨hj', Or.inr ⟨rfl, hj⟩⟩
  refine ⟨𝔖, h1, fun σ hσ => ?_, fun σ hσ => ?_, fun σ hσ j hj hj' hj4 => ?_, fun σ hσ h => ?_,
    fun σ hσ h => ?_, fun σ hσ _ => ?_⟩
  · exact (hpre σ hσ _ (mem_middleStarts.2 ⟨Nat.zero_le _, Or.inl ⟨rfl, by dsimp only; omega⟩⟩)).subset
      H.zero
  · have h := (h2 σ hσ).1 outer (by simp [leftTen])
    simp only [outer, List.map_cons, List.map_nil, List.mem_cons, List.cons.injEq, List.not_mem_nil,
      or_false, and_true] at h
    rcases h with ⟨-, -, e⟩ | ⟨-, e, -⟩
    · right; rw [e]; rfl
    · left; rw [e]; rfl
  · exact (H.large j hj hj' hj4).trans (hpre σ hσ _ (hneg j (by omega) (by omega)))
  · exact (H.eleven h).trans (hpre σ hσ _ (hneg 11 (by omega) (by omega)))
  · rcases (h2 σ hσ).2 _ (hneg 10 le_rfl (by omega)) with e | e <;>
      rw [H.ten h, H.ten_centre h] at e
    · exact Or.inl e
    · exact Or.inr e
  · have h := (h2 σ hσ).1 b10r (by simp [leftTen])
    simp only [b10r, List.map_cons, List.map_nil, List.mem_cons, List.cons.injEq, List.not_mem_nil,
      or_false, and_true] at h
    rcases h with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] <;> rfl

end Eppdc.Double
