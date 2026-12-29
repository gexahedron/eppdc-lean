module

public import Eppdc.Double.High
public import Eppdc.Double.Restrict
public import Eppdc.Double.SmallLow

/-!
# Assembly of `prop:dense` (iii)

* `doubleCase_small`: all pairs `(m, d)` with `4 ≤ m ≤ 11`, without any hypothesis.
* `denseThree_small`: `prop:dense` (iii) for cliques with at most ten vertices, without any
  hypothesis.
* `denseThreeStatement_of_families`: `DenseThreeStatement` from the two families of systems of the
  first appendix.  This is a reduction: its two hypotheses are to be proved elsewhere.
-/

@[expose] public section

namespace Eppdc.Double

open Eppdc.Joining

universe u

/-- **The pairs `(m, d)` with `4 ≤ m ≤ 11` and `2 ≤ d ≤ m - 1`** (Lemmas `double:direct`,
`double:shortlow`, `double:full`, `double:shorthigh` and `double:special`). -/
theorem doubleCase_small {m d : ℕ} (hm : 4 ≤ m) (hm' : m ≤ 11) (hd : 2 ≤ d) (hd' : d + 1 ≤ m) :
    DoubleCase m d := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨
      m = 9 ∨ m = 10 ∨ m = 11 := by omega
  · obtain rfl | rfl :
        d = 2 ∨ d = 3 := by omega
    · exact case_4_2
    · exact case_4_3
  · obtain rfl | rfl | rfl :
        d = 2 ∨ d = 3 ∨ d = 4 := by omega
    · exact case_5_2
    · exact case_5_3
    · exact case_5_4
  · obtain rfl | rfl | rfl | rfl :
        d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    · exact case_6_2
    · exact case_6_3
    · exact case_6_4
    · exact case_6_5
  · obtain rfl | rfl | rfl | rfl | rfl :
        d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    · exact case_7_2
    · exact case_7_3
    · exact case_7_4
    · exact case_7_5
    · exact case_7_6
  · obtain rfl | rfl | rfl | rfl | rfl | rfl :
        d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    · exact case_8_2
    · exact case_8_3
    · exact case_8_4
    · exact case_8_5
    · exact case_8_6
    · exact case_8_7
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
    · exact case_9_2
    · exact case_9_3
    · exact case_9_4
    · exact case_9_5
    · exact case_9_6
    · exact case_9_7
    · exact case_9_8
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    · exact case_10_2
    · exact case_10_3
    · exact case_10_4
    · exact case_10_5
    · exact case_10_6
    · exact case_10_7
    · exact case_10_8
    · exact case_10_9
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
    · exact case_11_2
    · exact case_11_3
    · exact case_11_4
    · exact case_11_5
    · exact case_11_6
    · exact case_11_7
    · exact case_11_8
    · exact case_11_9
    · exact case_11_10

/-- **`prop:dense` (iii) for `3 ≤ |K| ≤ 10`**, unconditionally: the conclusion of
`DenseThreeStatement` for cliques with at most ten vertices. -/
theorem denseThree_small {V : Type u} [DecidableEq V] (G : SimpleGraph V) (K : Finset V) (v r : V)
    (hvK : v ∉ K) (hK3 : 3 ≤ K.card) (hK10 : K.card ≤ 10)
    (hK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) (hr : r ∈ K) (hvr : G.Adj v r)
    (h : ∃ a ∈ K, a ≠ r ∧ G.Adj v a) :
    ∃ (rk : V → ℤ) (hrk : Set.InjOn rk (insert v K : Finset V)) (𝔖 : Set (Start V → List V)),
      (∀ w ∈ K, rk v < rk w) ∧ (∀ w ∈ K, rk w ≤ rk r) ∧
      StrongDouble (OGraph.induce G (insert v K) rk hrk) v 𝔖 ∧
      (((∀ a ∈ K, G.Adj v a) ∨ K.card = 4) → ∀ σ ∈ 𝔖, r ∈ σ (v, true)) ∧
      ((K.card = 3 ∧ ∀ a ∈ K, G.Adj v a) →
        ∀ σ ∈ 𝔖, (σ (v, true)).take 2 = [v, r] ∧ (σ (v, false)).take 2 = [v, r]) := by
  classical
  obtain ⟨a, ha, har, hva⟩ := h
  refine denseThree_of_case G K v r hvK hK3 hK hr hvr
    (doubleCase_small (by omega) (by omega) ?_ ?_)
  · have : ({a, r} : Finset V) ⊆ K.filter (G.Adj v) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_filter.2 ⟨ha, hva⟩
      · rw [Finset.mem_singleton.1 hx]
        exact Finset.mem_filter.2 ⟨hr, hvr⟩
    rw [← Finset.card_pair har]
    exact Finset.card_le_card this
  · exact Nat.succ_le_succ (Finset.card_filter_le _ _)

/-- **Reduction of `prop:dense` (iii) to the first appendix.**  `H1` asks for the parts of
the systems `𝔑_n` on the complete graph without one edge that are used in Lemma `double:restrict`,
and `H2` asks for the parts of the systems `𝔏_m` on `Λ_m` that are used in Proposition
`double:high`.  Both hypotheses are
inputs from the first appendix and are not proved here. -/
theorem denseThreeStatement_of_families
    (H1 : ∀ n, 10 ≤ n → ∃ head centre 𝔅R IR, NearParts n head centre 𝔅R IR)
    (H2 : ∀ m, 12 ≤ m → ∃ head centre 𝔅R IR, LeafFamily m head centre 𝔅R IR) :
    DenseThreeStatement.{u} := by
  refine denseThreeStatement_of_cases fun m d hm hd hd' => ?_
  by_cases h : m ≤ 11
  · exact doubleCase_small hm h hd hd'
  by_cases h' : d + 9 + 2 * ((m - 11) / 4) ≤ m
  · obtain ⟨head, centre, 𝔅R, IR, H⟩ := H1 (m - 2) (by omega)
    exact doubleCase_low (by omega) hd h' (nearFamily_of_parts (by omega) H)
  · obtain ⟨head, centre, 𝔅R, IR, H⟩ := H2 m (by omega)
    exact doubleCase_high (by omega) (by omega) hd' H

end Eppdc.Double
