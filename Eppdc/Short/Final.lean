module

public import Eppdc.Short.CasesA
public import Eppdc.Short.CasesB
public import Eppdc.Short.CasesC
public import Eppdc.Short.FourTwo
public import Eppdc.Short.SixLow
public import Eppdc.Short.SixTwo
public import Eppdc.DenseStatements
public import Mathlib.Tactic.IntervalCases

/-!
# Short clique orders: Propositions `A2:near` and `A2:partial`

* `good_short`: the table `A2:coverage`.
* `flexible_short`: `A2:partial` with a prescribed greatest vertex.
* `denseOne_short`, `denseTwo_short`, `denseTwoGreatest`: the restrictions of the trusted statements.
-/

@[expose] public section

namespace Eppdc.Short

universe u

/-- **The cases of `A2:coverage`**: `m = |K|`, `d = |N|`, `e = |E₀|`. -/
theorem good_short {m d e : ℕ} (h4 : 4 ≤ m)
    (hr : m ≤ 9 ∨ (m = 10 ∧ d ≤ 3) ∨ (m = 11 ∧ d ≤ 4)) (hd : 1 ≤ d) (hdm : d < m)
    (he : 2 * e ≤ d) (he6 : e ≠ 0 → 6 ≤ m) : Good m d e := by
  have hm : m ≤ 11 := by omega
  interval_cases m
  · have hd' : d ≤ 3 := by omega
    have he' : e ≤ 0 := by omega
    interval_cases d <;> interval_cases e <;> first
      | omega
      | exact case_4_1_0
      | exact case_4_2_0
      | exact case_4_3_0
  · have hd' : d ≤ 4 := by omega
    have he' : e ≤ 0 := by omega
    interval_cases d <;> interval_cases e <;> first
      | omega
      | exact case_5_1_0
      | exact case_5_2_0
      | exact case_5_3_0
      | exact case_5_4_0
  · have hd' : d ≤ 5 := by omega
    have he' : e ≤ 2 := by omega
    interval_cases d <;> interval_cases e <;> first
      | omega
      | exact case_6_1_0
      | exact case_6_2_0
      | exact case_6_2_1
      | exact case_6_3_0
      | exact case_6_3_1
      | exact case_6_4_0
      | exact case_6_4_1
      | exact case_6_4_2
      | exact case_6_5_0
      | exact case_6_5_1
      | exact case_6_5_2
  · have hd' : d ≤ 6 := by omega
    have he' : e ≤ 3 := by omega
    interval_cases d <;> interval_cases e <;> first
      | omega
      | exact case_7_1_0
      | exact case_7_2_0
      | exact case_7_2_1
      | exact case_7_3_0
      | exact case_7_3_1
      | exact case_7_4_0
      | exact case_7_4_1
      | exact case_7_4_2
      | exact case_7_5_0
      | exact case_7_5_1
      | exact case_7_5_2
      | exact case_7_6_0
      | exact case_7_6_1
      | exact case_7_6_2
      | exact case_7_6_3
  · have hd' : d ≤ 7 := by omega
    have he' : e ≤ 3 := by omega
    interval_cases d <;> interval_cases e <;> first
      | omega
      | exact case_8_1_0
      | exact case_8_2_0
      | exact case_8_2_1
      | exact case_8_3_0
      | exact case_8_3_1
      | exact case_8_4_0
      | exact case_8_4_1
      | exact case_8_4_2
      | exact case_8_5_0
      | exact case_8_5_1
      | exact case_8_5_2
      | exact case_8_6_0
      | exact case_8_6_1
      | exact case_8_6_2
      | exact case_8_6_3
      | exact case_8_7_0
      | exact case_8_7_1
      | exact case_8_7_2
      | exact case_8_7_3
  · have hd' : d ≤ 8 := by omega
    have he' : e ≤ 4 := by omega
    interval_cases d <;> interval_cases e <;> first
      | omega
      | exact case_9_1_0
      | exact case_9_2_0
      | exact case_9_2_1
      | exact case_9_3_0
      | exact case_9_3_1
      | exact case_9_4_0
      | exact case_9_4_1
      | exact case_9_4_2
      | exact case_9_5_0
      | exact case_9_5_1
      | exact case_9_5_2
      | exact case_9_6_0
      | exact case_9_6_1
      | exact case_9_6_2
      | exact case_9_6_3
      | exact case_9_7_0
      | exact case_9_7_1
      | exact case_9_7_2
      | exact case_9_7_3
      | exact case_9_8_0
      | exact case_9_8_1
      | exact case_9_8_2
      | exact case_9_8_3
      | exact case_9_8_4
  · have hd' : d ≤ 3 := by omega
    have he' : e ≤ 1 := by omega
    interval_cases d <;> interval_cases e <;> first
      | omega
      | exact case_10_1_0
      | exact case_10_2_0
      | exact case_10_2_1
      | exact case_10_3_0
      | exact case_10_3_1
  · have hd' : d ≤ 4 := by omega
    have he' : e ≤ 2 := by omega
    interval_cases d <;> interval_cases e <;> first
      | omega
      | exact case_11_1_0
      | exact case_11_2_0
      | exact case_11_2_1
      | exact case_11_3_0
      | exact case_11_3_1
      | exact case_11_4_0
      | exact case_11_4_1
      | exact case_11_4_2

variable {V : Type u} [DecidableEq V]

open Classical in
/-- `A2:partial` for a prescribed vertex `z` outside `N`: the graph has a flexible order with
smallest vertex `u` and greatest vertex `z`. -/
theorem flexible_short (G : SimpleGraph V) (K : Finset V) (u z : V) (hu : u ∉ K) (h4 : 4 ≤ K.card)
    (hrange : K.card ≤ 9 ∨ (K.card = 10 ∧ (K.filter fun a => G.Adj u a).card ≤ 3) ∨
      (K.card = 11 ∧ (K.filter fun a => G.Adj u a).card ≤ 4))
    (hnbr : ∃ a ∈ K, G.Adj u a) (hz : z ∈ K) (huz : ¬ G.Adj u z)
    (hmiss : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ G.Adj a b → 6 ≤ K.card ∧ G.Adj u a ∧ G.Adj u b)
    (hmatch : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a ≠ b → a ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → b = c) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r (insert u K : Finset V)), (∀ w ∈ insert u K, r u ≤ r w) ∧
      (∀ w ∈ insert u K, r w ≤ r z) ∧ IsFlexible (OGraph.induce G (insert u K) r hr) := by
  obtain ⟨e, l, h1, h2, h3, h5, h6, h7, h8, h9⟩ := exists_std (G := G) hu hz huz
    (fun a ha b hb hab hn => (hmiss a ha b hb hab hn).2) hmatch
  refine (good_short h4 hrange ?_ ?_ h1 ?_).flexible h3 h5 h6 h7 h8 h9
  · obtain ⟨a, ha, hua⟩ := hnbr
    exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hua⟩⟩
  · exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨z, hz, huz⟩)
  · intro he
    obtain ⟨a, ha, b, hb, hab, hn⟩ := h2 he
    exact (hmiss a ha b hb hab hn).1

/-- **Proposition `A2:near`**: `prop:dense` (i) for `4 ≤ m ≤ 9`, i.e. five to ten vertices. -/
theorem denseOne_short (G : SimpleGraph V) (W : Finset V) (x z : V)
    (hcard : 5 ≤ W.card) (hcard' : W.card ≤ 10) (hx : x ∈ W) (hz : z ∈ W) (hxz : x ≠ z)
    (hnadj : ¬ G.Adj x z)
    (hadj : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ¬ (a = x ∧ b = z) → ¬ (a = z ∧ b = x) → G.Adj a b) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r W), (∀ w ∈ W, r x ≤ r w) ∧ (∀ w ∈ W, r w ≤ r z) ∧
      IsFlexible (OGraph.induce G W r hr) := by
  classical
  obtain ⟨K, hK⟩ : ∃ K, K = W.erase x := ⟨_, rfl⟩
  have hW : insert x K = W := by rw [hK, Finset.insert_erase hx]
  have hxK : x ∉ K := by rw [hK]; exact Finset.notMem_erase _ _
  have hc : K.card + 1 = W.card := by rw [← hW, Finset.card_insert_of_notMem hxK]
  have hKW : ∀ a ∈ K, a ∈ W ∧ a ≠ x := fun a ha => by
    rw [hK, Finset.mem_erase] at ha; exact ⟨ha.2, ha.1⟩
  have hzK : z ∈ K := by rw [hK, Finset.mem_erase]; exact ⟨hxz.symm, hz⟩
  have hcl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b := fun a ha b hb hab =>
    hadj a (hKW a ha).1 b (hKW b hb).1 hab (fun h => (hKW a ha).2 h.1) fun h => (hKW b hb).2 h.2
  obtain ⟨a, ha, haz⟩ : ∃ a ∈ K, a ≠ z :=
    Finset.exists_mem_ne (by omega) z
  subst hW
  exact flexible_short G K x z hxK (by omega) (Or.inl (by omega))
    ⟨a, ha, hadj x hx a (hKW a ha).1 (hKW a ha).2.symm (fun h => haz h.2) fun h => hxz h.1⟩
    hzK hnadj (fun a ha b hb hab hn => absurd (hcl a ha b hb hab) hn)
    fun a ha b hb _ _ hab _ hn => absurd (hcl a ha b hb hab) hn

open Classical in
/-- **Proposition `A2:partial`**, first and third assertion of `prop:dense` (ii) in the ranges of the
second appendix. -/
theorem denseTwo_short (G : SimpleGraph V) (K : Finset V) (u : V)
    (hu : u ∉ K) (h4 : 4 ≤ K.card)
    (hrange : K.card ≤ 9 ∨ (K.card = 10 ∧ (K.filter fun a => G.Adj u a).card ≤ 3) ∨
      (K.card = 11 ∧ (K.filter fun a => G.Adj u a).card ≤ 4))
    (hnbr : ∃ a ∈ K, G.Adj u a) (hnon : ∃ b ∈ K, ¬ G.Adj u b)
    (hmiss : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ G.Adj a b → 6 ≤ K.card ∧ G.Adj u a ∧ G.Adj u b)
    (hmatch : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a ≠ b → a ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → b = c) :
    HasFlexibleOrderFrom G (insert u K) u := by
  obtain ⟨z, hz, huz⟩ := hnon
  obtain ⟨r, hr, h1, -, h3⟩ := flexible_short G K u z hu h4 hrange hnbr hz huz hmiss hmatch
  exact ⟨r, hr, h1, h3⟩

omit [DecidableEq V] in
/-- **Proposition `A2:partial` (i)**, second assertion of `prop:dense` (ii): for a clique with four or
five vertices, any non-neighbour of `u` can be prescribed as the greatest vertex. -/
theorem denseTwoGreatest : DenseTwoGreatestStatement.{u} := by
  intro V _ G K u z hu hK hcl hnbr hz huz
  exact flexible_short G K u z hu (by omega) (Or.inl (by omega)) hnbr hz huz
    (fun a ha b hb hab hn => absurd (hcl a ha b hb hab) hn)
    fun a ha b hb _ _ hab _ hn => absurd (hcl a ha b hb hab) hn

end Eppdc.Short
