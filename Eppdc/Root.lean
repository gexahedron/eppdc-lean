module

public import Eppdc.StepStatements
public import Eppdc.Main.FromRoot

/-!
# The Rooted order theorem from the cases of the induction

`root_of_steps` is the induction of Section 8 of the paper: the Rooted order theorem `th:root`
follows from its instances for five and six vertices and from the four cases of Lemma `ind:cases`
for graphs with at least seven vertices.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

/-- The Rooted order theorem for graphs with exactly `k` vertices. -/
def RootAt (k : ℕ) : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x : V),
    (G.induce (W : Set V)).Connected → W.card = k → Eligible G W x → HasFlexibleOrderFrom G W x

/-- Proposition `ind:twoconn` for `n ≥ 7`: the graph induced on `W` has no cut vertex. -/
def TwoConnStepStatement : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x : V),
    (G.induce (W : Set V)).Connected → 7 ≤ W.card →
    (∀ v ∈ W, (G.induce {w | w ∈ W ∧ w ≠ v}).Connected) → Eligible G W x →
    RootBelow.{u} W.card → HasFlexibleOrderFrom G W x

/-- A vertex of a connected induced graph with at least two vertices has a neighbour. -/
theorem exists_adj_of_connected {V : Type u} (G : SimpleGraph V) (W : Finset V) (x : V)
    (hG : (G.induce (W : Set V)).Connected) (hx : x ∈ W) (h2 : 2 ≤ W.card) :
    ∃ c ∈ W, G.Adj x c := by
  classical
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ W, y ≠ x := by
    by_contra h
    push Not at h
    have : W ⊆ {x} := fun y hy => Finset.mem_singleton.2 (h y hy)
    have := Finset.card_le_card this
    simp at this
    omega
  have : Nontrivial (↥(W : Set V)) :=
    ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hyx (congrArg Subtype.val h).symm⟩
  obtain ⟨c, hc⟩ := hG.preconnected.exists_adj_of_nontrivial (⟨x, hx⟩ : ↥(W : Set V))
  exact ⟨c.1, c.2, hc⟩

/-- **The induction of the Rooted order theorem** (`th:root`, Sections 8 to 13): the theorem
follows from the cases of five and six vertices and from the four cases of Lemma `ind:cases` for
at least seven vertices. -/
theorem root_of_steps (h5 : RootAt.{u} 5) (h6 : RootAt.{u} 6) (htwo : TwoConnStepStatement.{u})
    (hbridge : BridgeStepStatement.{u}) (hleaf : LeafStepStatement.{u})
    (hcut : CutStepStatement.{u}) : RootStatement.{u} := by
  have key : ∀ n : ℕ, RootBelow.{u} n := by
    intro n
    induction n with
    | zero =>
      intro V _ G W x _ _ h
      omega
    | succ n ih =>
      intro V _ G W x hG h5' hlt hx
      by_cases hn : W.card < n
      · exact ih V G W x hG h5' hn hx
      have hWn : W.card = n := by omega
      have ihW : RootBelow.{u} W.card := hWn ▸ ih
      by_cases h5e : W.card = 5
      · exact h5 V G W x hG h5e hx
      by_cases h6e : W.card = 6
      · exact h6 V G W x hG h6e hx
      have h7 : 7 ≤ W.card := by omega
      by_cases hcv : ∃ v, IsCutVertexOn G W v
      · by_cases hb : HasBigBridge G W
        · exact hbridge V G W x hG h7 hx hb ihW
        by_cases hdeg : ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj x a ∧ G.Adj x b
        · exact hcut V G W x hG h7 hx hb hdeg hcv ihW
        obtain ⟨c, hc, hxc⟩ := exists_adj_of_connected G W x hG hx.1 (by omega)
        refine hleaf V G W x hG h7 hx hb ⟨c, hc, hxc, fun w hw hxw => ?_⟩ ihW
        by_contra hne
        exact hdeg ⟨w, hw, c, hc, hne, hxw, hxc⟩
      · refine htwo V G W x hG h7 (fun v hv => ?_) hx ihW
        by_contra h
        exact hcv ⟨v, hv, h⟩
  intro V _ G W x hG h5' hx
  exact key (W.card + 1) V G W x hG h5' (Nat.lt_succ_self _) hx

end Eppdc
