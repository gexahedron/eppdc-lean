module

public import Eppdc.SmallCut.OrderTwo
public import Eppdc.SmallCut.Path

/-!
# The case of a cut vertex: Proposition `cutsb:summary` for `n ≥ 7`

* `orderThree`: Propositions `cutsb:K3` and `cutsb:P3`.
* `cutStep_of`: the assembly, where the cases `|J| = 2` and `|J| = 3` are hypotheses.
* `cutStep`: Proposition `cutsb:summary`.
-/

@[expose] public section

namespace Eppdc.SmallCut

open SimpleGraph Eppdc.TwoConn

universe u

/-- **Propositions `cutsb:K3` and `cutsb:P3`** for `n ≥ 7`: if `J = Y - x` is connected and has
three vertices, then there is a flexible order with smallest vertex `x`. -/
theorem orderThree (hedge : CutEdgeStatement.{u}) (happ : CutAppendStatement.{u})
    (hpre : CutPrefixStatement.{u}) (hleaf : LeafOrderStatement.{u}) (hglue : CutGlueStatement.{u})
    (hsweep : SweepStatement.{u}) (hdense : DenseThreeStatement.{u})
    (htwo : DenseTwoGreatestStatement.{u}) (hchain : ChainStatement) :
    ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x v : V) (Y : Finset V),
      CutSetup G W → 7 ≤ W.card → Eligible G W x →
      (∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj x a ∧ G.Adj x b) →
      IsCutVertexOn G W v → IsComponentAt G W v Y → x ∈ Y →
      (G.induce ((Y.erase x : Finset V) : Set V)).Connected → (Y.erase x).card = 3 →
      HasFlexibleOrderFrom G W x := by
  intro V _ G W x v Y S h7 hel hdeg hcut hY hx hJ hJ3
  obtain ⟨a, b, c, hJe, T⟩ := exists_three S h7 hel hdeg hcut hY hx hJ3
  have hJ' : Conn G {a, b, c} := hJe ▸ conn_iff.2 hJ
  -- every vertex of `J` has a neighbour in `J`
  have key : ∀ p ∈ ({a, b, c} : Finset V), ∀ q ∈ ({a, b, c} : Finset V), q ≠ p →
      ∃ s ∈ ({a, b, c} : Finset V), s ≠ p ∧ G.Adj p s := by
    intro p hp q hq hqp
    obtain ⟨s, -, t, ht, h1, h2, h3⟩ := hJ'.exists_adj (· = p) hp rfl hq hqp
    exact ⟨t, ht, h2, h1 ▸ h3⟩
  have ha : G.Adj a b ∨ G.Adj a c := by
    obtain ⟨s, hs, h1, h2⟩ := key a (by simp) b (by simp) T.ab.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact absurd rfl h1
    · exact Or.inl h2
    · exact Or.inr h2
  have hb : G.Adj a b ∨ G.Adj b c := by
    obtain ⟨s, hs, h1, h2⟩ := key b (by simp) a (by simp) T.ab
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact Or.inl h2.symm
    · exact absurd rfl h1
    · exact Or.inr h2
  have hc : G.Adj a c ∨ G.Adj b c := by
    obtain ⟨s, hs, h1, h2⟩ := key c (by simp) a (by simp) T.ac
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact Or.inl h2.symm
    · exact Or.inr h2.symm
    · exact absurd rfl h1
  by_cases h1 : G.Adj a b
  · by_cases h2 : G.Adj b c
    · by_cases h3 : G.Adj a c
      · exact T.triangle hleaf hglue hdense htwo hchain h1 h3 h2
      · exact T.path hedge happ hpre hglue hsweep h1 h2 h3
    · exact T.swap.path hedge happ hpre hglue hsweep h1.symm (hc.resolve_right h2) h2
  · exact T.swap'.path hedge happ hpre hglue hsweep (ha.resolve_left h1)
      (hb.resolve_left h1).symm h1

/-- The body of the statements about `|J| = k` for `n ≥ 7`. -/
def OrderCase (k : ℕ) : Prop :=
  ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x v : V) (Y : Finset V),
    CutSetup G W → 7 ≤ W.card → Eligible G W x →
    (∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj x a ∧ G.Adj x b) →
    IsCutVertexOn G W v → IsComponentAt G W v Y → x ∈ Y →
    (G.induce ((Y.erase x : Finset V) : Set V)).Connected → (Y.erase x).card = k →
    HasFlexibleOrderFrom G W x

/-- The component of `x` in the graph without the cut vertex `v`. -/
theorem exists_component {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W : Finset V} {x v : V}
    (hx : x ∈ W) (hxv : x ≠ v) : ∃ Y, IsComponentAt G W v Y ∧ x ∈ Y := by
  obtain ⟨Y, hY, hxY⟩ := exists_comp_mem (G := G) (Finset.mem_erase.2 ⟨hxv, hx⟩)
  exact ⟨Y, ⟨hY.sub.trans (Finset.erase_subset _ _), fun h => Finset.notMem_erase v W (hY.sub h),
    conn_iff.1 hY.conn, fun d hd w hw hwv h => hY.closed d hd w (Finset.mem_erase.2 ⟨hwv, hw⟩) h⟩, hxY⟩

/-- The assembly of Proposition `cutsb:summary` for `n ≥ 7`. -/
theorem cutStep_of (hdisc : CutDisconnectedStatement.{u}) (hedge : CutEdgeStatement.{u})
    (hlong : CutLongStatement.{u}) (h2 : OrderCase.{u} 2) (h3 : OrderCase.{u} 3) :
    CutStepStatement.{u} := by
  intro V _ G W x hW h7 hel hbr hdeg ⟨v, hv⟩ ih
  have S : CutSetup G W := ⟨hW, ih, hbr⟩
  have hxv : x ≠ v := by
    rintro rfl
    exact hv.2 hel.2.1
  obtain ⟨Y, hY, hxY⟩ := exists_component (G := G) hel.1 hxv
  have hne : 1 ≤ (Y.erase x).card := by
    obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := hdeg
    have key : ∀ p ∈ W, G.Adj x p → p ≠ v → 1 ≤ (Y.erase x).card := fun p hp h hpv =>
      Finset.card_pos.2 ⟨p, Finset.mem_erase.2 ⟨h.ne', hY.2.2.2 x hxY p hp hpv h⟩⟩
    by_cases e : p = v
    · exact key q hq h2 fun e' => hpq (e.trans e'.symm)
    · exact key p hp h1 e
  by_cases hJ : (G.induce ((Y.erase x : Finset V) : Set V)).Connected
  swap
  · exact hdisc V G W x v Y S h7 hel hdeg hv hY hxY hJ
  obtain h | h | h | h : (Y.erase x).card = 1 ∨ (Y.erase x).card = 2 ∨ (Y.erase x).card = 3 ∨
      4 ≤ (Y.erase x).card := by omega
  · refine hedge V G W x v Y S h7 hel hdeg hv hY hxY ?_
    rw [← Finset.card_erase_add_one hxY, h]
  · exact h2 V G W x v Y S h7 hel hdeg hv hY hxY hJ h
  · exact h3 V G W x v Y S h7 hel hdeg hv hY hxY hJ h
  · exact hlong V G W x v Y S hel hdeg hv hY hxY hJ h

/-- **Proposition `cutsb:summary`** for `n ≥ 7`: the case of a cut vertex of the induction. -/
theorem cutStep (hdisc : CutDisconnectedStatement.{u}) (hedge : CutEdgeStatement.{u})
    (hlong : CutLongStatement.{u}) (happ : CutAppendStatement.{u}) (hpre : CutPrefixStatement.{u})
    (hleaf : LeafOrderStatement.{u}) (hglue : CutGlueStatement.{u}) (hsweep : SweepStatement.{u})
    (hdense : DenseThreeStatement.{u}) (htwo : DenseTwoGreatestStatement.{u})
    (hdiam : DiamondDoubleStatement) (hchain : ChainStatement) : CutStepStatement.{u} :=
  cutStep_of hdisc hedge hlong (orderTwo hglue hdense hdiam)
    (orderThree hedge happ hpre hleaf hglue hsweep hdense htwo hchain)

end Eppdc.SmallCut
