module

public import Eppdc.Root
public import Eppdc.TwoConn
public import Eppdc.BigBridge
public import Eppdc.Cuts
public import Eppdc.Sweep
public import Eppdc.Small
public import Eppdc.Long
public import Eppdc.Short
public import Eppdc.Large
public import Eppdc.Leaf
public import Eppdc.SmallCut
public import Eppdc.DenseGlue
public import Eppdc.Relay

/-!
# Assembly of the Rooted order theorem

The cases of the induction in the form used by `root_of_steps`.
-/

@[expose] public section

namespace Eppdc

universe u

/-- Proposition `ind:twoconn` in the form used by `root_of_steps`. -/
theorem twoConnStep (hseven : SevenStatement) (hpaw : PawRelaxedStatement)
    (hdense : DenseTwoStatement.{u}) : TwoConnStepStatement.{u} :=
  fun _ _ G W x hG h7 h2 hx ih => TwoConn.twoConn hseven hpaw hdense G W x hG h7 h2 hx ih

/-- Lemma `cuts:leaf-order`. -/
theorem leafOrderStatement : LeafOrderStatement.{u} := Cuts.leafOrder

/-- Lemma `cuts:glue`. -/
theorem cutGlueStatement : CutGlueStatement.{u} := Cuts.cutGlue BigBridge.twoPartStar

/-- Lemma `cuts:sweep`. -/
theorem sweepStatement : SweepStatement.{u} := Sweep.sweep Small.four

/-- Lemma `ind:bridge` for at least seven vertices. -/
theorem bridgeStep : BridgeStepStatement.{u} := BigBridge.bridgeStep Small.triangleLeaf

/-- Lemma `cutsb:append-J`. -/
theorem cutAppendStatement : CutAppendStatement.{u} := Long.cutAppend leafOrderStatement

/-- Lemma `cutsb:prefix`. -/
theorem cutPrefixStatement : CutPrefixStatement.{u} :=
  Long.cutPrefix leafOrderStatement Small.triangleLeaf

/-- Proposition `prop:dense` (i): at most eleven vertices by the second appendix, at least eleven
by the first. -/
theorem denseOneStatement : DenseOneStatement.{u} := by
  intro V _ G W x z h5 hx hz hxz hn hadj
  by_cases h : W.card ≤ 10
  · exact Short.denseOne_short G W x z h5 h hx hz hxz hn hadj
  · exact Large.denseOne_large G W x z (by omega) hx hz hxz hn hadj

open Classical in
/-- Proposition `prop:dense` (ii), first and third assertion: the ranges of the two appendices
together cover all cases. -/
theorem denseTwoStatement : DenseTwoStatement.{u} := by
  intro V _ G K u hu h4 hnbr hnon hmiss hmatch
  by_cases h : K.card ≤ 9 ∨ (K.card = 10 ∧ (K.filter fun a => G.Adj u a).card ≤ 3) ∨
      (K.card = 11 ∧ (K.filter fun a => G.Adj u a).card ≤ 4)
  · exact Short.denseTwo_short G K u hu h4 h hnbr hnon hmiss hmatch
  · exact Large.denseTwo_large G K u hu (by omega) hnbr hnon
      (fun a ha b hb hab hn => (hmiss a ha b hb hab hn).2) hmatch

/-- Proposition `ind:twoconn` for at least seven vertices. -/
theorem twoConnStepStatement : TwoConnStepStatement.{u} :=
  twoConnStep Small.seven Small.pawRelaxed denseTwoStatement

/-- Proposition `prop:dense` (iii). -/
theorem denseThreeStatement : DenseThreeStatement.{u} := DenseGlue.denseThree

/-- Proposition `ind:leaf` for at least seven vertices. -/
theorem leafStep : LeafStepStatement.{u} := Leaf.leafStep denseThreeStatement Small.fourFull

/-- Proposition `cutsb:edge` for at least seven vertices. -/
theorem cutEdgeStatement : CutEdgeStatement.{u} :=
  Leaf.cutEdge denseThreeStatement Small.fourFull Small.threeTriangles

/-- Proposition `cutsb:long`. -/
theorem cutLongStatement : CutLongStatement.{u} :=
  Long.cutLong leafOrderStatement cutGlueStatement sweepStatement denseOneStatement
    Short.denseTwoGreatest denseThreeStatement Small.four Small.triangleLeaf Small.barbell

/-- The case of a cut vertex (Sections 10 to 12) from Proposition `cuts:disconnected`. -/
theorem cutStep_of_disconnected (hdisc : CutDisconnectedStatement.{u}) : CutStepStatement.{u} :=
  SmallCut.cutStep hdisc cutEdgeStatement cutLongStatement cutAppendStatement cutPrefixStatement
    leafOrderStatement cutGlueStatement sweepStatement denseThreeStatement Short.denseTwoGreatest
    Small.diamondDouble Small.chain

/-- Proposition `cuts:disconnected`. -/
theorem cutDisconnectedStatement : CutDisconnectedStatement.{u} :=
  Relay.cutDisconnected cutGlueStatement sweepStatement denseThreeStatement Small.fourFull
    Small.triangleLeaf BigBridge.twoPartStar

/-- The case of a cut vertex (Sections 10 to 12) for at least seven vertices. -/
theorem cutStep : CutStepStatement.{u} := cutStep_of_disconnected cutDisconnectedStatement

/-- **The Rooted order theorem** (`th:root`): a connected graph with at least five vertices has,
for every eligible vertex `x`, a flexible order whose smallest vertex is `x`. -/
theorem root : RootStatement.{u} :=
  root_of_steps Small.rootAtFive Small.rootAtSix twoConnStepStatement bridgeStep leafStep cutStep

end Eppdc
