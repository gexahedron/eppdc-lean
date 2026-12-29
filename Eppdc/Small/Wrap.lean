module

public import Eppdc.Compute
public import Eppdc.CutsStatements
public import Eppdc.Root

/-!
# The small statements that are proved in `Eppdc.Compute`

The graphs of the trusted statements have the same edge sets as those in `Eppdc.Compute`, and
`natOrder` and `natPort` are `Compute.finOGraph` and `Compute.finPort`.
-/

@[expose] public section

namespace Eppdc.Small

open Eppdc

universe u

/-- The three graphs with five vertices in the proof of `ind:Htwo` are flexible in the natural
order. -/
theorem seven : SevenStatement :=
  ⟨Compute.isFlexible_seven231, Compute.isFlexible_seven321, Compute.isFlexible_seven222⟩

/-- The last assertion of Lemma `lem:four`: the relaxed systems on the paw. -/
theorem pawRelaxed : PawRelaxedStatement := ⟨_, Compute.relaxedFlexibleSet_paw⟩

/-- Lemma `lem:four` for the square, the paw and the diamond. -/
theorem four : FourStatement :=
  ⟨Compute.flexibleUpTo_square, Compute.flexibleUpTo_paw, Compute.flexibleUpTo_diamond⟩

/-- Lemma `branch:triangle-leaf`. -/
theorem triangleLeaf : TriangleLeafStatement := Compute.flexibleUpTo_triangleLeaf

/-- The Rooted order theorem `th:root` for graphs with five vertices. -/
theorem rootAtFive : RootAt.{u} 5 := fun _ _ G W x hG hW hx =>
  Compute.root_card_five G W x hG hW hx

/-- The Rooted order theorem `th:root` for graphs with six vertices. -/
theorem rootAtSix : RootAt.{u} 6 := fun _ _ G W x hG hW hx =>
  Compute.root_card_six G W x hG hW hx

end Eppdc.Small
