module

public import Eppdc.DenseGlue.Near
public import Eppdc.DenseGlue.Leaf

/-!
# `prop:dense` (iii) without hypotheses
-/

@[expose] public section

namespace Eppdc.DenseGlue

universe u

/-- **`prop:dense` (iii)**: the third appendix applied to the systems `𝔑_n` and `𝔏_m` of the first
appendix. -/
theorem denseThree : DenseThreeStatement.{u} :=
  Double.denseThreeStatement_of_families nearParts leafFamily

end Eppdc.DenseGlue
