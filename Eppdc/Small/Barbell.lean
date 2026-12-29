module

public import Eppdc.Small.Double

/-!
# Two triangles joined by a bridge

The first assertion of Proposition `finite:barbell`, with systems found by
`Eppdc/Compute/gen/certs.cpp` and checked by the kernel.
-/

@[expose] public section

namespace Eppdc.Small

open Eppdc SimpleGraph Compute

theorem isMask_barbellSix : IsMask barbellSix 0x30f1 := by
  unfold IsMask barbellSix
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- Systems on `barbellSix`. -/
def barbellCerts : List (ℕ × ℕ) := [
  (0x382818205800504048081030, 0x3ef1ef7b88dfa72a799f7eaebaa79),
  (0x084850002820383010185840, 0x3ef4a9bde55f3b9e67df5d7ce2a79),
  (0x280008103038581820404850, 0x3ee6a8f7bd1be79f47df7a2ebd479),
  (0x283818305040580848002010, 0x3ef1ef7a37cea7d1f7eae577a2a79),
  (0x384850085820183028004010, 0x3ef4a8f7bd5fa773ccfbf172baa79),
  (0x380008205828304010184850, 0x3ee6a8f7bdc46fd3cf33efaebd479),
  (0x082018102800385048405830, 0x3eee6f7a37ce54f33efd5d7ce2a79),
  (0x184850002820383058081040, 0x3ef4a9bde55f3b9e67dfce2ebaa79),
  (0x284018503038580848002010, 0x3eea3def46f9e7d1f7eae577a2a79),
  (0x380008105828301820404850, 0x3ee6a8f7bd1bf4f3ccfbee2ebd479),
  (0x284850003038580810182040, 0x3ef4a8f7bcabe79f47df5d77a2a79),
  (0x382818205808504048003010, 0x3ef1ef7b88dfa753ccfbf572baa79),
  (0x180008102820383058404850, 0x3ee6a9bde8df3b9e67dfce2ebd479),
  (0x284850003038581820081040, 0x3ef4a8f7bcabe79f47df7a2ebaa79),
  (0x082018302840385048005810, 0x3eee6f7a37cea799f7eae57ce2a79),
  (0x384850005820083010182840, 0x3ef4a8f7bcabf4ee799f7d75e2a79),
  (0x380008105820183028404850, 0x3ee6a8f7bd1bf4ee799f7e2ebd479),
  (0x184850082820383058004010, 0x3ef54def46f9dcf33efe7172baa79),
  (0x384850005828300810182040, 0x3ef4a8f7bcabf4f3ccfbebaee2a79),
  (0x080018102820383048405850, 0x3ee6a9bde8df3b9e67dfabaf9c479),
  (0x380818285820403048005010, 0x3eea3def88dfa773ccfbf572baa79),
  (0x384850005828301820081040, 0x3ef4a8f7bcabf4f3ccfbee2ebaa79),
  (0x380008285820403010184850, 0x3ee6a8f7be237e9dcf33efaebd479),
  (0x284850083038581820004010, 0x3ef547bde8df3cfa3efbd172baa79),
  (0x084018502820383048005810, 0x3eea6f7a37cee799f7eae57ce2a79)]

/-- **Proposition `finite:barbell`**, first assertion: the order `a < c < e < d < b < f` of two
triangles joined by a bridge is flexible. -/
theorem barbell : BarbellStatement :=
  (checkFlexible_fin (k := 3) (by norm_num) isMask_barbellSix (L := barbellCerts)
    (by decide +kernel)).isFlexible

end Eppdc.Small
