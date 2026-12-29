module

public import Eppdc.Small.Barbell
public import Eppdc.Small.Words

/-!
# Three triangles with a common vertex

`ThreeTrianglesStatement`, with systems found by `gen/words.cpp` and checked by the kernel.
-/

@[expose] public section

namespace Eppdc.Small

open Eppdc SimpleGraph Compute

theorem isMask_threeTrianglesSeven : IsMask threeTrianglesSeven 0x62a78 := by
  unfold IsMask threeTrianglesSeven
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- Systems on `threeTrianglesSeven`, each with its terminal matching. -/
def threeTrianglesCerts : List (ℕ × List (List ℕ)) := [
  (0x3800084028506810481820305860,
    [[0], [0,3,1,5], [1], [1,5,3,6,2], [2], [2,3,4], [3,1],
     [3,6], [4,0,3], [4], [5,3], [5], [6,2,3,4,0], [6]]),
  (0x0810282018384000585048606830,
    [[0], [0,4,3,6], [1], [1,3,4], [2], [2,6,3,5], [3,0],
     [3], [4,0,3], [4], [5,1,3,2], [5], [6,2,3,5,1], [6]]),
  (0x1858600038104820083068402850,
    [[0], [0,3], [1], [1,5,3,2,6], [2], [2,6,3], [3,2],
     [3,4], [4,0,3,1], [4], [5,1,3,4,0], [5], [6,3,5], [6]]),
  (0x1820384850005828306068081040,
    [[0], [0,4,3,1], [1], [1,5,3,2,6], [2], [2,6,3], [3],
     [3,5], [4,3,0], [4], [5,1,3,0,4], [5], [6,3,2], [6]]),
  (0x2848380060105818680830402050,
    [[0], [0,3,6,2], [1], [1,5,3], [2], [2,3,6], [3],
     [3,5], [4,0,3,1], [4], [5,1,3,4,0], [5], [6,2,3,4], [6]]),
  (0x3858602818206800504048081030,
    [[0], [0,4,3,1], [1], [1,5,3,4], [2], [2,6,3], [3,0],
     [3,6], [4,0,3,2], [4], [5,1,3], [5], [6,2,3,5], [6]]),
  (0x0800284850201810584038306860,
    [[0], [0,4,3,6], [1], [1,5,3], [2], [2,6,3,5], [3,1],
     [3], [4,0,3,2], [4], [5,1,3,4], [5], [6,2,3,0], [6]]),
  (0x2848081060384000681820505830,
    [[0], [0,4,3,1,5], [1], [1,5,3,6,2], [2], [2,3,6], [3,0],
     [3], [4,0,3], [4], [5,3,1], [5], [6,2,3,4], [6]]),
  (0x3810180028306840480858602050,
    [[0], [0,3,2], [1], [1,3,5], [2], [2,6,3,4], [3],
     [3,6], [4,0,3], [4], [5,1,3,4,0], [5], [6,2,3,5,1], [6]]),
  (0x2858604850003038681820081040,
    [[0], [0,4,3,1], [1], [1,5,3,6,2], [2], [2,3,6], [3],
     [3], [4,3,0], [4], [5,1,3,0,4], [5], [6,2,3,5], [6]]),
  (0x1808382028105800485068406030,
    [[0], [0,4,3], [1], [1,5,3,2,6], [2], [2,6,3,4], [3,0],
     [3,5], [4,0,3,1], [4], [5,1,3,2], [5], [6,3], [6]]),
  (0x3840280018606820583048081050,
    [[0], [0,3,5,1], [1], [1,3,4], [2], [2,6,3,5], [3,2],
     [3,6], [4,0,3], [4], [5,1,3,4,0], [5], [6,2,3], [6]]),
  (0x1848382860005810500868302040,
    [[0], [0,4,3,2], [1], [1,5,3,2,6], [2], [2,6,3], [3,1],
     [3,5], [4,3,0], [4], [5,1,3], [5], [6,3,0,4], [6]]),
  (0x0810182838204800504058606830,
    [[0], [0,4,3,2,6], [1], [1,3,5], [2], [2,6,3], [3,0],
     [3,4], [4,0,3,2], [4], [5,1,3], [5], [6,3,5,1], [6]]),
  (0x2800083038104850681820405860,
    [[0], [0,3,1,5], [1], [1,5,3,6,2], [2], [2,3,6], [3],
     [3,4], [4,0,3,1], [4], [5,3], [5], [6,2,3,4,0], [6]]),
  (0x1800283038204850584068081060,
    [[0], [0,4,3,1], [1], [1,5,3,2,6], [2], [2,6,3,5], [3],
     [3,4], [4,0,3,2], [4], [5,1,3], [5], [6,3,0], [6]]),
  (0x3848182860006820503058081040,
    [[0], [0,4,3,5,1], [1], [1,3,5], [2], [2,6,3], [3,2],
     [3,6], [4,3,0], [4], [5,1,3], [5], [6,2,3,0,4], [6]]),
  (0x0858600028101820483038406850,
    [[0], [0,3,2,6], [1], [1,5,3], [2], [2,6,3,4], [3,2],
     [3], [4,0,3,1], [4], [5,1,3,4,0], [5], [6,3,5], [6]]),
  (0x0800382018285810405048306860,
    [[0], [0,3,6], [1], [1,5,3,4], [2], [2,6,3], [3,1],
     [3,5], [4,0,3], [4], [5,1,3,2], [5], [6,2,3,4,0], [6]]),
  (0x3828084850106800601820405830,
    [[0], [0,4,3,1,5], [1], [1,5,3,2], [2], [2,6,3], [3,0],
     [3,6], [4,3,1], [4], [5,3,0,4], [5], [6,2,3], [6]]),
  (0x2810180038304840680858602050,
    [[0], [0,3,6,2], [1], [1,3,5], [2], [2,3,6], [3],
     [3,4], [4,0,3], [4], [5,1,3,4,0], [5], [6,2,3,5,1], [6]]),
  (0x1848082060002810385068305840,
    [[0], [0,4,3,5], [1], [1,5,3,2,6], [2], [2,6,3], [3,1],
     [3], [4,3,0], [4], [5,1,3,2], [5], [6,3,0,4], [6]]),
  (0x1800284850103038580868402060,
    [[0], [0,4,3,6,2], [1], [1,5,3,6], [2], [2,3,5], [3],
     [3], [4,3,1], [4], [5,1,3,0,4], [5], [6,2,3,0], [6]]),
  (0x3848182060006828305058081040,
    [[0], [0,4,3,5,1], [1], [1,3,5], [2], [2,6,3], [3],
     [3,6], [4,3,0], [4], [5,1,3,2], [5], [6,2,3,0,4], [6]]),
  (0x0810280018384020583048606850,
    [[0], [0,4,3,6], [1], [1,3,4], [2], [2,6,3,5], [3,2],
     [3], [4,0,3], [4], [5,1,3,0], [5], [6,2,3,5,1], [6]]),
  (0x1810282038084800585068604030,
    [[0], [0,4,3], [1], [1,3,6], [2], [2,6,3,5], [3,0],
     [3,4], [4,0,3], [4], [5,1,3,2], [5], [6,2,3,5,1], [6]]),
  (0x0800283818105020583048406860,
    [[0], [0,3,6], [1], [1,5,3,4], [2], [2,6,3,5], [3,2],
     [3], [4,0,3,1], [4], [5,1,3], [5], [6,2,3,4,0], [6]])]

-- Check the systems and the thirteen possible partners of port 0 separately.
-- Each kernel reduction then retains the intermediate terms for only one branch.
private theorem threeTrianglesCerts_systems :
    threeTrianglesCerts.all (sysWordsB 7 0x62a78) = true := by decide +kernel

private theorem threeTrianglesCerts_port8 :
    flexStep (flexB 3) 0 (threeTrianglesCerts.map Prod.fst) 8
      (List.append [] [16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem threeTrianglesCerts_port16 :
    flexStep (flexB 3) 0 (threeTrianglesCerts.map Prod.fst) 16
      (List.append [8] [24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem threeTrianglesCerts_port24 :
    flexStep (flexB 3) 0 (threeTrianglesCerts.map Prod.fst) 24
      (List.append [16, 8] [32, 40, 48, 56, 64, 72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem threeTrianglesCerts_port32 :
    flexStep (flexB 3) 0 (threeTrianglesCerts.map Prod.fst) 32
      (List.append [24, 16, 8] [40, 48, 56, 64, 72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem threeTrianglesCerts_port40 :
    flexStep (flexB 3) 0 (threeTrianglesCerts.map Prod.fst) 40
      (List.append [32, 24, 16, 8] [48, 56, 64, 72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem threeTrianglesCerts_port48 :
    flexStep (flexB 3) 0 (threeTrianglesCerts.map Prod.fst) 48
      (List.append [40, 32, 24, 16, 8] [56, 64, 72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem threeTrianglesCerts_port56 :
    flexStep (flexB 3) 0 (threeTrianglesCerts.map Prod.fst) 56
      (List.append [48, 40, 32, 24, 16, 8] [64, 72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem threeTrianglesCerts_port64 :
    flexStep (flexB 3) 0 (threeTrianglesCerts.map Prod.fst) 64
      (List.append [56, 48, 40, 32, 24, 16, 8] [72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem threeTrianglesCerts_port72 :
    flexStep (flexB 3) 0 (threeTrianglesCerts.map Prod.fst) 72
      (List.append [64, 56, 48, 40, 32, 24, 16, 8] [80, 88, 96, 104]) = true := by decide +kernel

private theorem threeTrianglesCerts_port80 :
    flexStep (flexB 3) 0 (threeTrianglesCerts.map Prod.fst) 80
      (List.append [72, 64, 56, 48, 40, 32, 24, 16, 8] [88, 96, 104]) = true := by decide +kernel

private theorem threeTrianglesCerts_port88 :
    flexStep (flexB 3) 0 (threeTrianglesCerts.map Prod.fst) 88
      (List.append [80, 72, 64, 56, 48, 40, 32, 24, 16, 8] [96, 104]) = true := by decide +kernel

private theorem threeTrianglesCerts_port96 :
    flexStep (flexB 3) 0 (threeTrianglesCerts.map Prod.fst) 96
      (List.append [88, 80, 72, 64, 56, 48, 40, 32, 24, 16, 8] [104]) = true := by decide +kernel

private theorem threeTrianglesCerts_port104 :
    flexStep (flexB 3) 0 (threeTrianglesCerts.map Prod.fst) 104
      (List.append [96, 88, 80, 72, 64, 56, 48, 40, 32, 24, 16, 8] []) = true := by decide +kernel

private theorem threeTrianglesCerts_cons {f : ℕ → List ℕ → Bool} {pre post : List ℕ} {v : ℕ}
    (head : f v (List.append pre post) = true) (tail : allSplits f (v :: pre) post = true) :
    allSplits f pre (v :: post) = true := by
  rw [allSplits_cons, cond_false_eq_true]
  exact ⟨head, tail⟩

theorem threeTrianglesCerts_ok : checkWords 4 0x62a78 threeTrianglesCerts = true := by
  unfold checkWords
  refine cond_false_eq_true.mpr ⟨threeTrianglesCerts_systems, ?_⟩
  change allSplits (flexStep (flexB 3) 0 (threeTrianglesCerts.map Prod.fst)) []
    [8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104] = true
  refine threeTrianglesCerts_cons threeTrianglesCerts_port8 ?_
  refine threeTrianglesCerts_cons threeTrianglesCerts_port16 ?_
  refine threeTrianglesCerts_cons threeTrianglesCerts_port24 ?_
  refine threeTrianglesCerts_cons threeTrianglesCerts_port32 ?_
  refine threeTrianglesCerts_cons threeTrianglesCerts_port40 ?_
  refine threeTrianglesCerts_cons threeTrianglesCerts_port48 ?_
  refine threeTrianglesCerts_cons threeTrianglesCerts_port56 ?_
  refine threeTrianglesCerts_cons threeTrianglesCerts_port64 ?_
  refine threeTrianglesCerts_cons threeTrianglesCerts_port72 ?_
  refine threeTrianglesCerts_cons threeTrianglesCerts_port80 ?_
  refine threeTrianglesCerts_cons threeTrianglesCerts_port88 ?_
  refine threeTrianglesCerts_cons threeTrianglesCerts_port96 ?_
  refine threeTrianglesCerts_cons threeTrianglesCerts_port104 ?_
  exact allSplits_nil _ _

/-- **Lemma `cutsb:three-triangles`**: the order `a₁, a₂, a₃, v, b₁, b₂, b₃` of three triangles
`aᵢ v bᵢ` with the common vertex `v` is flexible. -/
theorem threeTriangles : ThreeTrianglesStatement :=
  checkWords_fin (k := 4) (by norm_num) isMask_threeTrianglesSeven threeTrianglesCerts_ok

end Eppdc.Small
