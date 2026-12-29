module

public import Eppdc.Small.ThreeTriangles
public import Eppdc.Small.Words

/-!
# The chain of three triangles

`ChainStatement`, with systems found by `gen/words.cpp` and checked by the kernel.
-/

@[expose] public section

namespace Eppdc.Small

open Eppdc SimpleGraph Compute

theorem isMask_chainSeven : IsMask chainSeven 0xc1b46 := by
  unfold IsMask chainSeven
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- Systems on `chainSeven`, each with its terminal matching. -/
def chainCerts : List (ℕ × List (List ℕ)) := [
  (0x2858603038184850681040200008,
    [[0], [0], [1], [1,5,2], [2,1], [2,4,3,6], [3],
     [3,6,4], [4,0,2], [4], [5,1,2,0,4,3], [5], [6,4,2,5], [6]]),
  (0x4810280068201808584038603050,
    [[0], [0,4,6,3], [1], [1,5,2,4], [2], [2,5], [3],
     [3,4], [4,2], [4,6], [5,1,2,0], [5], [6,3,4,0,2,1], [6]]),
  (0x3848184060506828300058081020,
    [[0], [0,4,2,5,1], [1], [1,2,5], [2,0], [2,4,6,3], [3],
     [3,4,6], [4,0,2], [4], [5,1,2], [5], [6,3,4], [6]]),
  (0x3800084850106818202830405860,
    [[0], [0,2,5], [1], [1,5,2,4,6,3], [2], [2], [3],
     [3,4,6], [4,2,1], [4], [5,1,2,0,4], [5], [6,3,4,0], [6]]),
  (0x1828081038304840600068505820,
    [[0], [0,4,2,1,5], [1], [1,5,2,4,3,6], [2,0], [2], [3],
     [3,6,4], [4,3], [4], [5,2,1], [5], [6,4,0,2], [6]]),
  (0x4858601068000828301820503840,
    [[0], [0,2,4], [1], [1,5,2], [2], [2,4,3], [3],
     [3,6,4], [4,0], [4,6], [5,2,1], [5], [6,3,4,0,2,1,5], [6]]),
  (0x4810182068002808385058603040,
    [[0], [0,2,4,6,3], [1], [1,2,5], [2], [2,4], [3],
     [3,4], [4,0], [4,6], [5,1,2], [5], [6,3,4,0,2,5,1], [6]]),
  (0x0830280038104860581820406850,
    [[0], [0,2,4,3,6], [1], [1,5,2], [2], [2,5], [3],
     [3,6,4], [4,0,2,1], [4], [5,1,2,4,0], [5], [6,4,3], [6]]),
  (0x3808280040486818581030206050,
    [[0], [0,4,2], [1], [1,5,2,4,6,3], [2,1], [2,5], [3],
     [3,4,6], [4], [4], [5,1,2,0], [5], [6,3,4,0,2], [6]]),
  (0x4800183868305040202858081060,
    [[0], [0,4,2,5,1], [1], [1,2,5], [2], [2], [3],
     [3,6,4], [4,3], [4,6], [5,1,2,0,4], [5], [6,3,4,2,0], [6]]),
  (0x1858603038284850401068200008,
    [[0], [0], [1], [1,5,2,4,3,6], [2,1], [2], [3],
     [3,6,4], [4,0,2], [4], [5,1,2,0,4,3], [5], [6,4,2,5], [6]]),
  (0x3810082028006818485030605840,
    [[0], [0,2,5], [1], [1,5,2,4,6,3], [2], [2,4], [3],
     [3,4,6], [4,0], [4], [5,1,2], [5], [6,3,4,0,2,1], [6]]),
  (0x4818081068384028300060505820,
    [[0], [0,4,2,1,5], [1], [1,5,2], [2,0], [2,4,6,3], [3],
     [3,4], [4], [4,6], [5,2,1], [5], [6,3,4,0,2], [6]]),
  (0x1810283038004850580868602040,
    [[0], [0,2], [1], [1,5,2,4,6], [2], [2,5], [3],
     [3,6,4], [4,0], [4], [5,1,2,0,4,3], [5], [6,3,4,2,1], [6]]),
  (0x3858602840486818500030081020,
    [[0], [0,4,2,5,1], [1], [1,2,4,6,3], [2,0], [2], [3],
     [3,4,6], [4], [4], [5,2], [5], [6,3,4,0,2,1,5], [6]]),
  (0x4800083868105028301820405860,
    [[0], [0,2,1,5], [1], [1,5,2], [2], [2,4,3], [3],
     [3,6,4], [4,0,2,1], [4,6], [5,2,4], [5], [6,3,4,0], [6]]),
  (0x2830180038204860684058081050,
    [[0], [0,2,5,1], [1], [1,2,5], [2], [2,4,3,6], [3],
     [3,6,4], [4,0,2], [4], [5,1,2,4,0], [5], [6,4,3], [6]]),
  (0x4840283068601850581038200008,
    [[0], [0], [1], [1,5,2,4], [2,1], [2,5], [3],
     [3,6,4], [4,0,2], [4,6], [5,1,2,0,4,3], [5], [6,3,4,2], [6]]),
  (0x0858601838104828300050406820,
    [[0], [0,4,3,6], [1], [1,5,2], [2,0], [2,4,6,3], [3],
     [3,4], [4,0,2,1], [4], [5,1,2], [5], [6,4,2,5], [6]]),
  (0x3810284850206818584030600008,
    [[0], [0], [1], [1,5,2,4,6,3], [2], [2,5], [3],
     [3,4,6], [4,0,2], [4], [5,1,2,0,4], [5], [6,3,4,2,1], [6]]),
  (0x4838183068286050400058081020,
    [[0], [0,4,2,5,1], [1], [1,2,5], [2,0], [2], [3],
     [3,6,4], [4,0,2], [4,6], [5,1,2,4,3], [5], [6,3,4], [6]]),
  (0x3858600028186808481040203050,
    [[0], [0,4,6,3], [1], [1,5,2], [2,1], [2,4], [3],
     [3,4,6], [4,2], [4], [5,1,2,0], [5], [6,3,4,0,2,5], [6]]),
  (0x2810183038004850680858602040,
    [[0], [0,2], [1], [1,2,5], [2], [2,4,3,6], [3],
     [3,6,4], [4,0], [4], [5,1,2,0,4,3], [5], [6,4,2,5,1], [6]]),
  (0x4818283868305040580060081020,
    [[0], [0,4,2,1], [1], [1,5,2], [2,0], [2,5], [3],
     [3,6,4], [4,3], [4,6], [5,1,2,0,4], [5], [6,3,4,2], [6]]),
  (0x0800283038104850581820406860,
    [[0], [0,4,3,6], [1], [1,5,2], [2], [2,5], [3],
     [3,6,4], [4,0,2,1], [4], [5,1,2,4,3], [5], [6,4,2,0], [6]]),
  (0x4810082868384018500030605820,
    [[0], [0,4,2,1,5], [1], [1,2,4,6,3], [2,0], [2], [3],
     [3,4], [4], [4,6], [5,2], [5], [6,3,4,0,2,5,1], [6]]),
  (0x3818280040486808581060203050,
    [[0], [0,2,4,6,3], [1], [1,5,2], [2,1], [2,5], [3],
     [3,4,6], [4], [4], [5,1,2,4,0], [5], [6,3,4,0,2], [6]]),
  (0x4800183068384050202858081060,
    [[0], [0,4,2,5,1], [1], [1,2,5], [2], [2], [3],
     [3,6,4], [4], [4,6], [5,1,2,0,4,3], [5], [6,3,4,2,0], [6]])]

-- Check the systems and the thirteen possible partners of port 0 separately.
-- Each kernel reduction then retains the intermediate terms for only one branch.
private theorem chainCerts_systems :
    chainCerts.all (sysWordsB 7 0xc1b46) = true := by decide +kernel

private theorem chainCerts_port8 :
    flexStep (flexB 3) 0 (chainCerts.map Prod.fst) 8
      (List.append [] [16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem chainCerts_port16 :
    flexStep (flexB 3) 0 (chainCerts.map Prod.fst) 16
      (List.append [8] [24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem chainCerts_port24 :
    flexStep (flexB 3) 0 (chainCerts.map Prod.fst) 24
      (List.append [16, 8] [32, 40, 48, 56, 64, 72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem chainCerts_port32 :
    flexStep (flexB 3) 0 (chainCerts.map Prod.fst) 32
      (List.append [24, 16, 8] [40, 48, 56, 64, 72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem chainCerts_port40 :
    flexStep (flexB 3) 0 (chainCerts.map Prod.fst) 40
      (List.append [32, 24, 16, 8] [48, 56, 64, 72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem chainCerts_port48 :
    flexStep (flexB 3) 0 (chainCerts.map Prod.fst) 48
      (List.append [40, 32, 24, 16, 8] [56, 64, 72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem chainCerts_port56 :
    flexStep (flexB 3) 0 (chainCerts.map Prod.fst) 56
      (List.append [48, 40, 32, 24, 16, 8] [64, 72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem chainCerts_port64 :
    flexStep (flexB 3) 0 (chainCerts.map Prod.fst) 64
      (List.append [56, 48, 40, 32, 24, 16, 8] [72, 80, 88, 96, 104]) = true := by decide +kernel

private theorem chainCerts_port72 :
    flexStep (flexB 3) 0 (chainCerts.map Prod.fst) 72
      (List.append [64, 56, 48, 40, 32, 24, 16, 8] [80, 88, 96, 104]) = true := by decide +kernel

private theorem chainCerts_port80 :
    flexStep (flexB 3) 0 (chainCerts.map Prod.fst) 80
      (List.append [72, 64, 56, 48, 40, 32, 24, 16, 8] [88, 96, 104]) = true := by decide +kernel

private theorem chainCerts_port88 :
    flexStep (flexB 3) 0 (chainCerts.map Prod.fst) 88
      (List.append [80, 72, 64, 56, 48, 40, 32, 24, 16, 8] [96, 104]) = true := by decide +kernel

private theorem chainCerts_port96 :
    flexStep (flexB 3) 0 (chainCerts.map Prod.fst) 96
      (List.append [88, 80, 72, 64, 56, 48, 40, 32, 24, 16, 8] [104]) = true := by decide +kernel

private theorem chainCerts_port104 :
    flexStep (flexB 3) 0 (chainCerts.map Prod.fst) 104
      (List.append [96, 88, 80, 72, 64, 56, 48, 40, 32, 24, 16, 8] []) = true := by decide +kernel

private theorem chainCerts_cons {f : ℕ → List ℕ → Bool} {pre post : List ℕ} {v : ℕ}
    (head : f v (List.append pre post) = true) (tail : allSplits f (v :: pre) post = true) :
    allSplits f pre (v :: post) = true := by
  rw [allSplits_cons, cond_false_eq_true]
  exact ⟨head, tail⟩

theorem chainCerts_ok : checkWords 4 0xc1b46 chainCerts = true := by
  unfold checkWords
  refine cond_false_eq_true.mpr ⟨chainCerts_systems, ?_⟩
  change allSplits (flexStep (flexB 3) 0 (chainCerts.map Prod.fst)) []
    [8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104] = true
  refine chainCerts_cons chainCerts_port8 ?_
  refine chainCerts_cons chainCerts_port16 ?_
  refine chainCerts_cons chainCerts_port24 ?_
  refine chainCerts_cons chainCerts_port32 ?_
  refine chainCerts_cons chainCerts_port40 ?_
  refine chainCerts_cons chainCerts_port48 ?_
  refine chainCerts_cons chainCerts_port56 ?_
  refine chainCerts_cons chainCerts_port64 ?_
  refine chainCerts_cons chainCerts_port72 ?_
  refine chainCerts_cons chainCerts_port80 ?_
  refine chainCerts_cons chainCerts_port88 ?_
  refine chainCerts_cons chainCerts_port96 ?_
  refine chainCerts_cons chainCerts_port104 ?_
  exact allSplits_nil _ _

/-- **Proposition `finite:chain`**: the order `x < a < v < c < u < b < d` of the chain of three
triangles is flexible. -/
theorem chain : ChainStatement :=
  checkWords_fin (k := 4) (by norm_num) isMask_chainSeven chainCerts_ok

end Eppdc.Small
