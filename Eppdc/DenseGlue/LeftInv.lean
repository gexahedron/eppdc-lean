module

public import Eppdc.DenseGlue.Middle
public import Eppdc.Double.Final

/-!
# The left boundaries of the two appendices have the same inventories

* `blocksInv_leftTen`: the inventory of the restricted boundary `𝓑₁₀` is `inv10`.
* `blocksInv_leftTwelve`: the inventory of `𝓑₁₂` is `inv12`.
-/

@[expose] public section

namespace Eppdc.DenseGlue

/-- The pairs of the first options of a list of blocks. -/
def blockPairs (bs : List Double.Blk) : List (ℕ × ℕ) :=
  bs.flatMap fun b : Double.Blk => Double.pairsOf b.hd

theorem blocksInv_eq {bs : List Double.Blk} {F : Large.FS} (h1 : ∀ p ∈ blockPairs bs, p.1 < p.2)
    (h2 : Large.vanish none (pairsFS (blockPairs bs) ++ Large.smul (-1) F) = true) {u v : ℕ}
    (huv : u < v) : (Double.blocksInv bs u v : ℤ) = Large.eval 0 F u v := by
  have h3 := Large.eval_eq_zero (n := 0) (x := u) (y := v) h2 (by omega) (by omega)
  rw [Large.eval_append, Large.eval_smul] at h3
  rw [Double.blocksInv, min_eq_left huv.le, max_eq_right huv.le]
  change ((blockPairs bs).count (u, v) : ℤ) = _
  rw [count_eq_eval huv _ h1]
  linarith

theorem leftTen_lt : ∀ p ∈ blockPairs Double.leftTen, p.1 < p.2 ∧ p.2 ≤ 10 := by decide

theorem leftTwelve_lt : ∀ p ∈ blockPairs (Double.leftBoundary 0), p.1 < p.2 ∧ p.2 ≤ 12 := by decide

set_option maxRecDepth 100000 in
/-- The inventory of the restriction of `𝓑₁₀` in the third appendix is the inventory of `𝓑₁₀` in
Table `A1:inventories`. -/
theorem blocksInv_leftTen {u v : ℕ} (huv : u < v) :
    (Double.blocksInv Double.leftTen u v : ℤ) = Large.eval 0 Large.inv10 u v :=
  blocksInv_eq (fun p hp => (leftTen_lt p hp).1) (by decide) huv

set_option maxRecDepth 100000 in
/-- The inventory of `𝓑₁₂` in the third appendix is that in Table `A1:inventories`. -/
theorem blocksInv_leftTwelve {u v : ℕ} (huv : u < v) :
    (Double.blocksInv (Double.leftBoundary 0) u v : ℤ) = Large.eval 0 Large.inv12 u v :=
  blocksInv_eq (fun p hp => (leftTwelve_lt p hp).1) (by decide) huv

/-- The right boundary: `𝓑₁₀` with the inventory `inv10`. -/
theorem boundary_ten :
    Large.IsBoundary 5 (Large.bset Large.table10_0.2.2) (Large.eval 0 Large.inv10) := by
  have h := Large.boundary10 Large.table10_0_mem
  rwa [show Large.inv10' Large.table10_0.1 Large.table10_0.2.1 = Large.inv10 by decide] at h

end Eppdc.DenseGlue
