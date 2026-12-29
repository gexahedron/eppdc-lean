module

public import Eppdc.Compute.Order6.Marks

/-!
# Order 6: every connected graph with an eligible root is an image of a certified graph

The test runs over the `2 ^ 15` bit masks in four parts of equal size.
-/

@[expose] public section

namespace Eppdc.Compute

/-- The images of all certified graphs. -/
def marks6 : ℕ :=
  marks6_1 |||
  marks6_2 |||
  marks6_3 |||
  marks6_4 |||
  marks6_5 |||
  marks6_6 |||
  marks6_7 |||
  marks6_8 |||
  marks6_9 |||
  marks6_10 |||
  marks6_11 |||
  marks6_12 |||
  marks6_13 |||
  marks6_14 |||
  marks6_15 |||
  marks6_16 |||
  marks6_17 |||
  marks6_18 |||
  marks6_19 |||
  marks6_20

/-- The test for one bit mask. -/
def test6 : ℕ → Bool :=
  markedB marks6 (starMask 6) ((cutsOf 6).map fun x => cutMask 6 x.1)

theorem codes6_0 : allCodes test6 13 0 = true := by decide +kernel

theorem codes6_1 : allCodes test6 13 1 = true := by decide +kernel

theorem codes6_2 : allCodes test6 13 2 = true := by decide +kernel

theorem codes6_3 : allCodes test6 13 3 = true := by decide +kernel

theorem allCodes_of_four {P : ℕ → Bool} {k : ℕ} (h0 : allCodes P k 0 = true)
    (h1 : allCodes P k 1 = true) (h2 : allCodes P k 2 = true) (h3 : allCodes P k 3 = true) :
    allCodes P (k + 2) 0 = true := by
  change cond (cond (allCodes P k 0) (allCodes P k 1) false)
    (cond (allCodes P k 2) (allCodes P k 3) false) false = true
  rw [h0, h1, h2, h3]; rfl

theorem codes6 : allCodes test6 15 0 = true := allCodes_of_four codes6_0 codes6_1 codes6_2 codes6_3

theorem perms6_ok : (perms 6).all (permOK 6) = true := by decide +kernel

theorem cuts6_ok : (cutsOf 6).all (cutOK 6) = true := by decide +kernel

theorem marksB_append (Ts : List (List (ℕ × ℕ))) (R R' : List ℕ) :
    marksB Ts (R ++ R') = marksB Ts R ||| marksB Ts R' := by
  induction R with
  | nil => exact (Nat.zero_or _).symm
  | cons c R ih =>
    change orbitB c Ts ||| marksB Ts (R ++ R') = orbitB c Ts ||| marksB Ts R ||| marksB Ts R'
    rw [ih, Nat.or_assoc]

end Eppdc.Compute
