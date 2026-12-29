module

public import Eppdc.Compute.Order6.Codes

/-!
# The Rooted order theorem for six vertices

The lists `certs6_1, …, certs6_20` contain one graph for each of the 312 isomorphism types of
connected graphs of order six with an eligible root.
-/

@[expose] public section

namespace Eppdc.Compute

open SimpleGraph

universe u

/-- The graphs of order six whose natural order is certified. -/
def reps6 : List ℕ :=
  certs6_1.map Prod.fst ++
  certs6_2.map Prod.fst ++
  certs6_3.map Prod.fst ++
  certs6_4.map Prod.fst ++
  certs6_5.map Prod.fst ++
  certs6_6.map Prod.fst ++
  certs6_7.map Prod.fst ++
  certs6_8.map Prod.fst ++
  certs6_9.map Prod.fst ++
  certs6_10.map Prod.fst ++
  certs6_11.map Prod.fst ++
  certs6_12.map Prod.fst ++
  certs6_13.map Prod.fst ++
  certs6_14.map Prod.fst ++
  certs6_15.map Prod.fst ++
  certs6_16.map Prod.fst ++
  certs6_17.map Prod.fst ++
  certs6_18.map Prod.fst ++
  certs6_19.map Prod.fst ++
  certs6_20.map Prod.fst

theorem reps6_flexible : ∀ c ∈ reps6, IsFlexible (natGraph 6 c) := by
  intro c hc
  simp only [reps6, List.mem_append, or_assoc] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_1_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_2_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_3_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_4_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_5_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_6_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_7_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_8_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_9_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_10_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_11_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_12_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_13_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_14_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_15_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_16_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_17_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_18_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_19_ok c h
  · exact certsOK_sound (k := 3) (by norm_num) certs6_20_ok c h

theorem marks6_eq : marksB tabs6 reps6 = marks6 := by
  simp only [reps6, marksB_append, marks6_1_eq, marks6_2_eq, marks6_3_eq, marks6_4_eq, marks6_5_eq, marks6_6_eq, marks6_7_eq, marks6_8_eq, marks6_9_eq, marks6_10_eq, marks6_11_eq, marks6_12_eq, marks6_13_eq, marks6_14_eq, marks6_15_eq, marks6_16_eq, marks6_17_eq, marks6_18_eq, marks6_19_eq, marks6_20_eq, marks6]

theorem classifyB_of {n marks : ℕ} {R : List ℕ} (h1 : (perms n).all (permOK n) = true)
    (h2 : (cutsOf n).all (cutOK n) = true)
    (h3 : marksB ((perms n).map (permTab n)) R = marks)
    (h4 : allCodes (markedB marks (starMask n) ((cutsOf n).map fun x => cutMask n x.1))
      (numPairs n) 0 = true) : classifyB n R = true := by
  unfold classifyB
  rw [h1, h2, h3, h4]; rfl

theorem numPairs_six : numPairs 6 = 15 := by decide

theorem classify6 : classifyB 6 reps6 = true := by
  refine classifyB_of (marks := marks6) perms6_ok cuts6_ok marks6_eq ?_
  rw [numPairs_six]
  exact codes6

/-- **The Rooted order theorem for `W.card = 6`** (the case `|W| = 6` of `th:root`). -/
theorem root_card_six {V : Type u} [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x : V)
    (hG : (G.induce (W : Set V)).Connected) (hW : W.card = 6) (hx : Eligible G W x) :
    HasFlexibleOrderFrom G W x :=
  hasFlexibleOrderFrom_of_classify reps6 classify6 reps6_flexible G W x hG hW hx

/-- The Rooted order theorem for graphs on `Fin 6`. -/
theorem root_fin_six (G : SimpleGraph (Fin 6)) (x : Fin 6) (hG : G.Connected)
    (hx : Eligible G Finset.univ x) : HasFlexibleOrderFrom G Finset.univ x :=
  root_card_six G Finset.univ x
    (by rw [Finset.coe_univ]; exact (induceUnivIso G).connected_iff.2 hG) rfl hx

end Eppdc.Compute
