module

public import Eppdc.Short.Data
public import Eppdc.Short.Std

/-!
# The cases of `A2:coverage` for `m` in (4, 5, 6, 7)

`case_m_d_e` treats `m = |K|`, `d` neighbours and `e` deleted edges.
-/

@[expose] public section

namespace Eppdc.Short

set_option maxRecDepth 100000

/-- `A2:fourfive`: `N = [1]`. -/
theorem case_4_1_0 : Good 4 1 0 :=
  good_of_blocks [0, 1, 2, 3, 4]
    [outer, innerFourOne, outer.refl 4] (by decide)

/-- `A2:nearfour`: `N = [1, 2, 3]`. -/
theorem case_4_3_0 : Good 4 3 0 :=
  good_of_blocks [0, 1, 2, 3, 4]
    [outer, innerNearFour, outer.refl 4] (by decide)

/-- `A2:fourfive`: `N = [1]`. -/
theorem case_5_1_0 : Good 5 1 0 :=
  good_of_blocks [0, 1, 2, 3, 4, 5]
    [outer, bTwelve34, innerFiveOne2, innerFiveOne, outer.refl 5] (by decide)

/-- `A2:fourfive`: `N = [1, 2]`. -/
theorem case_5_2_0 : Good 5 2 0 :=
  good_of_blocks [0, 1, 2, 3, 4, 5]
    [outer, innerFiveTwo, outer.refl 5] (by decide)

/-- `A2:fourfive`: `N = [1, 2, 3]`. -/
theorem case_5_3_0 : Good 5 3 0 :=
  good_of_blocks [0, 1, 2, 3, 4, 5]
    [outer, innerFiveThree, outer.refl 5] (by decide)

/-- `A2:nearfour`: `N = [1, 2, 3, 4]`. -/
theorem case_5_4_0 : Good 5 4 0 :=
  good_of_blocks [0, 1, 2, 3, 4, 5]
    [outer, innerNearFive, outer.refl 5] (by decide)

/-- `A2:leafshort`: `N = [1]`. -/
theorem case_6_1_0 : Good 6 1 0 :=
  good_of_blocks [0, 1, 2, 3, 4, 5, 6]
    (sideF 6 ++ sideFplus 6) (by decide)

/-- `A2:contacts`: `N = [1, 5]`. -/
theorem case_6_2_0 : Good 6 2 0 :=
  good_of_blocks [0, 1, 3, 4, 5, 2, 6]
    (sideP6_15 ++ (sideC 6).map (·.refl 6)) (by decide)

/-- `A2:contacts`: `N = [1, 4, 5]`. -/
theorem case_6_3_0 : Good 6 3 0 :=
  good_of_blocks [0, 1, 4, 5, 2, 3, 6]
    (sideP6_145 ++ (sideC 6).map (·.refl 6)) (by decide)

/-- `A2:contacts`: `N = [1, 3, 4, 5]`. -/
theorem case_6_4_0 : Good 6 4 0 :=
  good_of_blocks [0, 1, 5, 2, 3, 4, 6]
    (sideP6_1345 ++ (sideC 6).map (·.refl 6)) (by decide)

/-- `A2:delete`: `N = [1, 3, 4, 5]`, deleted 13. -/
theorem case_6_4_1 : Good 6 4 1 :=
  good_of_blocks [0, 1, 5, 2, 3, 4, 6]
    (sideD6_2_13 ++ (sideC 6).map (·.refl 6)) (by decide)

/-- `A2:nearsix`: `N = [1, 2, 3, 4, 5]`. -/
theorem case_6_5_0 : Good 6 5 0 :=
  good_of_blocks [0, 1, 2, 3, 4, 5, 6]
    (sideC 6 ++ (sideC 6).map (·.refl 6)) (by decide)

/-- `A2:delete`: `N = [1, 2, 3, 4, 5]`, deleted 13. -/
theorem case_6_5_1 : Good 6 5 1 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 6]
    (sideD6_none_13 ++ (sideC 6).map (·.refl 6)) (by decide)

/-- `A2:leafshort`: `N = [1]`. -/
theorem case_7_1_0 : Good 7 1 0 :=
  good_of_blocks [0, 1, 2, 3, 4, 5, 6, 7]
    (sideF 7 ++ sideFplus 7) (by decide)

/-- `A2:contacts`: `N = [1, 6]`. -/
theorem case_7_2_0 : Good 7 2 0 :=
  good_of_blocks [0, 1, 3, 4, 5, 6, 2, 7]
    (sideP7_16 ++ (sideC 7).map (·.refl 7)) (by decide)

/-- `A2:sevenlow`: `N = [1, 3]`, deleted 13. -/
theorem case_7_2_1 : Good 7 2 1 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 6, 7]
    ([lowFixed, low23_two, seven4567_two] ++ sideFplus 7) (by decide)

/-- `A2:contacts`: `N = [1, 5, 6]`. -/
theorem case_7_3_0 : Good 7 3 0 :=
  good_of_blocks [0, 1, 4, 5, 6, 2, 3, 7]
    (sideP7_156 ++ (sideC 7).map (·.refl 7)) (by decide)

/-- `A2:sevenlow`: `N = [1, 2, 3]`, deleted 13. -/
theorem case_7_3_1 : Good 7 3 1 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 6, 7]
    ([lowFixed, low23_three, seven4567_three] ++ sideFplus 7) (by decide)

/-- `A2:contacts`: `N = [1, 4, 5, 6]`. -/
theorem case_7_4_0 : Good 7 4 0 :=
  good_of_blocks [0, 1, 5, 6, 2, 3, 4, 7]
    (sideP7_1456 ++ (sideC 7).map (·.refl 7)) (by decide)

/-- `A2:delete`: `N = [1, 3, 4, 6]`, deleted 13. -/
theorem case_7_4_1 : Good 7 4 1 :=
  good_of_blocks [0, 1, 5, 2, 3, 6, 4, 7]
    (sideD7_25_13 ++ (sideC 7).map (·.refl 7)) (by decide)

/-- `A2:delete`: `N = [1, 3, 4, 6]`, deleted 13, 46. -/
theorem case_7_4_2 : Good 7 4 2 :=
  good_of_blocks [0, 1, 5, 2, 3, 6, 4, 7]
    (sideD7_25_13 ++ sideD7_none_13.map (·.refl 7)) (by decide)

/-- `A2:contacts`: `N = [1, 3, 4, 5, 6]`. -/
theorem case_7_5_0 : Good 7 5 0 :=
  good_of_blocks [0, 1, 6, 2, 3, 4, 5, 7]
    (sideP7_13456 ++ (sideC 7).map (·.refl 7)) (by decide)

/-- `A2:delete`: `N = [1, 3, 4, 5, 6]`, deleted 13. -/
theorem case_7_5_1 : Good 7 5 1 :=
  good_of_blocks [0, 1, 6, 2, 3, 4, 5, 7]
    (sideD7_2_13 ++ (sideC 7).map (·.refl 7)) (by decide)

/-- `A2:delete`: `N = [1, 3, 4, 5, 6]`, deleted 13, 46. -/
theorem case_7_5_2 : Good 7 5 2 :=
  good_of_blocks [0, 1, 6, 2, 3, 5, 4, 7]
    (sideD7_2_13 ++ sideD7_none_13.map (·.refl 7)) (by decide)

/-- `A2:nearsix`: `N = [1, 2, 3, 4, 5, 6]`. -/
theorem case_7_6_0 : Good 7 6 0 :=
  good_of_blocks [0, 1, 2, 3, 4, 5, 6, 7]
    (sideC 7 ++ (sideC 7).map (·.refl 7)) (by decide)

/-- `A2:delete`: `N = [1, 2, 3, 4, 5, 6]`, deleted 13. -/
theorem case_7_6_1 : Good 7 6 1 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 6, 7]
    (sideD7_none_13 ++ (sideC 7).map (·.refl 7)) (by decide)

/-- `A2:delete`: `N = [1, 2, 3, 4, 5, 6]`, deleted 13, 46. -/
theorem case_7_6_2 : Good 7 6 2 :=
  good_of_blocks [0, 1, 5, 2, 3, 6, 4, 7]
    (sideD7_none_13 ++ sideD7_none_13.map (·.refl 7)) (by decide)

/-- `A2:seventhree`: `N = [1, 2, 3, 4, 5, 6]`, deleted 13, 25, 46. -/
theorem case_7_6_3 : Good 7 6 3 :=
  good_of_blocks [0, 1, 3, 2, 5, 4, 6, 7]
    [outer, sevenThree, outer.refl 7, sevenThree.refl 7] (by decide)

end Eppdc.Short
