module

public import Eppdc.Short.Data
public import Eppdc.Short.Std

/-!
# The cases of `A2:coverage` for `m` in (10, 11)

`case_m_d_e` treats `m = |K|`, `d` neighbours and `e` deleted edges.
-/

@[expose] public section

namespace Eppdc.Short

set_option maxRecDepth 100000

/-- `A2:leafshort`: `N = [1]`. -/
theorem case_10_1_0 : Good 10 1 0 :=
  good_of_blocks [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    (sideF 10 ++ sideFplus 10) (by decide)

/-- `A2:contacts`: `N = [1, 9]`. -/
theorem case_10_2_0 : Good 10 2 0 :=
  good_of_blocks [0, 1, 3, 4, 5, 6, 7, 8, 9, 2, 10]
    (sideP10_19 ++ (sideC 10).map (·.refl 10)) (by decide)

/-- `A2:smalldelete`: `N = [1, 3]`, deleted 13. -/
theorem case_10_2_1 : Good 10 2 1 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]
    ([lowFixed, low23_two, low456_two, group77] ++ sideFplus 10) (by decide)

/-- `A2:contacts`: `N = [1, 8, 9]`. -/
theorem case_10_3_0 : Good 10 3 0 :=
  good_of_blocks [0, 1, 4, 5, 6, 7, 8, 9, 2, 3, 10]
    (sideP10_189 ++ (sideC 10).map (·.refl 10)) (by decide)

/-- `A2:smalldelete`: `N = [1, 2, 3]`, deleted 13. -/
theorem case_10_3_1 : Good 10 3 1 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]
    ([lowFixed, low23_three, low456_three, group77] ++ sideFplus 10) (by decide)

/-- `A2:leafshort`: `N = [1]`. -/
theorem case_11_1_0 : Good 11 1 0 :=
  good_of_blocks [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
    (sideF 11 ++ sideFplus 11) (by decide)

/-- `A2:contacts`: `N = [1, 10]`. -/
theorem case_11_2_0 : Good 11 2 0 :=
  good_of_blocks [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 2, 11]
    [outer, bTwelve34, bTwelve56, bTwelve78, bTwelve91011_A, outer.refl 11, bTen34.refl 11,
     bTen56.refl 11, bTen789.refl 11, rightEleven_A] (by decide)

/-- `A2:smalldelete`: `N = [1, 3]`, deleted 13. -/
theorem case_11_2_1 : Good 11 2 1 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]
    ([lowFixed, low23_two, low456_two, bTwelve78, bTwelve91011] ++ sideFplus 11) (by decide)

/-- `A2:contacts`: `N = [1, 6, 7]`. -/
theorem case_11_3_0 : Good 11 3 0 :=
  good_of_blocks [0, 1, 4, 5, 6, 7, 2, 3, 8, 9, 10, 11]
    ([outer, bTwelve34, bTwelve56, bTwelve78_67, bTwelve91011_67] ++ sideFplus 11) (by decide)

/-- `A2:smalldelete`: `N = [1, 2, 3]`, deleted 13. -/
theorem case_11_3_1 : Good 11 3 1 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]
    ([lowFixed, low23_three, low456_three, bTwelve78, bTwelve91011] ++ sideFplus 11) (by decide)

/-- `A2:contacts`: `N = [1, 6, 7, 8]`. -/
theorem case_11_4_0 : Good 11 4 0 :=
  good_of_blocks [0, 1, 5, 6, 7, 8, 2, 3, 4, 9, 10, 11]
    ([outer, bTwelve34, bTwelve56, bTwelve78_678, bTwelve91011_678] ++ sideFplus 11) (by decide)

/-- `A2:eleven`: `N = [1, 6, 7, 8]`, deleted 17. -/
theorem case_11_4_1 : Good 11 4 1 :=
  good_of_blocks [0, 1, 5, 6, 7, 8, 3, 2, 4, 9, 10, 11]
    ([outer, bTwelve34, bTwelve56, bTwelve78_678_17, bTwelve91011_678_17] ++ sideFplus 11) (by decide)

/-- `A2:eleven`: `N = [1, 6, 7, 8]`, deleted 17, 68. -/
theorem case_11_4_2 : Good 11 4 2 :=
  good_of_blocks [0, 1, 5, 6, 7, 8, 3, 2, 4, 9, 10, 11]
    [outer, bTwelve34, bTwelve56, bTwelve78_678_17, bTwelve91011_678_17, outer.refl 11,
     bTen34_35.refl 11, bTen56_35.refl 11, bTen789_35.refl 11, rightEleven] (by decide)

end Eppdc.Short
