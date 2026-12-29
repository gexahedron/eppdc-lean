module

public import Eppdc.Short.Data
public import Eppdc.Short.Std

/-!
# The cases of `A2:coverage` for `m` in (8, 9)

`case_m_d_e` treats `m = |K|`, `d` neighbours and `e` deleted edges.
-/

@[expose] public section

namespace Eppdc.Short

set_option maxRecDepth 100000

/-- `A2:leafshort`: `N = [1]`. -/
theorem case_8_1_0 : Good 8 1 0 :=
  good_of_blocks [0, 1, 2, 3, 4, 5, 6, 7, 8]
    (sideF 8 ++ sideFplus 8) (by decide)

/-- `A2:contacts`: `N = [1, 7]`. -/
theorem case_8_2_0 : Good 8 2 0 :=
  good_of_blocks [0, 1, 3, 4, 5, 6, 7, 2, 8]
    (sideP8_17 ++ (sideC 8).map (·.refl 8)) (by decide)

/-- `A2:smalldelete`: `N = [1, 3]`, deleted 13. -/
theorem case_8_2_1 : Good 8 2 1 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 6, 7, 8]
    ([lowFixed, low23_two, low456_two, group48] ++ sideFplus 8) (by decide)

/-- `A2:contacts`: `N = [1, 6, 7]`. -/
theorem case_8_3_0 : Good 8 3 0 :=
  good_of_blocks [0, 1, 4, 5, 6, 7, 2, 3, 8]
    (sideP8_167 ++ (sideC 8).map (·.refl 8)) (by decide)

/-- `A2:smalldelete`: `N = [1, 2, 3]`, deleted 13. -/
theorem case_8_3_1 : Good 8 3 1 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 6, 7, 8]
    ([lowFixed, low23_three, low456_three, group48] ++ sideFplus 8) (by decide)

/-- `A2:contacts`: `N = [1, 5, 6, 7]`. -/
theorem case_8_4_0 : Good 8 4 0 :=
  good_of_blocks [0, 1, 5, 6, 7, 2, 3, 4, 8]
    (sideP8_1567 ++ (sideC 8).map (·.refl 8)) (by decide)

/-- `A2:delete`: `N = [1, 3, 5, 7]`, deleted 13. -/
theorem case_8_4_1 : Good 8 4 1 :=
  good_of_blocks [0, 1, 5, 2, 6, 3, 7, 4, 8]
    (sideD8_246_13 ++ (sideC 8).map (·.refl 8)) (by decide)

/-- `A2:delete`: `N = [1, 3, 5, 7]`, deleted 13, 57. -/
theorem case_8_4_2 : Good 8 4 2 :=
  good_of_blocks [0, 1, 5, 2, 6, 3, 7, 4, 8]
    (sideD8_246_13 ++ sideD8_none_13.map (·.refl 8)) (by decide)

/-- `A2:contacts`: `N = [1, 4, 5, 6, 7]`. -/
theorem case_8_5_0 : Good 8 5 0 :=
  good_of_blocks [0, 1, 6, 7, 2, 3, 4, 5, 8]
    (sideP8_14567 ++ (sideC 8).map (·.refl 8)) (by decide)

/-- `A2:delete`: `N = [1, 4, 5, 6, 7]`, deleted 14. -/
theorem case_8_5_1 : Good 8 5 1 :=
  good_of_blocks [0, 1, 6, 7, 2, 3, 4, 5, 8]
    (sideD8_23_14 ++ (sideC 8).map (·.refl 8)) (by decide)

/-- `A2:delete`: `N = [1, 4, 5, 6, 7]`, deleted 14, 57. -/
theorem case_8_5_2 : Good 8 5 2 :=
  good_of_blocks [0, 1, 6, 7, 2, 3, 5, 4, 8]
    (sideD8_23_14 ++ sideD8_none_13.map (·.refl 8)) (by decide)

/-- `A2:contacts`: `N = [1, 3, 4, 5, 6, 7]`. -/
theorem case_8_6_0 : Good 8 6 0 :=
  good_of_blocks [0, 1, 7, 2, 3, 4, 5, 6, 8]
    (sideP8_134567 ++ (sideC 8).map (·.refl 8)) (by decide)

/-- `A2:delete`: `N = [1, 3, 4, 5, 6, 7]`, deleted 13. -/
theorem case_8_6_1 : Good 8 6 1 :=
  good_of_blocks [0, 1, 7, 2, 3, 4, 5, 6, 8]
    (sideD8_2_13 ++ (sideC 8).map (·.refl 8)) (by decide)

/-- `A2:delete`: `N = [1, 3, 4, 5, 6, 7]`, deleted 13, 57. -/
theorem case_8_6_2 : Good 8 6 2 :=
  good_of_blocks [0, 1, 7, 2, 5, 3, 6, 4, 8]
    (sideD8_2_13 ++ sideD8_none_13.map (·.refl 8)) (by decide)

/-- `A2:delete`: `N = [1, 3, 4, 5, 6, 7]`, deleted 13, 57, 46. -/
theorem case_8_6_3 : Good 8 6 3 :=
  good_of_blocks [0, 1, 7, 2, 5, 3, 6, 4, 8]
    (sideD8_2_13 ++ sideD8_none_13_24.map (·.refl 8)) (by decide)

/-- `A2:nearsix`: `N = [1, 2, 3, 4, 5, 6, 7]`. -/
theorem case_8_7_0 : Good 8 7 0 :=
  good_of_blocks [0, 1, 2, 3, 4, 5, 6, 7, 8]
    (sideC 8 ++ (sideC 8).map (·.refl 8)) (by decide)

/-- `A2:delete`: `N = [1, 2, 3, 4, 5, 6, 7]`, deleted 13. -/
theorem case_8_7_1 : Good 8 7 1 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 6, 7, 8]
    (sideD8_none_13 ++ (sideC 8).map (·.refl 8)) (by decide)

/-- `A2:delete`: `N = [1, 2, 3, 4, 5, 6, 7]`, deleted 13, 57. -/
theorem case_8_7_2 : Good 8 7 2 :=
  good_of_blocks [0, 1, 5, 2, 6, 3, 7, 4, 8]
    (sideD8_none_13 ++ sideD8_none_13.map (·.refl 8)) (by decide)

/-- `A2:delete`: `N = [1, 2, 3, 4, 5, 6, 7]`, deleted 13, 24, 57. -/
theorem case_8_7_3 : Good 8 7 3 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 7, 6, 8]
    (sideD8_none_13_24 ++ sideD8_none_13.map (·.refl 8)) (by decide)

/-- `A2:leafshort`: `N = [1]`. -/
theorem case_9_1_0 : Good 9 1 0 :=
  good_of_blocks [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    (sideF 9 ++ sideFplus 9) (by decide)

/-- `A2:contacts`: `N = [1, 8]`. -/
theorem case_9_2_0 : Good 9 2 0 :=
  good_of_blocks [0, 1, 3, 4, 5, 6, 7, 8, 2, 9]
    (sideP9_18 ++ (sideC 9).map (·.refl 9)) (by decide)

/-- `A2:smalldelete`: `N = [1, 3]`, deleted 13. -/
theorem case_9_2_1 : Good 9 2 1 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 6, 7, 8, 9]
    ([lowFixed, low23_two, low456_two, group62] ++ sideFplus 9) (by decide)

/-- `A2:contacts`: `N = [1, 7, 8]`. -/
theorem case_9_3_0 : Good 9 3 0 :=
  good_of_blocks [0, 1, 4, 5, 6, 7, 8, 2, 3, 9]
    (sideP9_178 ++ (sideC 9).map (·.refl 9)) (by decide)

/-- `A2:smalldelete`: `N = [1, 2, 3]`, deleted 13. -/
theorem case_9_3_1 : Good 9 3 1 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 6, 7, 8, 9]
    ([lowFixed, low23_three, low456_three, group62] ++ sideFplus 9) (by decide)

/-- `A2:contacts`: `N = [1, 6, 7, 8]`. -/
theorem case_9_4_0 : Good 9 4 0 :=
  good_of_blocks [0, 1, 5, 6, 7, 8, 2, 3, 4, 9]
    (sideP9_1678 ++ (sideC 9).map (·.refl 9)) (by decide)

/-- `A2:delete`: `N = [1, 6, 7, 8]`, deleted 17. -/
theorem case_9_4_1 : Good 9 4 1 :=
  good_of_blocks [0, 1, 5, 6, 7, 8, 3, 2, 4, 9]
    (sideD9_2345_17 ++ (sideC 9).map (·.refl 9)) (by decide)

/-- `A2:delete`: `N = [1, 6, 7, 8]`, deleted 17, 68. -/
theorem case_9_4_2 : Good 9 4 2 :=
  good_of_blocks [0, 1, 5, 6, 7, 8, 3, 2, 4, 9]
    (sideD9_2345_17 ++ sideD9_none_13.map (·.refl 9)) (by decide)

/-- `A2:contacts`: `N = [1, 5, 6, 7, 8]`. -/
theorem case_9_5_0 : Good 9 5 0 :=
  good_of_blocks [0, 1, 6, 7, 8, 2, 3, 4, 5, 9]
    (sideP9_15678 ++ (sideC 9).map (·.refl 9)) (by decide)

/-- `A2:delete`: `N = [1, 5, 6, 7, 8]`, deleted 15. -/
theorem case_9_5_1 : Good 9 5 1 :=
  good_of_blocks [0, 1, 6, 7, 8, 2, 3, 4, 5, 9]
    (sideD9_234_15 ++ (sideC 9).map (·.refl 9)) (by decide)

/-- `A2:delete`: `N = [1, 5, 6, 7, 8]`, deleted 15, 68. -/
theorem case_9_5_2 : Good 9 5 2 :=
  good_of_blocks [0, 1, 6, 7, 8, 2, 3, 5, 4, 9]
    (sideD9_234_15 ++ sideD9_none_13.map (·.refl 9)) (by decide)

/-- `A2:contacts`: `N = [1, 4, 5, 6, 7, 8]`. -/
theorem case_9_6_0 : Good 9 6 0 :=
  good_of_blocks [0, 1, 7, 8, 2, 3, 4, 5, 6, 9]
    (sideP9_145678 ++ (sideC 9).map (·.refl 9)) (by decide)

/-- `A2:delete`: `N = [1, 4, 5, 6, 7, 8]`, deleted 14. -/
theorem case_9_6_1 : Good 9 6 1 :=
  good_of_blocks [0, 1, 7, 8, 2, 3, 4, 5, 6, 9]
    (sideD9_23_14 ++ (sideC 9).map (·.refl 9)) (by decide)

/-- `A2:delete`: `N = [1, 4, 5, 6, 7, 8]`, deleted 14, 68. -/
theorem case_9_6_2 : Good 9 6 2 :=
  good_of_blocks [0, 1, 7, 8, 2, 5, 3, 6, 4, 9]
    (sideD9_23_14 ++ sideD9_none_13.map (·.refl 9)) (by decide)

/-- `A2:delete`: `N = [1, 4, 5, 6, 7, 8]`, deleted 14, 68, 57. -/
theorem case_9_6_3 : Good 9 6 3 :=
  good_of_blocks [0, 1, 7, 8, 2, 5, 3, 6, 4, 9]
    (sideD9_23_14 ++ sideD9_none_13_24.map (·.refl 9)) (by decide)

/-- `A2:contacts`: `N = [1, 3, 4, 5, 6, 7, 8]`. -/
theorem case_9_7_0 : Good 9 7 0 :=
  good_of_blocks [0, 1, 8, 2, 3, 4, 5, 6, 7, 9]
    (sideP9_1345678 ++ (sideC 9).map (·.refl 9)) (by decide)

/-- `A2:delete`: `N = [1, 3, 4, 5, 6, 7, 8]`, deleted 13. -/
theorem case_9_7_1 : Good 9 7 1 :=
  good_of_blocks [0, 1, 8, 2, 3, 4, 5, 6, 7, 9]
    (sideD9_2_13 ++ (sideC 9).map (·.refl 9)) (by decide)

/-- `A2:delete`: `N = [1, 3, 4, 5, 6, 7, 8]`, deleted 13, 68. -/
theorem case_9_7_2 : Good 9 7 2 :=
  good_of_blocks [0, 1, 8, 2, 5, 6, 3, 7, 4, 9]
    (sideD9_2_13 ++ sideD9_none_13.map (·.refl 9)) (by decide)

/-- `A2:delete`: `N = [1, 3, 4, 5, 6, 7, 8]`, deleted 13, 68, 57. -/
theorem case_9_7_3 : Good 9 7 3 :=
  good_of_blocks [0, 1, 8, 2, 7, 5, 3, 6, 4, 9]
    (sideD9_2_13 ++ sideD9_none_13_24.map (·.refl 9)) (by decide)

/-- `A2:nearsix`: `N = [1, 2, 3, 4, 5, 6, 7, 8]`. -/
theorem case_9_8_0 : Good 9 8 0 :=
  good_of_blocks [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    (sideC 9 ++ (sideC 9).map (·.refl 9)) (by decide)

/-- `A2:delete`: `N = [1, 2, 3, 4, 5, 6, 7, 8]`, deleted 13. -/
theorem case_9_8_1 : Good 9 8 1 :=
  good_of_blocks [0, 1, 3, 2, 4, 5, 6, 7, 8, 9]
    (sideD9_none_13 ++ (sideC 9).map (·.refl 9)) (by decide)

/-- `A2:delete`: `N = [1, 2, 3, 4, 5, 6, 7, 8]`, deleted 13, 68. -/
theorem case_9_8_2 : Good 9 8 2 :=
  good_of_blocks [0, 1, 5, 2, 6, 7, 3, 8, 4, 9]
    (sideD9_none_13 ++ sideD9_none_13.map (·.refl 9)) (by decide)

/-- `A2:delete`: `N = [1, 2, 3, 4, 5, 6, 7, 8]`, deleted 13, 24, 68. -/
theorem case_9_8_3 : Good 9 8 3 :=
  good_of_blocks [0, 1, 3, 2, 4, 7, 5, 8, 6, 9]
    (sideD9_none_13_24 ++ sideD9_none_13.map (·.refl 9)) (by decide)

/-- `A2:delete`: `N = [1, 2, 3, 4, 5, 6, 7, 8]`, deleted 13, 24, 68, 57. -/
theorem case_9_8_4 : Good 9 8 4 :=
  good_of_blocks [0, 1, 3, 2, 4, 7, 5, 8, 6, 9]
    (sideD9_none_13_24 ++ sideD9_none_13_24.map (·.refl 9)) (by decide)

end Eppdc.Short
