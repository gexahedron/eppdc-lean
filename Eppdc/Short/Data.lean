module

public import Eppdc.Short.Groups

/-!
# The other blocks and the sides of Section `s:shortclique`

Generated from the tables of the paper.  A side is the list of the blocks of which it is the
product.  `sideC`, `sideF`, `sideFplus` are `C_m`, `F_m`, `F_m⁺`; the sides `P_m(N)`, `D_m(O; J)` and
`Q_m(Y)` are `sideP…`, `sideD…` and `sideQ…`.
-/

@[expose] public section

namespace Eppdc.Short

/-- The outer block (`A1:common`): `L₀ = 0` and `(L₁, L₂) = (1, 210)` or `(10, 21)`. -/
def outer : Block where
  opts := [
    neg [[0], [1], [2, 1, 0]],
    neg [[0], [1, 0], [2, 1]]]
  links := [(0, 1)]

/-- `B₁₀` at the starts 3, 4 (`lcl:base`). -/
def bTen34 : Block where
  opts := [
    neg [[3, 2, 0, 1], [4, 0, 3, 1, 2]],
    neg [[3, 1, 0, 2], [4, 0, 3, 2, 1]]]
  links := [(1, 2)]

/-- `B₁₀` at 5, 6. -/
def bTen56 : Block where
  opts := [
    neg [[5, 0, 3, 1, 4, 2], [6, 0, 2, 4, 1, 5, 3]],
    neg [[5, 1, 4, 2, 0, 3], [6, 0, 5, 3, 1, 4, 2]]]
  links := [(2, 3)]

/-- `B₁₀` at 7, 8, 9. -/
def bTen789 : Block where
  opts := [
    neg [[7, 1, 6, 0, 4, 3, 2, 5], [8, 0, 7, 1, 6, 2, 5, 4, 3], [9, 0, 8, 1, 5, 3, 6, 2, 7, 4]],
    neg [[7, 1, 5, 2, 6, 0, 4, 3], [8, 0, 7, 1, 6, 2, 3, 4, 5], [9, 0, 8, 1, 6, 3, 5, 2, 7, 4]],
    neg [[7, 1, 5, 2, 3, 6, 0, 4], [8, 0, 7, 1, 6, 2, 5, 4, 3], [9, 0, 8, 1, 6, 2, 7, 4, 3, 5]],
    neg [[7, 1, 6, 0, 4, 5, 2, 3], [8, 0, 7, 1, 5, 2, 6, 3, 4], [9, 0, 8, 1, 6, 2, 7, 4, 3, 5]]]
  links := [(3, 4), (4, 5)]

/-- `B₁₂` at 3, 4 (`lcl:base`). -/
def bTwelve34 : Block where
  opts := [
    neg [[3, 1], [4, 1, 2]],
    neg [[3, 1, 2], [4, 1]]]
  links := [(1, 2)]

/-- `B₁₂` at 5, 6. -/
def bTwelve56 : Block where
  opts := [
    neg [[5, 1, 3, 2], [6, 1, 4, 2, 3]],
    neg [[5, 1, 4, 2, 3], [6, 1, 3, 2]]]
  links := [(2, 3)]

/-- `B₁₂` at 7, 8. -/
def bTwelve78 : Block where
  opts := [
    neg [[7, 1, 6, 2, 5, 4, 3], [8, 1, 5, 3, 6, 2, 4]],
    neg [[7, 1, 5, 2, 6, 3, 4], [8, 1, 6, 2, 4, 5, 3]]]
  links := [(3, 4)]

/-- `B₁₂` at 9, 10, 11. -/
def bTwelve91011 : Block where
  opts := [
    neg [[9, 1, 8, 2, 7, 3, 5, 6, 4], [10, 1, 7, 2, 9, 3, 4, 5], [11, 1, 10, 2, 5, 8, 3, 7, 4, 6]],
    neg [[9, 1, 8, 2, 7, 3, 4, 6, 5], [10, 1, 7, 2, 9, 3, 8, 5, 4], [11, 1, 10, 2, 5, 3, 7, 4, 6]],
    neg [[9, 1, 7, 2, 8, 3, 5, 6, 4], [10, 1, 8, 5, 2, 9, 3, 7, 4, 6], [11, 1, 10, 2, 7, 3, 4, 5]],
    neg [[9, 1, 8, 2, 5, 3, 7, 4, 6], [10, 1, 7, 2, 9, 3, 8, 5, 6, 4], [11, 1, 10, 2, 7, 3, 4, 5]]]
  links := [(4, 5), (5, 6)]

/-- `B₁₂(67, ∅)` at 7, 8 (`lcl:twelve`). -/
def bTwelve78_67 : Block where
  opts := [
    neg [[7, 2, 6, 1, 5, 4, 3], [8, 1, 7, 0, 6, 3, 5, 2, 4]],
    neg [[7, 1, 5, 2, 6, 3, 4], [8, 1, 6, 0, 7, 2, 4, 5, 3]]]
  links := [(3, 4)]

/-- `B₁₂(67, ∅)` at 9, 10, 11. -/
def bTwelve91011_67 : Block where
  opts := [
    neg [[9, 1, 8, 3, 7, 2, 6, 5, 4], [10, 1, 7, 0, 6, 4, 3, 9, 2, 8, 5],
        [11, 1, 10, 2, 5, 3, 7, 4, 6]],
    neg [[9, 1, 8, 3, 7, 2, 6, 4, 5], [10, 1, 7, 3, 9, 2, 8, 5, 6, 4],
        [11, 1, 10, 2, 5, 3, 4, 7, 0, 6]],
    neg [[9, 1, 7, 2, 8, 3, 5, 6, 4], [10, 1, 8, 5, 2, 9, 3, 7, 4, 6],
        [11, 1, 10, 2, 6, 0, 7, 3, 4, 5]],
    neg [[9, 1, 8, 2, 5, 3, 7, 4, 6], [10, 1, 7, 2, 9, 3, 8, 5, 6, 4],
        [11, 1, 10, 2, 6, 0, 7, 3, 4, 5]]]
  links := [(4, 5), (5, 6)]

/-- `B₁₂(678, ∅)` at 7, 8. -/
def bTwelve78_678 : Block where
  opts := [
    neg [[7, 1, 6, 2, 5, 4, 3], [8, 0, 6, 3, 5, 1, 7, 2, 4]],
    neg [[7, 1, 5, 2, 6, 3, 4], [8, 0, 6, 1, 7, 2, 4, 5, 3]]]
  links := [(3, 4)]

/-- `B₁₂(678, ∅)` at 9, 10, 11. -/
def bTwelve91011_678 : Block where
  opts := [
    neg [[9, 1, 8, 5, 6, 2, 7, 3, 4], [10, 1, 8, 2, 9, 3, 7, 0, 6, 4, 5],
        [11, 1, 10, 2, 5, 3, 8, 0, 7, 4, 6]],
    neg [[9, 1, 8, 3, 7, 2, 6, 4, 5], [10, 1, 8, 2, 9, 3, 5, 6, 0, 7, 4],
        [11, 1, 10, 2, 5, 8, 0, 7, 3, 4, 6]],
    neg [[9, 1, 8, 2, 7, 3, 5, 6, 4], [10, 1, 8, 0, 7, 3, 9, 2, 5, 4, 6],
        [11, 1, 10, 2, 6, 0, 7, 4, 3, 8, 5]],
    neg [[9, 1, 8, 2, 7, 3, 5, 4, 6], [10, 1, 8, 0, 7, 3, 9, 2, 5, 6, 4],
        [11, 1, 10, 2, 6, 0, 7, 4, 3, 8, 5]]]
  links := [(4, 5), (5, 6)]

/-- `B₁₂(678, {17})` at 7, 8. -/
def bTwelve78_678_17 : Block where
  opts := [
    neg [[7, 0, 6, 1, 5, 2, 4, 3], [8, 0, 6, 2, 5, 3, 4]],
    neg [[7, 0, 6, 2, 5, 3, 4], [8, 0, 6, 1, 5, 2, 4, 3]]]
  links := [(3, 4)]

/-- `B₁₂(678, {17})` at 9, 10, 11. -/
def bTwelve91011_678_17 : Block where
  opts := [
    neg [[9, 1, 8, 2, 6, 5, 3, 7, 4], [10, 1, 8, 0, 7, 2, 9, 3, 6, 4, 5],
        [11, 1, 10, 2, 7, 3, 8, 5, 4, 6]],
    neg [[9, 1, 8, 2, 7, 3, 6, 4, 5], [10, 1, 8, 5, 6, 2, 9, 3, 7, 4],
        [11, 1, 10, 2, 7, 0, 8, 3, 5, 4, 6]],
    neg [[9, 1, 8, 2, 7, 3, 6, 5, 4], [10, 1, 8, 0, 7, 2, 9, 3, 5, 4, 6],
        [11, 1, 10, 2, 6, 4, 7, 3, 8, 5]],
    neg [[9, 1, 8, 2, 7, 3, 5, 4, 6], [10, 1, 8, 0, 7, 2, 9, 3, 6, 5, 4],
        [11, 1, 10, 2, 6, 4, 7, 3, 8, 5]]]
  links := [(4, 5), (5, 6)]

/-- `B₁₀(0, {35})` at 3, 4 (`lcl:ten`). -/
def bTen34_35 : Block where
  opts := [
    neg [[3, 2, 0, 1], [4, 0, 3, 1, 2]],
    neg [[3, 0, 1, 2], [4, 0, 2, 3, 1]]]
  links := [(1, 2)]

/-- `B₁₀(0, {35})` at 5, 6. -/
def bTen56_35 : Block where
  opts := [
    neg [[5, 1, 4, 3, 0, 2], [6, 0, 5, 2, 4, 1, 3]],
    neg [[5, 0, 2, 4, 1, 3], [6, 0, 3, 4, 1, 5, 2]]]
  links := [(2, 3)]

/-- `B₁₀(0, {35})` at 7, 8, 9. -/
def bTen789_35 : Block where
  opts := [
    neg [[7, 1, 6, 0, 4, 2, 3], [8, 0, 7, 1, 5, 2, 6, 3, 4], [9, 0, 8, 1, 6, 2, 7, 4, 5]],
    neg [[7, 1, 5, 2, 3, 6, 0, 4], [8, 0, 7, 1, 6, 2, 4, 3], [9, 0, 8, 1, 6, 2, 7, 4, 5]],
    neg [[7, 1, 5, 2, 4, 0, 6, 3], [8, 0, 7, 1, 6, 2, 3, 4, 5], [9, 0, 8, 1, 6, 2, 7, 4]],
    neg [[7, 1, 6, 0, 4, 3, 2, 5], [8, 0, 7, 1, 5, 4, 2, 6, 3], [9, 0, 8, 1, 6, 2, 7, 4]]]
  links := [(3, 4), (4, 5)]

/-- The last group of `C₆` (`A2:tab-near`). -/
def nearSix : Block where
  opts := [
    neg [[5, 0, 3, 1, 4, 2], [6, 1, 5, 2, 0, 4, 3]],
    neg [[5, 1, 4, 2, 0, 3], [6, 1, 3, 4, 0, 5, 2]]]
  links := [(2, 3)]

/-- The last group of `C₇`. -/
def nearSeven : Block where
  opts := [
    neg [[5, 3, 1, 4, 0, 2], [6, 0, 5, 1, 4, 2, 3], [7, 1, 6, 2, 5, 0, 3, 4]],
    neg [[5, 0, 2, 4, 1, 3], [6, 0, 5, 1, 4, 3, 2], [7, 1, 6, 2, 5, 3, 0, 4]],
    neg [[5, 0, 3, 1, 4, 2], [6, 0, 2, 3, 5, 1, 4], [7, 1, 6, 2, 5, 0, 4, 3]],
    neg [[5, 0, 2, 3, 1, 4], [6, 1, 5, 0, 3, 4, 2], [7, 1, 4, 0, 6, 2, 5, 3]]]
  links := [(2, 3), (3, 4)]

/-- The last group of `C₈`. -/
def nearEight : Block where
  opts := [
    neg [[7, 0, 4, 5, 1, 6, 2, 3], [8, 1, 7, 2, 5, 0, 6, 3, 4]],
    neg [[7, 1, 6, 0, 5, 2, 3, 4], [8, 1, 5, 4, 0, 7, 2, 6, 3]]]
  links := [(3, 4)]

/-- The last group of `C₉`. -/
def nearNine : Block where
  opts := [
    neg [[7, 1, 5, 2, 6, 0, 4, 3], [8, 0, 7, 1, 6, 3, 2, 5, 4], [9, 1, 8, 3, 4, 6, 2, 7, 0, 5]],
    neg [[7, 1, 5, 0, 6, 2, 3, 4], [8, 0, 7, 1, 6, 2, 5, 4, 3], [9, 1, 8, 3, 6, 4, 0, 7, 2, 5]],
    neg [[7, 1, 5, 2, 6, 0, 4, 3], [8, 0, 7, 1, 6, 4, 3, 2, 5], [9, 1, 8, 3, 6, 2, 7, 0, 5, 4]],
    neg [[7, 1, 6, 2, 3, 4, 0, 5], [8, 1, 7, 0, 6, 2, 5, 4, 3], [9, 1, 5, 2, 7, 0, 8, 3, 6, 4]]]
  links := [(3, 4), (4, 5)]

/-- The word `L₁₀` of `C₁₀`. -/
def nearTen : Block where
  opts := [
    neg [[10, 1, 9, 2, 8, 3, 7, 0, 5, 4, 6]]]
  links := []

/-- `R₁, R₀` of `F₆⁺` (`A2:tab-right`). -/
def rightSix : Block where
  opts := [
    pos [[1, 4, 6, 2, 5, 3], [0, 1, 6, 3, 2, 4]],
    pos [[1, 6, 3, 5, 2, 4], [0, 1, 4, 6, 2, 3]]]
  links := [(3, 4)]

/-- `R₂` of `F₇⁺`. -/
def rightSeven2 : Block where
  opts := [
    pos [[2, 5, 7, 4, 6, 3]]]
  links := []

/-- `R₁, R₀` of `F₇⁺`. -/
def rightSeven : Block where
  opts := [
    pos [[1, 7, 2, 6, 3, 5, 4], [0, 1, 7, 3, 4, 2, 5]],
    pos [[1, 7, 2, 6, 3, 4, 5], [0, 1, 7, 3, 5, 2, 4]]]
  links := [(4, 5)]

/-- `R₁, R₀` of `F₈⁺`. -/
def rightEight : Block where
  opts := [
    pos [[1, 6, 5, 2, 7, 3, 8, 4], [0, 1, 8, 2, 6, 3, 4, 5]],
    pos [[1, 6, 2, 7, 3, 8, 4, 5], [0, 1, 8, 2, 5, 6, 3, 4]]]
  links := [(4, 5)]

/-- `R₂` of `F₉⁺`. -/
def rightNine2 : Block where
  opts := [
    pos [[2, 7, 6, 5, 9, 3, 8, 4]]]
  links := []

/-- `R₁, R₀` of `F₉⁺`. -/
def rightNine : Block where
  opts := [
    pos [[1, 7, 3, 8, 2, 9, 4, 6, 5], [0, 1, 9, 2, 5, 4, 7, 3, 6]],
    pos [[1, 9, 2, 8, 3, 7, 4, 5, 6], [0, 1, 7, 3, 6, 4, 9, 2, 5]]]
  links := [(5, 6)]

/-- `R₀` of `F₁₀⁺`. -/
def rightTen : Block where
  opts := [
    pos [[0, 1, 7, 2, 8, 3, 10, 5, 6, 4]]]
  links := []

/-- `R₁, R₀` of `F₁₁⁺`. -/
def rightEleven : Block where
  opts := [
    pos [[1, 9, 3, 10, 2, 8, 4, 11, 6, 7, 5], [0, 1, 11, 2, 9, 4, 8, 3, 6, 5, 7]]]
  links := []

/-- Inner arms for `m = 4`, `d = 3` (`A2:tab-n4`). -/
def innerNearFour : Block where
  opts := [
    signed [false, false, true, true] [[3, 0, 2, 1], [4, 1, 3, 0, 2], [1, 3, 4, 2],
        [0, 1, 4, 2, 3]],
    signed [false, false, true, true] [[3, 2, 0, 1], [4, 1, 3, 0, 2], [1, 2, 4, 3],
        [0, 3, 1, 4, 2]],
    signed [false, false, true, true] [[3, 0, 1, 2], [4, 2, 0, 3, 1], [1, 4, 3, 2],
        [0, 2, 4, 1, 3]],
    signed [false, false, true, true] [[3, 1, 0, 2], [4, 2, 0, 3, 1], [1, 4, 2, 3],
        [0, 3, 4, 1, 2]]]
  links := [(1, 2), (2, 3)]

/-- Inner arms for `m = 5`, `d = 4` (`A2:tab-n5`). -/
def innerNearFive : Block where
  opts := [
    signed [false, false, false, true, true, true] [[3, 2, 0, 1], [4, 0, 3, 1, 2],
        [5, 3, 1, 4, 0, 2], [2, 4, 5, 3], [1, 5, 2, 4, 3], [0, 3, 2, 5, 1, 4]],
    signed [false, false, false, true, true, true] [[3, 2, 0, 1], [4, 1, 3, 0, 2],
        [5, 1, 4, 0, 3, 2], [2, 5, 3, 4], [1, 2, 4, 5, 3], [0, 4, 2, 5, 1, 3]],
    signed [false, false, false, true, true, true] [[3, 2, 0, 1], [4, 0, 3, 1, 2],
        [5, 2, 0, 4, 1, 3], [2, 4, 5, 3], [1, 5, 3, 4, 2], [0, 3, 2, 5, 1, 4]],
    signed [false, false, false, true, true, true] [[3, 2, 0, 1], [4, 1, 3, 0, 2],
        [5, 2, 1, 4, 0, 3], [2, 3, 5, 4], [1, 5, 3, 4, 2], [0, 4, 2, 5, 1, 3]],
    signed [false, false, false, true, true, true] [[3, 1, 0, 2], [4, 0, 2, 3, 1],
        [5, 1, 4, 0, 3, 2], [2, 4, 5, 3], [1, 5, 2, 4, 3], [0, 3, 5, 2, 1, 4]],
    signed [false, false, false, true, true, true] [[3, 1, 0, 2], [4, 2, 0, 3, 1],
        [5, 1, 4, 0, 3, 2], [2, 3, 5, 4], [1, 5, 2, 4, 3], [0, 4, 1, 2, 5, 3]],
    signed [false, false, false, true, true, true] [[3, 1, 0, 2], [4, 0, 2, 3, 1],
        [5, 1, 2, 4, 0, 3], [2, 4, 5, 3], [1, 4, 3, 5, 2], [0, 3, 2, 5, 1, 4]],
    signed [false, false, false, true, true, true] [[3, 1, 0, 2], [4, 2, 0, 3, 1],
        [5, 1, 2, 4, 0, 3], [2, 3, 5, 4], [1, 4, 3, 5, 2], [0, 4, 1, 5, 2, 3]]]
  links := [(1, 2), (2, 3), (3, 4)]

/-- Inner arms for `m = 4`, `N = {1}` (`A2:tab-41`). -/
def innerFourOne : Block where
  opts := [
    signed [false, true, true, false] [[3, 1], [1, 4, 2], [0, 1, 4, 2, 3], [4, 3, 1, 2]],
    signed [false, true, true, false] [[3, 1], [1, 4, 2, 3], [0, 1, 4, 2], [4, 3, 1, 2]],
    signed [false, true, true, false] [[3, 1, 2], [1, 4, 2], [0, 1, 4, 3], [4, 2, 3, 1]],
    signed [false, true, true, false] [[3, 1, 2], [1, 4, 3], [0, 1, 4, 2], [4, 2, 3, 1]]]
  links := [(1, 2), (2, 3)]

/-- Inner arms for `m = 5`, `N = {1, 2}` (`A2:tab-52`). -/
def innerFiveTwo : Block where
  opts := [
    signed [false, true, false, true, false, true] [[3, 1, 2], [2, 5, 3], [4, 3, 1, 0, 2],
        [1, 5, 4, 2, 3], [5, 3, 2, 4, 1], [0, 2, 5, 1, 4]],
    signed [false, true, false, true, false, true] [[3, 1, 2], [2, 5, 4, 3], [4, 1, 3, 2],
        [1, 4, 2, 5, 3], [5, 1, 0, 2, 4], [0, 2, 3, 5, 1]],
    signed [false, true, false, true, false, true] [[3, 1, 2], [2, 5, 4, 3], [4, 2, 0, 1, 3],
        [1, 5, 3, 2], [5, 3, 2, 4, 1], [0, 2, 5, 1, 4]],
    signed [false, true, false, true, false, true] [[3, 1, 2], [2, 5, 3], [4, 1, 0, 2, 3],
        [1, 5, 4, 2], [5, 2, 3, 1, 4], [0, 2, 4, 3, 5, 1]],
    signed [false, true, false, true, false, true] [[3, 1, 2], [2, 5, 4], [4, 3, 1, 0, 2],
        [1, 5, 2, 3], [5, 3, 2, 4, 1], [0, 2, 4, 1, 5, 3]],
    signed [false, true, false, true, false, true] [[3, 1, 2], [2, 5, 4], [4, 3, 1, 0, 2],
        [1, 4, 2, 5, 3], [5, 1, 4, 2, 3], [0, 2, 3, 5, 1]],
    signed [false, true, false, true, false, true] [[3, 1, 2], [2, 5, 4], [4, 2, 0, 1, 3],
        [1, 5, 3, 2], [5, 3, 2, 4, 1], [0, 2, 5, 1, 4, 3]],
    signed [false, true, false, true, false, true] [[3, 1, 2], [2, 5, 4], [4, 2, 0, 1, 3],
        [1, 5, 3, 2], [5, 1, 4, 2, 3], [0, 2, 5, 3, 4, 1]]]
  links := [(1, 2), (2, 3), (3, 4)]

/-- Inner arms for `m = 5`, `N = {1, 2, 3}` (`A2:tab-53`). -/
def innerFiveThree : Block where
  opts := [
    signed [true, false, false, true, false, true] [[2, 5, 4, 3], [3, 1, 2], [4, 1, 3, 0, 2],
        [1, 5, 3, 2, 4], [5, 3, 0, 2, 4, 1], [0, 1, 5, 2, 3]],
    signed [true, false, false, true, false, true] [[2, 5, 4, 3], [3, 1, 2], [4, 1, 3, 0, 2],
        [1, 5, 3, 2, 4], [5, 2, 4, 1, 0, 3], [0, 2, 3, 5, 1]],
    signed [true, false, false, true, false, true] [[2, 5, 4, 3], [3, 1, 2], [4, 1, 0, 2, 3],
        [1, 5, 3, 2, 4], [5, 3, 0, 2, 4, 1], [0, 3, 1, 5, 2]],
    signed [true, false, false, true, false, true] [[2, 5, 4, 3], [3, 1, 2], [4, 1, 0, 2, 3],
        [1, 5, 3, 2, 4], [5, 1, 3, 0, 2], [0, 3, 5, 2, 4, 1]],
    signed [true, false, false, true, false, true] [[2, 5, 3, 4], [3, 1, 2], [4, 1, 3, 0, 2],
        [1, 5, 4, 2, 3], [5, 3, 0, 2, 4, 1], [0, 1, 5, 2, 3]],
    signed [true, false, false, true, false, true] [[2, 5, 3, 4], [3, 1, 2], [4, 1, 3, 0, 2],
        [1, 5, 4, 2, 3], [5, 2, 4, 1, 0, 3], [0, 2, 3, 5, 1]],
    signed [true, false, false, true, false, true] [[2, 5, 3, 4], [3, 1, 2], [4, 1, 0, 2, 3],
        [1, 5, 4, 2, 3], [5, 3, 0, 2, 4, 1], [0, 3, 1, 5, 2]],
    signed [true, false, false, true, false, true] [[2, 5, 3, 4], [3, 1, 2], [4, 1, 0, 2, 3],
        [1, 5, 4, 2, 3], [5, 1, 3, 0, 2], [0, 3, 5, 2, 4, 1]]]
  links := [(1, 2), (2, 3), (3, 4)]

/-- `R₂` for `m = 5`, `N = {1}`. -/
def innerFiveOne2 : Block where
  opts := [
    pos [[2, 5, 3]]]
  links := []

/-- The block `T` on `5⁻, 1⁺, 0⁺` for `m = 5`, `N = {1}`. -/
def innerFiveOne : Block where
  opts := [
    signed [false, true, true] [[5, 1, 4, 3, 2], [1, 3, 5, 2, 4], [0, 1, 5, 4, 2, 3]],
    signed [false, true, true] [[5, 1, 4, 3, 2], [1, 5, 4, 2, 3], [0, 1, 3, 5, 2, 4]],
    signed [false, true, true] [[5, 1, 4, 2, 3], [1, 3, 5, 2, 4], [0, 1, 5, 4, 3, 2]],
    signed [false, true, true] [[5, 1, 4, 2, 3], [1, 5, 4, 3, 2], [0, 1, 3, 5, 2, 4]],
    signed [false, true, true] [[5, 1, 3, 2, 4], [1, 4, 3, 5, 2], [0, 1, 5, 4, 2, 3]],
    signed [false, true, true] [[5, 1, 3, 2, 4], [1, 5, 4, 2, 3], [0, 1, 4, 3, 5, 2]]]
  links := [(2, 3), (3, 4)]

/-- The arms outside the outer block for `m = 4`, `N = {1, 3}` (`A2:tab-42`). -/
def innerFourTwo : Block where
  opts := [
    signed [true, true, true, false, true, false, true] [[0, 3, 2, 4, 1], [1, 3, 2], [2, 4, 3],
        [3, 1, 2], [3, 4], [4, 1, 0, 3], [4]],
    signed [true, true, true, false, true, false, true] [[0, 3, 2, 4, 1], [1, 3, 4, 2], [2, 3, 4],
        [3, 1, 2], [3], [4, 1, 0, 3], [4]],
    signed [true, true, true, false, true, false, true] [[0, 3, 1], [1, 4, 2, 3], [2, 4, 3],
        [3, 0, 1, 2], [3, 4], [4, 1, 3, 2], [4]],
    signed [true, true, true, false, true, false, true] [[0, 3, 2, 4, 1], [1, 3, 4], [2, 4, 3],
        [3, 1, 2], [3], [4, 1, 0, 3, 2], [4]],
    signed [true, true, true, false, true, false, true] [[0, 3, 1, 4, 2], [1, 3, 2], [2, 4, 3],
        [3, 2, 1], [3, 4], [4, 1, 0, 3], [4]],
    signed [true, true, true, false, true, false, true] [[0, 3, 1, 4, 2], [1, 3, 4, 2], [2, 3, 4],
        [3, 2, 1], [3], [4, 1, 0, 3], [4]],
    signed [true, true, true, false, true, false, true] [[0, 3, 1, 2], [1, 4, 2, 3], [2, 4, 3],
        [3, 0, 1], [3, 4], [4, 1, 3, 2], [4]],
    signed [true, true, true, false, true, false, true] [[0, 3, 1, 4, 2], [1, 4, 2, 3], [2, 3, 4],
        [3, 1], [3], [4, 3, 0, 1, 2], [4]]]
  links := [(3, 4)]

/-- `B₁₂` at 9, 10, 11 with `0` inserted between `1` and `10` on `L₁₁` (`A2:contacts`). -/
def bTwelve91011_A : Block where
  opts := [
    neg [[9, 1, 8, 2, 7, 3, 5, 6, 4], [10, 1, 7, 2, 9, 3, 4, 5],
        [11, 1, 0, 10, 2, 5, 8, 3, 7, 4, 6]],
    neg [[9, 1, 8, 2, 7, 3, 4, 6, 5], [10, 1, 7, 2, 9, 3, 8, 5, 4],
        [11, 1, 0, 10, 2, 5, 3, 7, 4, 6]],
    neg [[9, 1, 7, 2, 8, 3, 5, 6, 4], [10, 1, 8, 5, 2, 9, 3, 7, 4, 6],
        [11, 1, 0, 10, 2, 7, 3, 4, 5]],
    neg [[9, 1, 8, 2, 5, 3, 7, 4, 6], [10, 1, 7, 2, 9, 3, 8, 5, 6, 4],
        [11, 1, 0, 10, 2, 7, 3, 4, 5]]]
  links := [(4, 5), (5, 6)]

/-- `R₁, R₀` of `F₁₁⁺` with `10` inserted between `0` and `1` on `R₀` (`A2:contacts`). -/
def rightEleven_A : Block where
  opts := [
    pos [[1, 9, 3, 10, 2, 8, 4, 11, 6, 7, 5], [0, 10, 1, 11, 2, 9, 4, 8, 3, 6, 5, 7]]]
  links := []

/-- `L₀ = 0` and `L₁ = 1`. -/
def lowFixed : Block where
  opts := [
    neg [[0], [1]]]
  links := []

/-- `(L₂, L₃)` of `lcl:small` (i). -/
def low23_two : Block where
  opts := [
    neg [[2], [3, 2, 1]],
    neg [[2, 1], [3, 2]]]
  links := [(1, 2)]

/-- `(L₂, L₃)` of `lcl:small` (ii). -/
def low23_three : Block where
  opts := [
    neg [[2], [3, 2, 0, 1]],
    neg [[2, 0, 1], [3, 2]]]
  links := [(1, 2)]

/-- `L₄, L₅, L₆` of `lcl:small` (i): one option for every bijection to `0, 2, 3`. -/
def low456_two : Block where
  opts := [
    neg [[4, 1, 0, 3], [5, 1, 2], [6, 1, 4, 2, 3, 0]],
    neg [[4, 1, 0, 3], [5, 1, 4, 2, 3, 0], [6, 1, 2]],
    neg [[4, 1, 2], [5, 1, 0, 3], [6, 1, 4, 2, 3, 0]],
    neg [[4, 1, 2, 3, 0], [5, 1, 0, 3], [6, 1, 4, 2]],
    neg [[4, 1, 2], [5, 1, 4, 2, 3, 0], [6, 1, 0, 3]],
    neg [[4, 1, 2, 3, 0], [5, 1, 4, 2], [6, 1, 0, 3]]]
  links := [(0, 2), (2, 3)]

/-- `L₄, L₅, L₆` of `lcl:small` (ii). -/
def low456_three : Block where
  opts := [
    neg [[4, 1, 2, 0, 3], [5, 1, 2], [6, 1, 4, 2, 3, 0]],
    neg [[4, 1, 2, 0, 3], [5, 1, 4, 2, 3, 0], [6, 1, 2]],
    neg [[4, 1, 2], [5, 1, 2, 0, 3], [6, 1, 4, 2, 3, 0]],
    neg [[4, 1, 2, 3, 0], [5, 1, 2, 0, 3], [6, 1, 4, 2]],
    neg [[4, 1, 2], [5, 1, 4, 2, 3, 0], [6, 1, 2, 0, 3]],
    neg [[4, 1, 2, 3, 0], [5, 1, 4, 2], [6, 1, 2, 0, 3]]]
  links := [(0, 2), (2, 3)]

/-- `L₄, …, L₇` of `A2:sevenlow` for `d = 2`: the choices (ii), (iii), (iv). -/
def seven4567_two : Block where
  opts := [
    neg [[4, 1, 2, 3, 0], [5, 1, 0, 3], [6, 1, 4, 2], [7, 2, 6, 1, 5, 3, 4]],
    neg [[4, 1, 2, 3, 0], [5, 1, 0, 3, 4], [6, 1, 4, 2], [7, 2, 6, 1, 5, 3]],
    neg [[4, 1, 2], [5, 1, 0, 3], [6, 1, 4, 2, 3, 0], [7, 2, 6, 1, 5, 3, 4]],
    neg [[4, 1, 2], [5, 1, 0, 3, 4], [6, 1, 4, 2, 3, 0], [7, 2, 6, 1, 5, 3]],
    neg [[4, 1, 2, 3, 0], [5, 1, 4, 2], [6, 1, 0, 3], [7, 2, 6, 1, 5, 3, 4]],
    neg [[4, 1, 2, 3, 0], [5, 1, 4, 2], [6, 1, 0, 3, 4], [7, 2, 6, 1, 5, 3]],
    neg [[4, 1, 2], [5, 1, 4, 2, 3, 0], [6, 1, 0, 3], [7, 2, 6, 1, 5, 3, 4]],
    neg [[4, 1, 2], [5, 1, 4, 2, 3, 0], [6, 1, 0, 3, 4], [7, 2, 6, 1, 5, 3]]]
  links := [(0, 2), (2, 3), (3, 4)]

/-- `L₄, …, L₇` of `A2:sevenlow` for `d = 3`. -/
def seven4567_three : Block where
  opts := [
    neg [[4, 1, 2, 3, 0], [5, 1, 2, 0, 3], [6, 1, 4, 2], [7, 2, 6, 1, 5, 3, 4]],
    neg [[4, 1, 2, 3, 0], [5, 1, 2, 0, 3, 4], [6, 1, 4, 2], [7, 2, 6, 1, 5, 3]],
    neg [[4, 1, 2], [5, 1, 2, 0, 3], [6, 1, 4, 2, 3, 0], [7, 2, 6, 1, 5, 3, 4]],
    neg [[4, 1, 2], [5, 1, 2, 0, 3, 4], [6, 1, 4, 2, 3, 0], [7, 2, 6, 1, 5, 3]],
    neg [[4, 1, 2, 3, 0], [5, 1, 4, 2], [6, 1, 2, 0, 3], [7, 2, 6, 1, 5, 3, 4]],
    neg [[4, 1, 2, 3, 0], [5, 1, 4, 2], [6, 1, 2, 0, 3, 4], [7, 2, 6, 1, 5, 3]],
    neg [[4, 1, 2], [5, 1, 4, 2, 3, 0], [6, 1, 2, 0, 3], [7, 2, 6, 1, 5, 3, 4]],
    neg [[4, 1, 2], [5, 1, 4, 2, 3, 0], [6, 1, 2, 0, 3, 4], [7, 2, 6, 1, 5, 3]]]
  links := [(0, 2), (2, 3), (3, 4)]

/-- The arms `L₃, …, L₇` of `A2:tab-three`. -/
def sevenThree : Block where
  opts := [
    neg [[3, 0, 2, 1], [4, 0, 2], [5, 1, 4, 0, 3], [6, 1, 0, 5, 3, 2, 4],
        [7, 1, 4, 3, 2, 6, 0, 5]],
    neg [[3, 0, 2], [4, 0, 2, 1], [5, 1, 4, 0, 3], [6, 1, 0, 5, 3, 2, 4],
        [7, 1, 4, 3, 2, 6, 0, 5]],
    neg [[3, 0, 2, 1], [4, 0, 2], [5, 1, 4, 0, 3], [6, 2, 3, 4, 1, 0, 5],
        [7, 1, 6, 0, 5, 3, 2, 4]],
    neg [[3, 0, 2], [4, 0, 2, 1], [5, 1, 4, 0, 3], [6, 2, 3, 4, 1, 0, 5],
        [7, 1, 6, 0, 5, 3, 2, 4]],
    neg [[3, 0, 2, 1], [4, 0, 2], [5, 3, 0, 1, 4], [6, 0, 5, 1, 4, 2, 3],
        [7, 1, 6, 2, 3, 4, 0, 5]],
    neg [[3, 0, 2], [4, 0, 2, 1], [5, 3, 0, 1, 4], [6, 0, 5, 1, 4, 2, 3],
        [7, 1, 6, 2, 3, 4, 0, 5]],
    neg [[3, 0, 2, 1], [4, 0, 3, 2], [5, 0, 1, 4], [6, 0, 2, 3, 4, 1, 5],
        [7, 1, 6, 2, 4, 0, 5, 3]],
    neg [[3, 0, 2], [4, 0, 3, 2, 1], [5, 0, 1, 4], [6, 0, 2, 3, 4, 1, 5],
        [7, 1, 6, 2, 4, 0, 5, 3]]]
  links := [(1, 2), (3, 4), (4, 5)]

/-- `L₀, …, L₃` of `A2:sixlow`, first case, `d = 2`. -/
def sixLow1fix2 : Block where
  opts := [
    neg [[0], [1], [2], [3, 0, 1]]]
  links := []

/-- `L₀, …, L₃` of `A2:sixlow`, first case, `d = 3`. -/
def sixLow1fix3 : Block where
  opts := [
    neg [[0], [1], [2], [3, 2, 0, 1]]]
  links := []

/-- `L₄, L₅, L₆` of `A2:sixlow`, first case, `d = 2`. -/
def sixLow1bij2 : Block where
  opts := [
    neg [[4, 1, 2], [5, 1, 2, 4, 3, 0], [6, 1, 5, 2, 3]],
    neg [[4, 1, 2], [5, 1, 2, 3], [6, 1, 5, 2, 4, 3, 0]],
    neg [[4, 1, 2, 3], [5, 1, 2, 4, 3, 0], [6, 1, 5, 2]],
    neg [[4, 1, 2, 3], [5, 1, 2], [6, 1, 5, 2, 4, 3, 0]]]
  links := [(0, 2), (2, 3)]

/-- `L₄, L₅, L₆` of `A2:sixlow`, first case, `d = 3`. -/
def sixLow1bij3 : Block where
  opts := [
    neg [[4, 1, 2], [5, 1, 2, 4, 3, 0], [6, 1, 5, 2, 0, 3]],
    neg [[4, 1, 2], [5, 1, 2, 0, 3], [6, 1, 5, 2, 4, 3, 0]],
    neg [[4, 1, 2, 0, 3], [5, 1, 2, 4, 3, 0], [6, 1, 5, 2]],
    neg [[4, 1, 2, 0, 3], [5, 1, 2], [6, 1, 5, 2, 4, 3, 0]]]
  links := [(0, 2), (2, 3)]

/-- `L₀, L₁, L₂` of `A2:sixlow`, second case. -/
def sixLow2fix : Block where
  opts := [
    neg [[0], [1], [2, 1]]]
  links := []

/-- Rows 1 and 2 of `A2:sixlow`, `d = 2`. -/
def sixLow2r12_2 : Block where
  opts := [
    neg [[3, 0], [4, 2, 1, 0, 3], [5, 1, 4, 3, 2], [6, 1, 5, 2]],
    neg [[3, 0], [4, 1, 2], [5, 1, 0, 3, 4, 2], [6, 1, 5, 2, 3]]]
  links := [(2, 3)]

/-- Rows 1 and 2 of `A2:sixlow`, `d = 3`. -/
def sixLow2r12_3 : Block where
  opts := [
    neg [[3, 2, 0], [4, 2, 1, 0, 3], [5, 1, 4, 3, 0, 2], [6, 1, 5, 2]],
    neg [[3, 2, 0], [4, 1, 2], [5, 1, 0, 3, 4, 2], [6, 1, 5, 2, 0, 3]]]
  links := [(2, 3)]

/-- Rows 3 and 4 of `A2:sixlow`, `d = 2`. -/
def sixLow2r34_2 : Block where
  opts := [
    neg [[3, 2], [4, 1, 0, 3], [5, 1, 2, 4, 3, 0], [6, 1, 5, 2]],
    neg [[3, 2], [4, 1, 2], [5, 1, 0, 3], [6, 1, 5, 2, 4, 3, 0]]]
  links := []

/-- Rows 3 and 4 of `A2:sixlow`, `d = 3`. -/
def sixLow2r34_3 : Block where
  opts := [
    neg [[3, 0, 2], [4, 1, 0, 2, 3], [5, 1, 2, 4, 3, 0], [6, 1, 5, 2]],
    neg [[3, 0, 2], [4, 1, 2], [5, 1, 0, 2, 3], [6, 1, 5, 2, 4, 3, 0]]]
  links := []

/-- `L₀, L₁` of `A2:sixtwo`, first case. -/
def sixTwo1fix : Block where
  opts := [
    neg [[0], [1, 0]]]
  links := []

/-- `L₂, L₃, L₄` of `A2:sixtwo`, first case. -/
def sixTwo1 : Block where
  opts := [
    neg [[2], [3, 2, 0, 1], [4, 0, 3, 1]],
    neg [[2, 0, 1], [3, 2], [4, 0, 3, 1]],
    neg [[2, 0, 1], [3, 1], [4, 0, 3, 2]]]
  links := [(1, 2)]

/-- `L₀, …, L₄` of `A2:sixtwo`, second case. -/
def sixTwo2fix : Block where
  opts := [
    neg [[0], [1], [2, 0], [3, 0, 1], [4, 0, 1, 3, 2]]]
  links := []

/-- `L₀, …, L₄` of `A2:sixtwo`, third case. -/
def sixTwo3fix : Block where
  opts := [
    neg [[0], [1], [2, 0, 1], [3, 1, 0, 2], [4, 1, 3, 0]]]
  links := []

/-- `L₅, L₆` of `A2:sixtwo`, third case. -/
def sixTwo3 : Block where
  opts := [
    neg [[5, 2, 4, 0, 3], [6, 1, 5, 0, 4, 3, 2]],
    neg [[5, 0, 4, 3, 2], [6, 1, 5, 2, 4, 0, 3]]]
  links := [(2, 3)]

/-- The left sides `C_m`. -/
def sideC : ℕ → List Block
  | 6 => [outer, bTen34, nearSix]
  | 7 => [outer, bTen34, nearSeven]
  | 8 => [outer, bTen34, bTen56, nearEight]
  | 9 => [outer, bTen34, bTen56, nearNine]
  | 10 => [outer, bTen34, bTen56, bTen789, nearTen]
  | _ => []

/-- The left sides `F_m`. -/
def sideF : ℕ → List Block
  | 6 => [outer, group3, group13]
  | 7 => [outer, group1, group35]
  | 8 => [outer, group1, group14, group48]
  | 9 => [outer, group1, group14, group62]
  | 10 => [outer, group1, group14, group77]
  | 11 => [outer, bTwelve34, bTwelve56, bTwelve78, bTwelve91011]
  | _ => []

/-- The right sides `F_m⁺`. -/
def sideFplus : ℕ → List Block
  | 6 => [outer.refl 6, bTen34.refl 6, rightSix]
  | 7 => [outer.refl 7, bTen34.refl 7, rightSeven2, rightSeven]
  | 8 => [outer.refl 8, bTen34.refl 8, bTen56.refl 8, rightEight]
  | 9 => [outer.refl 9, bTen34.refl 9, bTen56.refl 9, rightNine2, rightNine]
  | 10 => [outer.refl 10, bTen34.refl 10, bTen56.refl 10, bTen789.refl 10, rightTen]
  | 11 => [outer.refl 11, bTen34.refl 11, bTen56.refl 11, bTen789.refl 11, rightEleven]
  | _ => []

/-- The left side `P_7(1456)`. -/
def sideP7_1456 : List Block :=
  [outer, group4, group39]

/-- The left side `P_9(145678)`. -/
def sideP9_145678 : List Block :=
  [outer, group4, group26, group67]

/-- The left side `P_7(156)`. -/
def sideP7_156 : List Block :=
  [outer, group1, group38]

/-- The left side `P_9(15678)`. -/
def sideP9_15678 : List Block :=
  [outer, group1, group25, group66]

/-- The left side `P_7(16)`. -/
def sideP7_16 : List Block :=
  [outer, group1, group36]

/-- The left side `P_9(1678)`. -/
def sideP9_1678 : List Block :=
  [outer, group1, group17, group66]

/-- The left side `P_8(134567)`. -/
def sideP8_134567 : List Block :=
  [outer, group8, group24, group53]

/-- The left side `P_9(178)`. -/
def sideP9_178 : List Block :=
  [outer, group1, group20, group63]

/-- The left side `P_8(14567)`. -/
def sideP8_14567 : List Block :=
  [outer, group4, group24, group53]

/-- The left side `P_9(18)`. -/
def sideP9_18 : List Block :=
  [outer, group1, group20, group61]

/-- The left side `P_6(1345)`. -/
def sideP6_1345 : List Block :=
  [outer, group8, group23]

/-- The left side `P_8(1567)`. -/
def sideP8_1567 : List Block :=
  [outer, group1, group25, group52]

/-- The left side `P_10(189)`. -/
def sideP10_189 : List Block :=
  [outer, group1, group14, group79]

/-- The left side `P_6(145)`. -/
def sideP6_145 : List Block :=
  [outer, group4, group23]

/-- The left side `P_8(167)`. -/
def sideP8_167 : List Block :=
  [outer, group1, group17, group52]

/-- The left side `P_10(19)`. -/
def sideP10_19 : List Block :=
  [outer, group1, group14, group78]

/-- The left side `P_6(15)`. -/
def sideP6_15 : List Block :=
  [outer, group3, group16]

/-- The left side `P_8(17)`. -/
def sideP8_17 : List Block :=
  [outer, group1, group14, group51]

/-- The left side `P_7(13456)`. -/
def sideP7_13456 : List Block :=
  [outer, group8, group39]

/-- The left side `P_9(1345678)`. -/
def sideP9_1345678 : List Block :=
  [outer, group8, group26, group67]

/-- The left side `D_6(-; 13)`. -/
def sideD6_none_13 : List Block :=
  [outer, group7, group31]

/-- The left side `D_8(-; 13,24)`. -/
def sideD8_none_13_24 : List Block :=
  [outer, group6, group28, group55]

/-- The left side `D_9(2; 13)`. -/
def sideD9_2_13 : List Block :=
  [outer, group5, group29, group70]

/-- The left side `D_6(2; 13)`. -/
def sideD6_2_13 : List Block :=
  [outer, group5, group27]

/-- The left side `D_8(2; 13)`. -/
def sideD8_2_13 : List Block :=
  [outer, group5, group29, group56]

/-- The left side `D_9(23; 14)`. -/
def sideD9_23_14 : List Block :=
  [outer, group4, group18, group71]

/-- The left side `D_7(-; 13)`. -/
def sideD7_none_13 : List Block :=
  [outer, group7, group41]

/-- The left side `D_8(23; 14)`. -/
def sideD8_23_14 : List Block :=
  [outer, group4, group18, group57]

/-- The left side `D_9(234; 15)`. -/
def sideD9_234_15 : List Block :=
  [outer, group1, group30, group64]

/-- The left side `D_7(2; 13)`. -/
def sideD7_2_13 : List Block :=
  [outer, group5, group40]

/-- The left side `D_8(246; 13)`. -/
def sideD8_246_13 : List Block :=
  [outer, group5, group21, group49]

/-- The left side `D_9(2345; 17)`. -/
def sideD9_2345_17 : List Block :=
  [outer, group1, group17, group65]

/-- The left side `D_7(25; 13)`. -/
def sideD7_25_13 : List Block :=
  [outer, group5, group37]

/-- The left side `D_9(-; 13)`. -/
def sideD9_none_13 : List Block :=
  [outer, group7, group32, group68]

/-- The left side `D_8(-; 13)`. -/
def sideD8_none_13 : List Block :=
  [outer, group7, group32, group54]

/-- The left side `D_9(-; 13,24)`. -/
def sideD9_none_13_24 : List Block :=
  [outer, group6, group28, group69]

/-- The left side `Q_7(3)`. -/
def sideQ7_3 : List Block :=
  [outer, group2, group34]

/-- The left side `Q_9(345)`. -/
def sideQ9_345 : List Block :=
  [outer, group2, group10, group60]

/-- The left side `Q_11(3)`. -/
def sideQ11_3 : List Block :=
  [outer, group2, group22, group47, group80]

/-- The left side `Q_7(45)`. -/
def sideQ7_45 : List Block :=
  [outer, group2, group33]

/-- The left side `Q_9(3456)`. -/
def sideQ9_3456 : List Block :=
  [outer, group2, group9, group59]

/-- The left side `Q_11(34)`. -/
def sideQ11_34 : List Block :=
  [outer, group2, group11, group45, group85]

/-- The left side `Q_8(3)`. -/
def sideQ8_3 : List Block :=
  [outer, group2, group19, group43]

/-- The left side `Q_10(3)`. -/
def sideQ10_3 : List Block :=
  [outer, group2, group22, group73]

/-- The left side `Q_11(345)`. -/
def sideQ11_345 : List Block :=
  [outer, group2, group9, group50, group82]

/-- The left side `Q_8(34)`. -/
def sideQ8_34 : List Block :=
  [outer, group2, group12, group43]

/-- The left side `Q_10(34)`. -/
def sideQ10_34 : List Block :=
  [outer, group2, group11, group75]

/-- The left side `Q_11(3456)`. -/
def sideQ11_3456 : List Block :=
  [outer, group2, group9, group46, group83]

/-- The left side `Q_8(345)`. -/
def sideQ8_345 : List Block :=
  [outer, group2, group10, group44]

/-- The left side `Q_10(345)`. -/
def sideQ10_345 : List Block :=
  [outer, group2, group9, group76]

/-- The left side `Q_11(34567)`. -/
def sideQ11_34567 : List Block :=
  [outer, group2, group9, group42, group84]

/-- The left side `Q_9(3)`. -/
def sideQ9_3 : List Block :=
  [outer, group2, group22, group58]

/-- The left side `Q_10(3456)`. -/
def sideQ10_3456 : List Block :=
  [outer, group2, group9, group74]

/-- The left side `Q_11(345678)`. -/
def sideQ11_345678 : List Block :=
  [outer, group2, group9, group42, group81]

/-- The left side `Q_9(34)`. -/
def sideQ9_34 : List Block :=
  [outer, group2, group15, group58]

/-- The left side `Q_10(34568)`. -/
def sideQ10_34568 : List Block :=
  [outer, group2, group9, group72]

end Eppdc.Short
