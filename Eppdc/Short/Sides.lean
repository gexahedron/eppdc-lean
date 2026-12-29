module

public import Eppdc.Short.GroupTable
public import Eppdc.Short.Tools

/-!
# The inventory rules and the sets of systems of Section `s:shortclique`

* `isLeftSide`, `isRightSide`: Definition `A2:side`.
* `sideC_spec` (`A2:Csides`), `sideF_spec`, `sideP_rule`, `sideD_rule`, `sideQ_rule` (`A2:rules`),
  `sideFplus_spec` (`A2:leafshort`).
* `near_flexibleSet` (`A2:nearsix`), `leaf_flexibleSet` (`A2:leafshort`), `deleteone_flexibleSet`
  (`A2:deleteone`), `fourOne_flexibleSet`, `fiveOne_flexibleSet` (`A2:fourfive` for `N = {1}`).
* `outer_arms`, `fourOne_arms`, `fiveOne_arms`, `leaf_arms`, `near_arms`: the properties of these
  systems stated in the text; those for `d = 1` are used in the third appendix.
-/

@[expose] public section

namespace Eppdc.Short

/-- The number `τ_m(v)` of words at negative starts that end at `v`. -/
def tau (m v : ℕ) : ℕ :=
  (match m with
    | 6 => [2, 2, 2, 1]
    | 7 => [2, 2, 2, 1, 1]
    | 8 => [2, 2, 2, 2, 1]
    | 9 => [2, 2, 2, 2, 1, 1]
    | 10 => [2, 2, 2, 2, 1, 1, 1]
    | 11 => [2, 2, 2, 2, 2, 1, 1]
    | _ => []).getD v 0

/-- `A2:tau`: `τ_m(v) + τ_m(m - v) = 2`. -/
theorem tau_add : ∀ m ∈ List.range' 6 6, ∀ v < m + 1, tau m v + tau m (m - v) = 2 := by decide

/-- The part of the code that records the terminal vertices and the starts of one sign. -/
def sideCode (m : ℕ) (ε : Bool) : ℕ :=
  ((List.range (m + 1)).map fun v => (if ε then 2 - tau m v else tau m v) * 1024 ^ (144 + v) +
    1024 ^ (156 + (2 * v + ε.toNat))).sum

/-- The inventory of a list of blocks as a number. -/
def pairInv (Bs : List Block) : ℕ := (Bs.map fun B => invCode (B.opts.headD [])).sum

/-- A left side for `m` (Definition `A2:side`), given as a product of blocks: its starts are the
negative starts, `τ_m(v)` words end at `v`, and it connects `{0, …, c}` with `c = ⌈m / 2⌉`. -/
def isLeftSide (m : ℕ) (Bs : List Block) : Bool :=
  Bs.all (okBlock m) && (Bs.map Block.code).sum == pairInv Bs + sideCode m false &&
    (List.range ((m + 1) / 2 + 1)).all (linkedB (Bs.flatMap Block.links) 0)

/-- A right side for `m`: its starts are the positive starts, `2 - τ_m(v)` words end at `v`, and it
connects `{c, …, m}`. -/
def isRightSide (m : ℕ) (Bs : List Block) : Bool :=
  Bs.all (okBlock m) && (Bs.map Block.code).sum == pairInv Bs + sideCode m true &&
    (List.range' ((m + 1) / 2) (m / 2 + 1)).all (linkedB (Bs.flatMap Block.links) m)

/-- The code of a list of pairs. -/
def pairsCode (E : List (ℕ × ℕ)) : ℕ := (E.map fun e => 1024 ^ (12 * e.1 + e.2)).sum

set_option maxRecDepth 100000

/-- **Lemma `A2:Csides`**: `C_m` is a left side with the inventory of `A2:tab-invc`, its reflection
is a right side, and the two inventories contain every pair except `0m` exactly twice. -/
theorem sideC_spec : ∀ r ∈ ([
  (6, [[1, 1, 2, 2, 3, 3, 4, 4, 5], [2, 2, 3, 3, 4, 5, 6], [3, 4, 5], [4]]),
  (7, [[1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6], [2, 2, 3, 3, 4, 4, 5, 6, 7], [3, 3, 4, 5, 6], [4, 5]]),
  (8, [[1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7], [2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8], [3, 3, 4, 4,
     5, 6, 7], [4, 5, 6], [5]]),
  (9, [[1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8], [2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 7, 8, 9],
     [3, 3, 4, 4, 5, 5, 6, 6, 7], [4, 4, 5, 6, 8], [5, 6]]),
  (10, [[1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9], [2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7,
     8, 9, 10], [3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9], [4, 4, 5, 5, 6, 7, 8], [5, 5, 6, 7]])] : List (ℕ × List (List ℕ))),
    (isLeftSide r.1 (sideC r.1) && pairInv (sideC r.1) == rowsCode 0 r.2 &&
      isRightSide r.1 ((sideC r.1).map (·.refl r.1)) &&
      pairInv (sideC r.1) + pairInv ((sideC r.1).map (·.refl r.1)) ==
        2 * pairsCode (((List.range (r.1 + 1)).flatMap fun i => (List.range (r.1 + 1)).map
          fun j => (i, j)).filter fun e => Nat.blt e.1 e.2 && !(e.1 == 0 && e.2 == r.1))) = true := by
  decide

/-- **Lemma `A2:rules`**, the sides `F_m` with the inventories of `A2:tab-invf`. -/
theorem sideF_spec : ∀ r ∈ ([
  (6, [[1], [2, 2, 3, 3, 4, 5, 5, 6], [3, 4, 5], [4]]),
  (7, [[1], [2, 2, 3, 3, 4, 4, 5, 5, 6, 6], [3, 3, 4, 6, 7], [4, 5]]),
  (8, [[1], [2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 7, 8], [3, 3, 4, 4, 5, 6, 7], [4, 5, 6], [5]]),
  (9, [[1], [2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 8, 9], [3, 3, 4, 4, 5, 6, 6, 7, 8], [4, 4, 5, 5,
     6], [5, 7]]),
  (10, [[1], [2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 8, 9, 9, 10], [3, 3, 4, 4, 5, 5, 6, 6, 7, 8,
     9], [4, 4, 5, 5, 6, 7, 7], [5, 5, 6, 7]]),
  (11, [[1], [2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 10, 10, 11], [3, 3, 4, 4, 5, 5, 6, 6,
     7, 7, 8, 9, 10], [4, 4, 5, 5, 6, 7, 7, 8, 9], [5, 5, 6, 6, 7], [6, 8]])] : List (ℕ × List (List ℕ))),
    (isLeftSide r.1 (sideF r.1) && pairInv (sideF r.1) == rowsCode 0 r.2) = true := by
  decide

/-- **Lemma `A2:leafshort`**, the sides `F_m⁺` with the inventories of `A2:tab-invf`. -/
theorem sideFplus_spec : ∀ r ∈ ([
  (6, [[1], [4, 6], [3, 4, 5, 6, 6], [4, 5, 5, 6, 6], [5, 5, 6, 6], [6, 6]]),
  (7, [[1], [7, 7], [4, 5, 5, 6, 7], [4, 5, 6, 6, 7, 7], [5, 5, 6, 6, 7, 7], [6, 6, 7, 7], [7,
     7]]),
  (8, [[1], [6, 8], [5, 6, 7, 8, 8], [4, 5, 6, 7, 7, 8, 8], [5, 6, 6, 7, 7, 8, 8], [6, 6, 7, 7,
     8, 8], [7, 7, 8, 8], [8, 8]]),
  (9, [[1], [7, 9], [5, 7, 8, 9, 9], [6, 7, 7, 8, 8, 9, 9], [5, 6, 6, 7, 8, 8, 9, 9], [6, 6, 7,
     7, 8, 8, 9, 9], [7, 7, 8, 8, 9, 9], [8, 8, 9, 9], [9, 9]]),
  (10, [[1], [7, 10], [7, 8, 9, 10, 10], [6, 8, 8, 9, 9, 10, 10], [6, 7, 8, 8, 9, 9, 10, 10], [6,
     6, 7, 7, 8, 8, 9, 9, 10, 10], [7, 7, 8, 8, 9, 9, 10, 10], [8, 8, 9, 9, 10, 10], [9, 9, 10,
     10], [10, 10]]),
  (11, [[1], [9, 11], [8, 9, 10, 11, 11], [6, 8, 9, 10, 10, 11, 11], [7, 8, 8, 9, 9, 10, 10, 11,
     11], [6, 7, 7, 8, 9, 9, 10, 10, 11, 11], [7, 7, 8, 8, 9, 9, 10, 10, 11, 11], [8, 8, 9, 9,
     10, 10, 11, 11], [9, 9, 10, 10, 11, 11], [10, 10, 11, 11], [11, 11]])] : List (ℕ × List (List ℕ))),
    (isRightSide r.1 (sideFplus r.1) && pairInv (sideFplus r.1) == rowsCode 0 r.2) = true := by
  decide

/-- **Lemma `A2:rules`**: `[P_m(N)] = [C_m] - 2 ∑ ⟨0, x⟩` over `1 ≤ x ≤ m - 1`, `x ∉ N`. -/
theorem sideP_rule : ∀ r ∈ ([
  (7, [1, 4, 5, 6], sideP7_1456),
  (9, [1, 4, 5, 6, 7, 8], sideP9_145678),
  (7, [1, 5, 6], sideP7_156),
  (9, [1, 5, 6, 7, 8], sideP9_15678),
  (7, [1, 6], sideP7_16),
  (9, [1, 6, 7, 8], sideP9_1678),
  (8, [1, 3, 4, 5, 6, 7], sideP8_134567),
  (9, [1, 7, 8], sideP9_178),
  (8, [1, 4, 5, 6, 7], sideP8_14567),
  (9, [1, 8], sideP9_18),
  (6, [1, 3, 4, 5], sideP6_1345),
  (8, [1, 5, 6, 7], sideP8_1567),
  (10, [1, 8, 9], sideP10_189),
  (6, [1, 4, 5], sideP6_145),
  (8, [1, 6, 7], sideP8_167),
  (10, [1, 9], sideP10_19),
  (6, [1, 5], sideP6_15),
  (8, [1, 7], sideP8_17),
  (7, [1, 3, 4, 5, 6], sideP7_13456),
  (9, [1, 3, 4, 5, 6, 7, 8], sideP9_1345678)] : List (ℕ × List ℕ × List Block)),
    (isLeftSide r.1 r.2.2 && pairInv r.2.2 + 2 * pairsCode (((List.range' 1 (r.1 - 1)).filter
      fun x => !r.2.1.elem x).map fun x => (0, x)) == pairInv (sideC r.1)) = true := by
  decide

/-- **Lemma `A2:rules`**: `[D_m(O; J)] = [C_m] - 2 ∑ ⟨0, x⟩ - 2 ∑ e` over `x ∈ O` and `e ∈ J`. -/
theorem sideD_rule : ∀ r ∈ ([
  (6, [], [(1, 3)], sideD6_none_13),
  (8, [], [(1, 3), (2, 4)], sideD8_none_13_24),
  (9, [2], [(1, 3)], sideD9_2_13),
  (6, [2], [(1, 3)], sideD6_2_13),
  (8, [2], [(1, 3)], sideD8_2_13),
  (9, [2, 3], [(1, 4)], sideD9_23_14),
  (7, [], [(1, 3)], sideD7_none_13),
  (8, [2, 3], [(1, 4)], sideD8_23_14),
  (9, [2, 3, 4], [(1, 5)], sideD9_234_15),
  (7, [2], [(1, 3)], sideD7_2_13),
  (8, [2, 4, 6], [(1, 3)], sideD8_246_13),
  (9, [2, 3, 4, 5], [(1, 7)], sideD9_2345_17),
  (7, [2, 5], [(1, 3)], sideD7_25_13),
  (9, [], [(1, 3)], sideD9_none_13),
  (8, [], [(1, 3)], sideD8_none_13),
  (9, [], [(1, 3), (2, 4)], sideD9_none_13_24)] : List (ℕ × List ℕ × List (ℕ × ℕ) × List Block)),
    (isLeftSide r.1 r.2.2.2 && pairInv r.2.2.2 + 2 * pairsCode (r.2.1.map fun x => (0, x)) +
      2 * pairsCode r.2.2.1 == pairInv (sideC r.1)) = true := by
  decide

/-- The sides `Q_m(Y)` of `A2:tab-q`, with `m` and `Y`. -/
def sideQTable : List (ℕ × List ℕ × List Block) := [
  (7, [3], sideQ7_3),
  (9, [3, 4, 5], sideQ9_345),
  (11, [3], sideQ11_3),
  (7, [4, 5], sideQ7_45),
  (9, [3, 4, 5, 6], sideQ9_3456),
  (11, [3, 4], sideQ11_34),
  (8, [3], sideQ8_3),
  (10, [3], sideQ10_3),
  (11, [3, 4, 5], sideQ11_345),
  (8, [3, 4], sideQ8_34),
  (10, [3, 4], sideQ10_34),
  (11, [3, 4, 5, 6], sideQ11_3456),
  (8, [3, 4, 5], sideQ8_345),
  (10, [3, 4, 5], sideQ10_345),
  (11, [3, 4, 5, 6, 7], sideQ11_34567),
  (9, [3], sideQ9_3),
  (10, [3, 4, 5, 6], sideQ10_3456),
  (11, [3, 4, 5, 6, 7, 8], sideQ11_345678),
  (9, [3, 4], sideQ9_34),
  (10, [3, 4, 5, 6, 8], sideQ10_34568)]

/-- **Lemma `A2:rules`**: `[Q_m(Y)] = [F_m] - 2 ∑ ⟨1, y⟩` over `y ∈ Y`. -/
theorem sideQ_rule : ∀ r ∈ sideQTable, (isLeftSide r.1 r.2.2 &&
    pairInv r.2.2 + 2 * pairsCode (r.2.1.map fun y => (1, y)) == pairInv (sideF r.1)) = true := by
  decide

/-! ### The sets of systems -/

/-- The complete graph on `{0, …, m}` without the edge `0m`. -/
def nearAdj (m i j : ℕ) : Bool := !(i == 0 && j == m)

/-- The graph `Λ_m` without the edges `1y`, `y ∈ Y`: `1, …, m` form a complete graph without these
edges, and `0` is a leaf at `1`.  Only pairs with `i < j` are used. -/
def leafAdj (Y : List ℕ) (i j : ℕ) : Bool :=
  if i == 0 then j == 1 else !(i == 1 && Y.elem j)

theorem near_fits : ∀ m ∈ [6, 7, 8, 9], Fits m (nearAdj m) (sideC m ++ (sideC m).map (·.refl m)) ∧
    linkB m (sideC m ++ (sideC m).map (·.refl m)) = true := by decide

/-- **Lemma `A2:nearsix`**: the product of `C_m` and its reflection is a flexible set of systems on
the complete graph without the edge `0m`. -/
theorem near_flexibleSet {m : ℕ} (hm : m ∈ [6, 7, 8, 9]) : FlexibleSet (natOrder m (nearAdj m))
    (productFam m (sideC m ++ (sideC m).map (·.refl m))) :=
  (near_fits m hm).1.flexibleSet (near_fits m hm).2

theorem leaf_fits : ∀ m ∈ [6, 7, 8, 9, 10, 11], Fits m (leafAdj []) (sideF m ++ sideFplus m) ∧
    linkB m (sideF m ++ sideFplus m) = true := by decide

/-- **Lemma `A2:leafshort`**: the product of `F_m` and `F_m⁺` is a flexible set of systems on
`Λ_m`. -/
theorem leaf_flexibleSet {m : ℕ} (hm : m ∈ [6, 7, 8, 9, 10, 11]) :
    FlexibleSet (natOrder m (leafAdj [])) (productFam m (sideF m ++ sideFplus m)) :=
  (leaf_fits m hm).1.flexibleSet (leaf_fits m hm).2

theorem deleteone_fits : ∀ r ∈ sideQTable,
    Fits r.1 (leafAdj r.2.1) (r.2.2 ++ sideFplus r.1) ∧
      linkB r.1 (r.2.2 ++ sideFplus r.1) = true := by decide

/-- **Lemma `A2:deleteone`**: the product of `Q_m(Y)` and `F_m⁺` is a flexible set of systems on
`Λ_m` without the edges `1y`, `y ∈ Y`. -/
theorem deleteone_flexibleSet {r : ℕ × List ℕ × List Block} (hr : r ∈ sideQTable) :
    FlexibleSet (natOrder r.1 (leafAdj r.2.1)) (productFam r.1 (r.2.2 ++ sideFplus r.1)) :=
  (deleteone_fits r hr).1.flexibleSet (deleteone_fits r hr).2

/-- The systems of `A2:fourfive` for `m = 4`, `N = {1}`. -/
def fourOneBlocks : List Block := [outer, innerFourOne, outer.refl 4]

/-- The systems of `A2:fourfive` for `m = 5`, `N = {1}`. -/
def fiveOneBlocks : List Block :=
  [outer, bTwelve34, innerFiveOne2, innerFiveOne, outer.refl 5]

theorem fourOne_fits : Fits 4 (leafAdj []) fourOneBlocks := by decide

theorem fiveOne_fits : Fits 5 (leafAdj []) fiveOneBlocks := by decide

/-- **Lemma `A2:fourfive`** for `m = 4`, `N = {1}`, as a flexible set of systems on `Λ₄`. -/
theorem fourOne_flexibleSet : FlexibleSet (natOrder 4 (leafAdj [])) (productFam 4 fourOneBlocks) :=
  fourOne_fits.flexibleSet (by decide)

/-- **Lemma `A2:fourfive`** for `m = 5`, `N = {1}`, as a flexible set of systems on `Λ₅`. -/
theorem fiveOne_flexibleSet : FlexibleSet (natOrder 5 (leafAdj [])) (productFam 5 fiveOneBlocks) :=
  fiveOne_fits.flexibleSet (by decide)

/-! ### Properties of the arms -/

variable {m : ℕ} {adj : ℕ → ℕ → Bool} {L : List Entry}

/-- If the outer block is one of the blocks, then `L₀, L₁, L₂` are given by `A1:common`. -/
theorem outer_arms {Bs : List Block} (h : Fits m adj Bs) (hB : outer ∈ Bs) (hL : L ∈ product Bs) :
    look L (0, false) = [0] ∧
      ((look L (1, false) = [1] ∧ look L (2, false) = [2, 1, 0]) ∨
        (look L (1, false) = [1, 0] ∧ look L (2, false) = [2, 1])) := by
  have H := h.isFam hL
  obtain ⟨o, ho, hoL, -⟩ := h.swap hB hL
  have e : ∀ x ∈ o, look L x.1 = x.2 := fun x hx => H.look_eq (hoL x hx)
  have ho' : o ∈ outer.opts := ho
  simp only [outer, neg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at ho'
  rcases ho' with rfl | rfl
  · exact ⟨e ((0, false), [0]) (by simp), Or.inl ⟨e ((1, false), [1]) (by simp),
      e ((2, false), [2, 1, 0]) (by simp)⟩⟩
  · exact ⟨e ((0, false), [0]) (by simp), Or.inr ⟨e ((1, false), [1, 0]) (by simp),
      e ((2, false), [2, 1]) (by simp)⟩⟩

/-- `R₀` begins with `0, 1` and contains `m`, and `R₁` is non-trivial. -/
def leafProp (m : ℕ) (x : Entry) : Bool :=
  (!(x.1 == (0, true)) || (x.2.take 2 == [0, 1] && x.2.elem m)) &&
    (!(x.1 == (1, true)) || Nat.ble 2 x.2.length)

theorem leafProp_arms {Bs : List Block} (h : Fits m adj Bs) (h1 : 1 ≤ m)
    (hp : allB Bs (leafProp m) = true) (hL : L ∈ product Bs) :
    (look L (0, true)).take 2 = [0, 1] ∧ m ∈ look L (0, true) ∧
      2 ≤ (look L (1, true)).length := by
  have H := h.isFam hL
  have k0 := forall_mem_product hp hL _ (H.mem_look (s := (0, true)) (Nat.zero_le _))
  have k1 := forall_mem_product hp hL _ (H.mem_look (s := (1, true)) h1)
  simp only [leafProp, Bool.and_eq_true, beq_self_eq_true, Bool.not_true, Bool.false_or,
    beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq, Nat.ble_eq] at k0 k1
  exact ⟨k0.1.1, k0.1.2, k1.2⟩

/-- **Remark after `A2:fourfive`**, `m = 4`: `R₀` begins with `0, 1, 4` and `R₁` with `1, 4`. -/
theorem fourOne_arms (hL : L ∈ product fourOneBlocks) :
    (look L (0, true)).take 3 = [0, 1, 4] ∧ (look L (1, true)).take 2 = [1, 4] := by
  have H := fourOne_fits.isFam hL
  have hp : allB fourOneBlocks (fun x => (!(x.1 == (0, true)) || x.2.take 3 == [0, 1, 4]) &&
      (!(x.1 == (1, true)) || x.2.take 2 == [1, 4])) = true := by decide
  have k0 := forall_mem_product hp hL _ (H.mem_look (s := (0, true)) (Nat.zero_le _))
  have k1 := forall_mem_product hp hL _ (H.mem_look (s := (1, true)) (by decide))
  simp only [Bool.and_eq_true, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at k0 k1
  exact ⟨k0.1, k1.2⟩

/-- **Remark after `A2:fourfive`**, `m = 4` and `m = 5`: `R₀` begins with `0, 1` and contains `m`,
and `R₁` is non-trivial.  The arms `L₀, L₁, L₂` are given by `outer_arms`. -/
theorem fourOne_arms' (hL : L ∈ product fourOneBlocks) : (look L (0, true)).take 2 = [0, 1] ∧
    4 ∈ look L (0, true) ∧ 2 ≤ (look L (1, true)).length :=
  leafProp_arms fourOne_fits (by decide) (by decide) hL

/-- See `fourOne_arms'`. -/
theorem fiveOne_arms (hL : L ∈ product fiveOneBlocks) : (look L (0, true)).take 2 = [0, 1] ∧
    5 ∈ look L (0, true) ∧ 2 ≤ (look L (1, true)).length :=
  leafProp_arms fiveOne_fits (by decide) (by decide) hL

theorem fplus_leafProp : ∀ m ∈ [6, 7, 8, 9, 10, 11], 1 ≤ m ∧
    allB (sideFplus m) (leafProp m) = true ∧ allB (sideF m) (leafProp m) = true := by decide

theorem sideQ_leafProp : ∀ r ∈ sideQTable, r.1 ∈ [6, 7, 8, 9, 10, 11] ∧ outer ∈ r.2.2 ∧
    allB r.2.2 (leafProp r.1) = true := by
  have : ∀ r ∈ sideQTable, r.1 ∈ [6, 7, 8, 9, 10, 11] ∧ r.2.2.head?.isSome = true ∧
    allB r.2.2 (leafProp r.1) = true := by decide
  intro r hr
  refine ⟨(this r hr).1, ?_, (this r hr).2.2⟩
  simp only [sideQTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact List.mem_cons_self

theorem allB_append {Bs Bs' : List Block} {p : Entry → Bool} (h : allB Bs p = true)
    (h' : allB Bs' p = true) : allB (Bs ++ Bs') p = true := by
  simp only [allB, List.all_append, Bool.and_eq_true] at h h' ⊢
  exact ⟨h, h'⟩

/-- **Lemma `A2:leafshort`**, last assertion. -/
theorem leaf_arms (hm : m ∈ [6, 7, 8, 9, 10, 11]) (hL : L ∈ product (sideF m ++ sideFplus m)) :
    (look L (0, true)).take 2 = [0, 1] ∧ m ∈ look L (0, true) ∧
      2 ≤ (look L (1, true)).length := by
  obtain ⟨h1, h2, h3⟩ := fplus_leafProp m hm
  exact leafProp_arms (leaf_fits m hm).1 h1 (allB_append h3 h2) hL

/-- **Lemma `A2:deleteone`**, last assertion, with the properties of `F_m⁺`. -/
theorem deleteone_arms {r : ℕ × List ℕ × List Block} (hr : r ∈ sideQTable)
    (hL : L ∈ product (r.2.2 ++ sideFplus r.1)) :
    (look L (0, false) = [0] ∧
      ((look L (1, false) = [1] ∧ look L (2, false) = [2, 1, 0]) ∨
        (look L (1, false) = [1, 0] ∧ look L (2, false) = [2, 1]))) ∧
      (look L (0, true)).take 2 = [0, 1] ∧ r.1 ∈ look L (0, true) ∧
      2 ≤ (look L (1, true)).length := by
  obtain ⟨h1, h2, h3⟩ := sideQ_leafProp r hr
  obtain ⟨h4, h5, -⟩ := fplus_leafProp r.1 h1
  exact ⟨outer_arms (deleteone_fits r hr).1 (List.mem_append_left _ h2) hL,
    leafProp_arms (deleteone_fits r hr).1 h4 (allB_append h3 h5) hL⟩

/-- **Lemma `A2:nearsix`**, second assertion: `R₀` contains all vertices. -/
theorem near_arms (hm : m ∈ [6, 7, 8, 9])
    (hL : L ∈ product (sideC m ++ (sideC m).map (·.refl m))) {v : ℕ} (hv : v ≤ m) :
    v ∈ look L (0, true) := by
  have hp : ∀ m ∈ [6, 7, 8, 9], allB (sideC m ++ (sideC m).map (·.refl m)) (fun x =>
      !(x.1 == (0, true)) || (List.range (m + 1)).all fun v => x.2.elem v) = true := by decide
  have H := (near_fits m hm).1.isFam hL
  have k0 := forall_mem_product (hp m hm) hL _ (H.mem_look (s := (0, true)) (Nat.zero_le _))
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range,
    List.elem_eq_mem, decide_eq_true_eq] at k0
  exact k0 v (Nat.lt_succ_of_le hv)

/-- The systems of `A2:nearfour` for `m = 4, 5`. -/
def nearSmall : List (ℕ × List Block) :=
  [(4, [outer, innerNearFour, outer.refl 4]), (5, [outer, innerNearFive, outer.refl 5])]

theorem nearSmall_fits : ∀ r ∈ nearSmall, Fits r.1 (nearAdj r.1) r.2 ∧ linkB r.1 r.2 = true := by
  decide

/-- **Lemma `A2:nearfour`**, as a flexible set of systems. -/
theorem nearSmall_flexibleSet {r : ℕ × List Block} (hr : r ∈ nearSmall) :
    FlexibleSet (natOrder r.1 (nearAdj r.1)) (productFam r.1 r.2) :=
  (nearSmall_fits r hr).1.flexibleSet (nearSmall_fits r hr).2

/-- **Lemma `A2:nearsix`**, second assertion for the systems of `A2:nearfour`. -/
theorem nearSmall_arms {r : ℕ × List Block} (hr : r ∈ nearSmall) (hL : L ∈ product r.2) {v : ℕ}
    (hv : v ≤ r.1) : v ∈ look L (0, true) := by
  have hp : ∀ r ∈ nearSmall, allB r.2 (fun x =>
      !(x.1 == (0, true)) || (List.range (r.1 + 1)).all fun v => x.2.elem v) = true := by decide
  have H := (nearSmall_fits r hr).1.isFam hL
  have k0 := forall_mem_product (hp r hr) hL _ (H.mem_look (s := (0, true)) (Nat.zero_le _))
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range,
    List.elem_eq_mem, decide_eq_true_eq] at k0
  exact k0 v (Nat.lt_succ_of_le hv)

end Eppdc.Short
