module

public import Eppdc.Pair.Finish
public import Eppdc.MatchingsExtra

/-!
# The table for the four-clique

* `fourWord t k`: the entries of the table of eight choices in the proof of Lemma `lem:kfour`;
  the row is `t`, the start is `k`, the letters `0, 1, 2, 3` stand for `y, a, b, x`.
  The entries for `k = 6, 7` are given without their first letter `3`.
* `fourMatching t`: the matching of the eight starts in row `t`.
* `flexible_fourMatching`: the eight matchings form a flexible set.
* `isArm_map`, `edgeCount_map`: transfer of words on `Fin 4` to words on the four new vertices.
-/

@[expose] public section

namespace Eppdc.Pair

open Eppdc SimpleGraph PerfMatching

universe u

/-- The words of the table; the entries for the starts `6` and `7` are the paths of the table
without their first letter `3`. -/
def fourWord : Fin 8 → Fin 8 → List (Fin 4) :=
  ![![[0,2,3,1], [1,0], [1,3],   [2,1,0], [2],   [3], [2,1], [0,2]],
    ![[0,2,1],   [1,0], [1,3,2], [2,1,0], [2,3], [3], [1],   [0,2]],
    ![[0,2,3,1], [1,0], [1,3,2], [2,1,0], [2],   [3], [],    [0,2,1]],
    ![[0,2,3,1], [1,0], [1,3],   [2,1,0], [2],   [3], [2],   [0,2,1]],
    ![[0,3,2,1], [1,0], [1,3,2], [2,0,1], [2],   [3], [],    [1,2,0]],
    ![[0,3],     [1,0], [1,3,2], [2,0,1], [2],   [3], [2,1], [1,2,0]],
    ![[0,3,2,1], [1,0], [1,3],   [2,0,1], [2],   [3], [2],   [1,2,0]],
    ![[0,3,2],   [1,0], [1,3],   [2,0,1], [2],   [3], [2,1], [1,2,0]]]

/-- The partner of a start in the matching of a row. -/
def fourMate : Fin 8 → Fin 8 → Fin 8 :=
  ![![6,3,5,1,7,2,0,4],
    ![6,3,7,1,5,4,0,2],
    ![7,3,4,1,2,6,5,0],
    ![7,3,5,1,6,2,4,0],
    ![3,7,4,0,2,6,5,1],
    ![5,7,4,6,2,0,3,1],
    ![3,7,5,0,6,2,4,1],
    ![4,7,5,6,0,2,3,1]]

/-- The matching of the eight starts in the row `t` of the table. -/
def fourMatching (t : Fin 8) : PerfMatching (Fin 8) where
  mate := fourMate t
  mate_mate := by revert t; decide
  mate_ne := by revert t; decide

/-- The starts `0, …, 5` of the table: the vertex and the sign. -/
def fourStart : Fin 8 → Fin 4 × Bool :=
  ![(0, true), (1, false), (1, true), (2, false), (2, true), (3, true), (3, true), (3, true)]

theorem eight_getElem? (k : Fin 8) : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8))[k.1]? = some k := by
  revert k; decide

/-- The last letter of an entry. -/
def fourLast (t k : Fin 8) : Fin 4 := (fourWord t k).getLast?.getD 3

theorem fourWord_last (t k : Fin 8) (hk : k.1 < 6) :
    (fourWord t k).getLast? = some (fourLast t k) := by
  revert t k; decide

theorem fourWord_last' (t k : Fin 8) (hk : ¬ k.1 < 6) :
    ((3 : Fin 4) :: fourWord t k).getLast? = some (fourLast t k) := by
  revert t k; decide

theorem fourLast_mate (t k : Fin 8) : fourLast t (fourMate t k) = fourLast t k := by
  revert t k; decide

theorem fourLast_count (t : Fin 8) (i : Fin 4) :
    ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).countP (fun k => fourLast t k = i) = 2 := by
  revert t i; decide

theorem fourWord_arm (t k : Fin 8) (hk : k.1 < 6) :
    (fourWord t k).head? = some (fourStart k).1 ∧ (fourWord t k).Nodup ∧
      ∀ u ∈ (fourWord t k).tail, if (fourStart k).2 then (fourStart k).1 < u
        else u < (fourStart k).1 := by
  revert t k; decide

theorem fourWord_six (t : Fin 8) : ((3 : Fin 4) :: fourWord t 6).Nodup ∧
    ∀ u ∈ fourWord t 6, u = 1 ∨ u = 2 := by revert t; decide

theorem fourWord_seven (t : Fin 8) : ((3 : Fin 4) :: fourWord t 7).Nodup := by
  revert t; decide

/-- The number of uses of the edge `ij` of the clique in the words of row `t`, together with one
use of `yx`. -/
def fourEdges (t : Fin 8) (i j : Fin 4) : ℕ :=
  edgeInd 0 3 i j + (edgeCount i j (fourWord t 0) + edgeCount i j (fourWord t 1) +
    edgeCount i j (fourWord t 2) + edgeCount i j (fourWord t 3) + edgeCount i j (fourWord t 4) +
    edgeCount i j (fourWord t 5) + edgeCount i j (3 :: fourWord t 6) +
    edgeCount i j (3 :: fourWord t 7))

theorem fourEdges_eq (t : Fin 8) (i j : Fin 4) (hij : i ≠ j) : fourEdges t i j = 2 := by
  revert t i j; decide

/-- The eight matchings of the table form a flexible set. -/
theorem flexible_fourMatching : Flexible (Set.range fourMatching) := by
  intro N
  have key : ∀ (p : Fin 8) (r : Fin 4 → Fin 8) (c : {x : Fin 8 // x ≠ 1 ∧ x ≠ p})
      (h : ∀ i, (fourMatching (r i)).mate 1 = p)
      (_ : Fintype.card {x : Fin 8 // x ≠ 1 ∧ x ≠ p} = 6)
      (_ : ((fourMatching (r 0)).removePair 1 p (h 0)) ≠ ((fourMatching (r 1)).removePair 1 p (h 1)))
      (_ : ((fourMatching (r 2)).removePair 1 p (h 2)) ≠ ((fourMatching (r 3)).removePair 1 p (h 3)))
      (_ : fourMate (r 0) c.1 = fourMate (r 1) c.1) (_ : fourMate (r 2) c.1 = fourMate (r 3) c.1)
      (_ : fourMate (r 0) c.1 ≠ fourMate (r 2) c.1), N.mate 1 ≠ p →
      ∃ A ∈ Set.range fourMatching, A.Closes N := by
    intro p r c h hcard h01 h23 e01 e23 e02 hN
    have hp : (1 : Fin 8) ≠ p := fun e => (fourMatching (r 0)).mate_ne 1 ((h 0).trans e.symm)
    obtain ⟨B, hB, hc⟩ := flexible_of_card_six hcard h01 h23 (c := c) (Subtype.ext e01)
      (Subtype.ext e23) (fun e => e02 (congrArg Subtype.val e)) (N.joinPairs 1 p hp hN)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · exact ⟨_, ⟨r 0, rfl⟩, (closes_iff_removePair (h 0) hN).2 hc⟩
    · exact ⟨_, ⟨r 1, rfl⟩, (closes_iff_removePair (h 1) hN).2 hc⟩
    · exact ⟨_, ⟨r 2, rfl⟩, (closes_iff_removePair (h 2) hN).2 hc⟩
    · exact ⟨_, ⟨r 3, rfl⟩, (closes_iff_removePair (h 3) hN).2 hc⟩
  have hne : ∀ {p : Fin 8} {A B : PerfMatching (Fin 8)} (hA : A.mate 1 = p) (hB : B.mate 1 = p)
      (x : {x : Fin 8 // x ≠ 1 ∧ x ≠ p}), A.mate x.1 ≠ B.mate x.1 →
      A.removePair 1 p hA ≠ B.removePair 1 p hB := by
    intro p A B hA hB x hx e
    refine hx ?_
    have := congrArg (fun C : PerfMatching {x : Fin 8 // x ≠ 1 ∧ x ≠ p} => (C.mate x).1) e
    exact this
  by_cases h3 : N.mate 1 = 3
  · refine key 7 ![4, 5, 6, 7] ⟨2, by decide⟩ (by decide) (by decide) ?_ ?_ (by decide)
      (by decide) (by decide) (by rw [h3]; decide)
    · exact hne _ _ ⟨0, by decide⟩ (by decide)
    · exact hne _ _ ⟨0, by decide⟩ (by decide)
  · refine key 3 ![0, 1, 2, 3] ⟨0, by decide⟩ (by decide) (by decide) ?_ ?_ (by decide)
      (by decide) (by decide) h3
    · exact hne _ _ ⟨2, by decide⟩ (by decide)
    · exact hne _ _ ⟨2, by decide⟩ (by decide)

/-! ### Transfer of words -/

variable {V : Type u} {E : OGraph V} {vt : Fin 4 → V}

/-- A word without repetitions on a clique is a path. -/
theorem isChain_map (hadj : ∀ i j, i ≠ j → E.graph.Adj (vt i) (vt j)) {w : List (Fin 4)}
    (hw : w.Nodup) : (w.map vt).IsChain E.graph.Adj := by
  rw [List.isChain_map]
  have : w.Pairwise (· ≠ ·) := hw
  exact (this.imp fun h => hadj _ _ h).isChain

theorem isArm_map (hinj : Function.Injective vt)
    (hadj : ∀ i j, i ≠ j → E.graph.Adj (vt i) (vt j))
    (hlt : ∀ i j, i < j → E.rank (vt i) < E.rank (vt j)) {i : Fin 4} {b : Bool}
    {w : List (Fin 4)} (h0 : w.head? = some i) (hn : w.Nodup)
    (hs : ∀ u ∈ w.tail, if b then i < u else u < i) : IsArm E (vt i, b) (w.map vt) := by
  refine ⟨by rw [List.head?_map, h0]; rfl, isChain_map hadj hn, hn.map hinj, fun u hu => ?_⟩
  rw [← List.map_tail] at hu
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
  have := hs j hj
  cases b
  · exact signOK_false.2 (hlt _ _ (by simpa using this))
  · exact signOK_true.2 (hlt _ _ (by simpa using this))

theorem edgeInd_map [DecidableEq V] (hinj : Function.Injective vt) (a b i j : Fin 4) :
    edgeInd (vt a) (vt b) (vt i) (vt j) = edgeInd a b i j := by
  simp [edgeInd, hinj.eq_iff]

theorem edgeCount_map [DecidableEq V] (hinj : Function.Injective vt) (i j : Fin 4) :
    ∀ w : List (Fin 4), edgeCount (vt i) (vt j) (w.map vt) = edgeCount i j w
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by
    have := edgeCount_map hinj i j (b :: w)
    rw [List.map_cons] at this
    rw [List.map_cons, List.map_cons, edgeCount_cons_cons, edgeCount_cons_cons, this,
      edgeInd_map hinj]

theorem edgeCount_eq_zero [DecidableEq V] {u v : V} :
    ∀ w : List V, (u ∉ w ∨ v ∉ w) → edgeCount u v w = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: w, h => by
    have h' := edgeCount_eq_zero (b :: w) (h.imp (fun h h' => h (List.mem_cons_of_mem _ h'))
      fun h h' => h (List.mem_cons_of_mem _ h'))
    rw [edgeCount_cons_cons, h', add_zero]
    simp only [List.mem_cons, not_or] at h
    rcases h with h | h
    · exact edgeInd_eq_zero_left _ h.1 h.2.1
    · exact edgeInd_eq_zero_right _ h.1 h.2.1

end Eppdc.Pair
