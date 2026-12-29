module

public import Eppdc.Leaf.Components
public import Mathlib.Tactic.FinCases

/-!
# Connected graphs with four vertices

`four_cases`: a connected graph with four vertices that is not complete has two leaves (then it is a
tree), or it is a square, a diamond or a paw.
-/

@[expose] public section

namespace Eppdc.Leaf

open Eppdc SimpleGraph Joining TwoConn

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset V}

/-- `C` consists of the four different vertices `a, b, c, d`. -/
structure Four (C : Finset V) (a b c d : V) : Prop where
  mem : ∀ u, u ∈ C ↔ u = a ∨ u = b ∨ u = c ∨ u = d
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

/-- The adjacency of a graph on `0, 1, 2, 3`, given by its six values. -/
def tab (b01 b02 b03 b12 b13 b23 : Bool) : Fin 4 → Fin 4 → Bool :=
  ![![false, b01, b02, b03], ![b01, false, b12, b13], ![b02, b12, false, b23],
    ![b03, b13, b23, false]]

/-- The edges between the parts of all partitions of `0, 1, 2, 3` into two parts. -/
def tabConn (b01 b02 b03 b12 b13 b23 : Bool) : Bool :=
  (b01 || b02 || b03) && (b01 || b12 || b13) && (b02 || b12 || b23) && (b03 || b13 || b23) &&
    (b02 || b03 || b12 || b13) && (b01 || b03 || b12 || b23) && (b01 || b02 || b13 || b23)

/-- The permutations of `0, 1, 2, 3`. -/
def perms : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
   (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
   (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
   (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

/-- The pattern `(ij, ik, il, jk, jl, kl)` of a graph with the vertices `i, j, k, l`. -/
def pat (A : Fin 4 → Fin 4 → Bool) (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : List Bool :=
  [A t.1 t.2.1, A t.1 t.2.2.1, A t.1 t.2.2.2, A t.2.1 t.2.2.1, A t.2.1 t.2.2.2, A t.2.2.1 t.2.2.2]

/-- The path `i k l j`, the star with centre `k`, the square `i j k l`, the diamond without `kl` and
the paw with triangle `i j k` and leaf `l` at `i`. -/
def patterns : List (List Bool) :=
  [[false, true, false, false, true, true], [false, true, false, true, false, true],
   [true, false, true, true, false, true], [true, true, true, true, true, false],
   [true, true, true, true, false, false]]

set_option maxRecDepth 100000 in
/-- The case distinction for the graphs on `0, 1, 2, 3`. -/
theorem tab_cases : ∀ b01 b02 b03 b12 b13 b23 : Bool, tabConn b01 b02 b03 b12 b13 b23 = true →
    (b01 && b02 && b03 && b12 && b13 && b23) = false →
    (perms.any fun t => patterns.contains (pat (tab b01 b02 b03 b12 b13 b23) t)) = true := by
  decide

set_option maxRecDepth 100000 in
theorem perms_spec : ∀ t ∈ perms, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧ t.2.1 ≠ t.2.2.1 ∧
    t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
    ∀ m : Fin 4, m = t.1 ∨ m = t.2.1 ∨ m = t.2.2.1 ∨ m = t.2.2.2 := by
  decide

/-- The list of the connected graphs with four vertices (Section `s:4cycle`): a connected graph with
four vertices that is not complete has two leaves, or it is a square `abcd`, a diamond in which `c`
and `d` are not adjacent, or a paw with the triangle `a, b, c` and the leaf `d` at `a`. -/
theorem four_cases (hC : Conn G C) (h4 : C.card = 4)
    (hn : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ¬ G.Adj a b) :
    (∃ l ∈ C, ∃ s ∈ C, l ≠ s ∧ IsLeafIn G C l ∧ IsLeafIn G C s) ∨
    ∃ a b c d, Four C a b c d ∧
      ((G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj a d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d) ∨
       (G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ ¬ G.Adj c d) ∨
       (G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d)) := by
  classical
  obtain ⟨x, hx⟩ := hC.1
  obtain ⟨f, hf, -⟩ := Compute.exists_embedding h4 hx
  have hmem := Compute.mem_of_map_univ hf
  have hex := fun v (hv : v ∈ C) => Compute.exists_of_map_univ hf hv
  obtain ⟨A, hA⟩ : ∃ A : Fin 4 → Fin 4 → Bool, ∀ i j, A i j = decide (G.Adj (f i) (f j)) :=
    ⟨_, fun _ _ => rfl⟩
  have hAt : A = tab (A 0 1) (A 0 2) (A 0 3) (A 1 2) (A 1 3) (A 2 3) := by
    have hs : ∀ i j, A i j = A j i := fun i j => by rw [hA, hA]; simp only [G.adj_comm]
    have h0 : ∀ i, A i i = false := fun i => by rw [hA]; simp
    funext i j
    fin_cases i <;> fin_cases j <;> first | exact h0 _ | rfl | exact hs _ _
  have hcut : ∀ S : Fin 4 → Bool, (∃ i, S i = true) → (∃ j, S j = false) →
      ∃ i j, S i = true ∧ S j = false ∧ A i j = true := by
    rintro S ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨u, hu, w, hw, ⟨i', h1, h2⟩, h3, h4⟩ := hC.exists_adj (fun w => ∃ i, f i = w ∧ S i = true)
      (hmem i) ⟨i, rfl, hi⟩ (hmem j) (by
        rintro ⟨i', h1, h2⟩
        rw [f.injective h1, hj] at h2; cases h2)
    obtain ⟨j', rfl⟩ := hex w hw
    refine ⟨i', j', h2, ?_, ?_⟩
    · by_contra h; exact h3 ⟨j', rfl, by simpa using h⟩
    · rw [hA, h1]; simpa using h4
  have hs : ∀ i j, A i j = A j i := fun i j => by rw [hA, hA]; simp only [G.adj_comm]
  have hconn : tabConn (A 0 1) (A 0 2) (A 0 3) (A 1 2) (A 1 3) (A 2 3) = true := by
    have k0 := hcut ![true, false, false, false] ⟨0, rfl⟩ ⟨1, rfl⟩
    have k1 := hcut ![false, true, false, false] ⟨1, rfl⟩ ⟨0, rfl⟩
    have k2 := hcut ![false, false, true, false] ⟨2, rfl⟩ ⟨1, rfl⟩
    have k3 := hcut ![false, false, false, true] ⟨3, rfl⟩ ⟨1, rfl⟩
    have k4 := hcut ![true, true, false, false] ⟨0, rfl⟩ ⟨2, rfl⟩
    have k5 := hcut ![true, false, true, false] ⟨0, rfl⟩ ⟨1, rfl⟩
    have k6 := hcut ![true, false, false, true] ⟨0, rfl⟩ ⟨1, rfl⟩
    clear hcut
    rw [hAt] at k0 k1 k2 k3 k4 k5 k6
    generalize A 0 1 = b1 at *
    generalize A 0 2 = b2 at *
    generalize A 0 3 = b3 at *
    generalize A 1 2 = b4 at *
    generalize A 1 3 = b5 at *
    generalize A 2 3 = b6 at *
    clear hAt hA hs
    revert b1 b2 b3 b4 b5 b6
    decide
  have hnc : (A 0 1 && A 0 2 && A 0 3 && A 1 2 && A 1 3 && A 2 3) = false := by
    obtain ⟨a, ha, b, hb, hab, h⟩ := hn
    obtain ⟨i, rfl⟩ := hex a ha
    obtain ⟨j, rfl⟩ := hex b hb
    have hij : i ≠ j := fun e => hab (congrArg f e)
    have h' : A i j = false := by rw [hA]; simpa using h
    rw [hAt] at h'
    generalize A 0 1 = b1 at *
    generalize A 0 2 = b2 at *
    generalize A 0 3 = b3 at *
    generalize A 1 2 = b4 at *
    generalize A 1 3 = b5 at *
    generalize A 2 3 = b6 at *
    clear hAt hA hs hcut hconn hab h ha hb
    revert i j b1 b2 b3 b4 b5 b6
    decide
  have key := tab_cases _ _ _ _ _ _ hconn hnc
  rw [← hAt] at key
  obtain ⟨⟨i, j, k, l⟩, ht, hp⟩ := List.any_eq_true.1 key
  obtain ⟨n1, n2, n3, n4, n5, n6, hall⟩ := perms_spec _ ht
  simp only at n1 n2 n3 n4 n5 n6 hall
  have hF : Four C (f i) (f j) (f k) (f l) := by
    refine ⟨fun u => ⟨fun hu => ?_, ?_⟩, f.injective.ne n1, f.injective.ne n2, f.injective.ne n3,
      f.injective.ne n4, f.injective.ne n5, f.injective.ne n6⟩
    · obtain ⟨m, rfl⟩ := hex u hu
      rcases hall m with rfl | rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> exact hmem _
  have hp' : pat A (i, j, k, l) ∈ patterns := by simpa using hp
  simp only [patterns, pat, List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true, hA,
    decide_eq_true_eq, decide_eq_false_iff_not] at hp'
  have irr : ∀ u, ¬ G.Adj u u := fun u => G.loopless.irrefl u
  have mk : ∀ {p q : V}, p ∈ C → q ∈ C → (∀ u ∈ C, G.Adj p u ↔ u = q) → IsLeafIn G C p :=
    fun _ hq h => ⟨_, hq, h⟩
  rcases hp' with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | h | h | h
  · left
    refine ⟨f i, hmem i, f j, hmem j, hF.ab, mk (hmem i) (hmem k) fun u hu => ?_,
      mk (hmem j) (hmem l) fun u hu => ?_⟩
    · rcases (hF.mem u).1 hu with rfl | rfl | rfl | rfl
      · exact iff_of_false (irr _) hF.ac
      · exact iff_of_false h1 hF.bc
      · exact iff_of_true h2 rfl
      · exact iff_of_false h3 hF.cd.symm
    · rcases (hF.mem u).1 hu with rfl | rfl | rfl | rfl
      · exact iff_of_false (fun h => h1 h.symm) hF.ad
      · exact iff_of_false (irr _) hF.bd
      · exact iff_of_false h4 hF.cd
      · exact iff_of_true h5 rfl
  · left
    refine ⟨f i, hmem i, f j, hmem j, hF.ab, mk (hmem i) (hmem k) fun u hu => ?_,
      mk (hmem j) (hmem k) fun u hu => ?_⟩
    · rcases (hF.mem u).1 hu with rfl | rfl | rfl | rfl
      · exact iff_of_false (irr _) hF.ac
      · exact iff_of_false h1 hF.bc
      · exact iff_of_true h2 rfl
      · exact iff_of_false h3 hF.cd.symm
    · rcases (hF.mem u).1 hu with rfl | rfl | rfl | rfl
      · exact iff_of_false (fun h => h1 h.symm) hF.ac
      · exact iff_of_false (irr _) hF.bc
      · exact iff_of_true h4 rfl
      · exact iff_of_false h5 hF.cd.symm
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact Or.inr ⟨_, _, _, _, hF, Or.inl ⟨h1, h4, h6, h3, h2, h5⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact Or.inr ⟨_, _, _, _, hF, Or.inr (Or.inl ⟨h1, h2, h3, h4, h5, h6⟩)⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact Or.inr ⟨_, _, _, _, hF, Or.inr (Or.inr ⟨h1, h2, h3, h4, h5, h6⟩)⟩

end Eppdc.Leaf
