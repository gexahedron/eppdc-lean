module

public import Eppdc.TwoConn
public import Eppdc.SmallStatements
public import Eppdc.Main.Eligible

/-!
# Connected graphs with four vertices

* `four_classify`: a connected graph with four vertices that is not complete has two leaves, or it is
  the square, the paw or the diamond of `lem:four`.
* `exists_noncut`: a connected graph that is not complete has a vertex that is not adjacent to all other
  vertices and whose deletion leaves a connected graph (Lemma `lem:eligible`).
-/

@[expose] public section

namespace Eppdc.Long

open SimpleGraph Joining TwoConn

universe u

/-- The adjacency of the graph on `0, 1, 2, 3` with the given edges. -/
def adjB (e01 e02 e03 e12 e13 e23 : Bool) (i j : Fin 4) : Bool :=
  match i.1, j.1 with
  | 0, 1 => e01 | 1, 0 => e01 | 0, 2 => e02 | 2, 0 => e02 | 0, 3 => e03 | 3, 0 => e03
  | 1, 2 => e12 | 2, 1 => e12 | 1, 3 => e13 | 3, 1 => e13 | 2, 3 => e23 | 3, 2 => e23
  | _, _ => false

/-- The square, the paw and the diamond. -/
def shapeB (k : Fin 3) : Fin 4 → Fin 4 → Bool :=
  match k.1 with
  | 0 => adjB true false true true false true
  | 1 => adjB false true false true true true
  | _ => adjB true true false true true true

/-- The graph with the adjacency `shapeB k`. -/
def shapeG (k : Fin 3) : SimpleGraph (Fin 4) :=
  match k.1 with
  | 0 => squareFour
  | 1 => pawFour
  | _ => diamondFour

theorem shapeG_adj (k : Fin 3) (i j : Fin 4) : (shapeG k).Adj i j ↔ shapeB k i j = true := by
  fin_cases k
  · change squareFour.Adj i j ↔ adjB true false true true false true i j = true
    unfold squareFour
    simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert i j; decide
  · change pawFour.Adj i j ↔ adjB false true false true true true i j = true
    unfold pawFour
    simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert i j; decide
  · change diamondFour.Adj i j ↔ adjB true true false true true true i j = true
    unfold diamondFour
    simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert i j; decide

theorem shapeG_or (k : Fin 3) : shapeG k = squareFour ∨ shapeG k = pawFour ∨ shapeG k = diamondFour := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The partitions of `0, 1, 2, 3` into two parts. -/
def splits : List (Fin 4 → Bool) :=
  [![true, false, false, false], ![false, true, false, false], ![false, false, true, false],
    ![false, false, false, true], ![true, true, false, false], ![true, false, true, false],
    ![true, false, false, true]]

/-- The permutations of `0, 1, 2, 3`. -/
def perms4 : List (Fin 4 → Fin 4) :=
  [![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 3, 2, 1],
    ![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 2, 3, 0], ![1, 3, 0, 2], ![1, 3, 2, 0],
    ![2, 0, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 3], ![2, 1, 3, 0], ![2, 3, 0, 1], ![2, 3, 1, 0],
    ![3, 0, 1, 2], ![3, 0, 2, 1], ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]]

/-- The classification of the connected graphs on `0, 1, 2, 3`. -/
theorem four_table : ∀ e01 e02 e03 e12 e13 e23 : Bool,
    (∀ A ∈ splits, ∃ i j, A i = true ∧ A j = false ∧ adjB e01 e02 e03 e12 e13 e23 i j = true) →
    (∃ i j, i ≠ j ∧ adjB e01 e02 e03 e12 e13 e23 i j = false) →
    (∃ i j, i ≠ j ∧ (∃ a, ∀ u, adjB e01 e02 e03 e12 e13 e23 i u = decide (u = a)) ∧
      ∃ a, ∀ u, adjB e01 e02 e03 e12 e13 e23 j u = decide (u = a)) ∨
    ∃ k, ∃ p ∈ perms4, ∀ a b, adjB e01 e02 e03 e12 e13 e23 (p a) (p b) = shapeB k a b := by
  decide +kernel

theorem perms4_injective : ∀ p ∈ perms4, Function.Injective p := by
  unfold Function.Injective; decide +kernel

theorem splits_spec : ∀ A ∈ splits, (∃ i, A i = true) ∧ ∃ j, A j = false := by decide

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {J : Finset V}

theorem four_classify (hJ : Conn G J) (h4 : J.card = 4) (hnc : ∃ p ∈ J, ∃ q ∈ J, p ≠ q ∧ ¬ G.Adj p q) :
    (∃ l ∈ J, ∃ s ∈ J, l ≠ s ∧ IsLeafIn G J l ∧ IsLeafIn G J s) ∨
    ∃ (k : Fin 3) (e : Fin 4 → V), Function.Injective e ∧ (∀ y, y ∈ J ↔ ∃ a, e a = y) ∧
      ∀ a b, G.Adj (e a) (e b) ↔ (shapeG k).Adj a b := by
  classical
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.1 h4
  let φ : Fin 4 → V := ![a, b, c, d]
  have hφ : Function.Injective φ := injective_four hab hac had hbc hbd hcd
  have hS : ∀ u, u ∈ ({a, b, c, d} : Finset V) ↔ ∃ i, φ i = u := fun u => by
    simp [φ, Fin.exists_fin_succ, eq_comm (a := u)]
  have hadj : ∀ i j, adjB (decide (G.Adj a b)) (decide (G.Adj a c)) (decide (G.Adj a d))
      (decide (G.Adj b c)) (decide (G.Adj b d)) (decide (G.Adj c d)) i j = decide (G.Adj (φ i) (φ j)) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact decide_eq_decide.2 (G.adj_comm _ _)
        | simp [φ, adjB]
  rcases four_table _ _ _ _ _ _ (fun A hA => by
      obtain ⟨⟨i, hi⟩, j, hj⟩ := splits_spec A hA
      obtain ⟨p, hp, q, hq, ⟨i', rfl, hi'⟩, k2, k3⟩ := hJ.exists_adj (fun u => ∃ i, φ i = u ∧ A i = true)
        ((hS _).2 ⟨i, rfl⟩) ⟨i, rfl, hi⟩ ((hS _).2 ⟨j, rfl⟩) (by
          rintro ⟨i', h1, h2⟩
          rw [hφ h1, hj] at h2; cases h2)
      obtain ⟨j', rfl⟩ := (hS q).1 hq
      refine ⟨i', j', hi', ?_, by rw [hadj]; exact decide_eq_true k3⟩
      cases h : A j'
      · rfl
      · exact absurd ⟨j', rfl, h⟩ k2) (by
      obtain ⟨p, hp, q, hq, hne, hn⟩ := hnc
      obtain ⟨i, rfl⟩ := (hS p).1 hp
      obtain ⟨j, rfl⟩ := (hS q).1 hq
      exact ⟨i, j, fun e => hne (e ▸ rfl), by rw [hadj]; exact decide_eq_false hn⟩) with
    ⟨i, j, hij, ⟨a₁, h1⟩, a₂, h2⟩ | ⟨k, p, hp, h⟩
  · have leaf : ∀ i a₁, (∀ u, adjB (decide (G.Adj a b)) (decide (G.Adj a c)) (decide (G.Adj a d))
        (decide (G.Adj b c)) (decide (G.Adj b d)) (decide (G.Adj c d)) i u = decide (u = a₁)) →
        IsLeafIn G {a, b, c, d} (φ i) := fun i a₁ h => by
      refine ⟨φ a₁, (hS _).2 ⟨a₁, rfl⟩, fun u hu => ?_⟩
      obtain ⟨u, rfl⟩ := (hS u).1 hu
      have := h u
      rw [hadj, decide_eq_decide] at this
      rw [this, hφ.eq_iff]
    exact Or.inl ⟨φ i, (hS _).2 ⟨i, rfl⟩, φ j, (hS _).2 ⟨j, rfl⟩, fun e => hij (hφ e), leaf i a₁ h1,
      leaf j a₂ h2⟩
  · have hpi := perms4_injective p hp
    refine Or.inr ⟨k, φ ∘ p, hφ.comp hpi, fun y => ?_, fun i j => ?_⟩
    · rw [hS]
      constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨i', rfl⟩ := Finite.surjective_of_injective hpi i
        exact ⟨i', rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨p i, rfl⟩
    · have := h i j
      rw [hadj] at this
      rw [shapeG_adj, ← this, decide_eq_true_iff]; rfl

/-- Lemma `lem:eligible` for a connected set of vertices. -/
theorem exists_noncut (hJ : Conn G J) (hnc : ∃ p ∈ J, ∃ q ∈ J, p ≠ q ∧ ¬ G.Adj p q) :
    ∃ z ∈ J, Conn G (J.erase z) ∧ ∃ y ∈ J, y ≠ z ∧ ¬ G.Adj z y := by
  obtain ⟨p, hp, q, hq, hne, hn⟩ := hnc
  have h1 : (G.induce (J : Set V)).Connected := conn_iff.1 hJ
  obtain ⟨⟨z, hz⟩, -, hz2, ⟨y, hy⟩, -, hy2, hy3⟩ := exists_eligible (G.induce (J : Set V)) h1
    ⟨⟨p, hp⟩, ⟨q, hq⟩, fun e => hne (congrArg Subtype.val e), hn⟩
  have h2 : Conn (G.induce (J : Set V)) (Finset.univ.erase ⟨z, hz⟩) :=
    conn_of_connected hz2 (by ext u; simp)
  refine ⟨z, hz, ⟨?_, fun X hX hcl u hu => ?_⟩, y, hy, fun e => hy2 (Subtype.ext e), hy3⟩
  · obtain ⟨⟨u, hu⟩, hu'⟩ := h2.1
    exact ⟨u, Finset.mem_erase.2 ⟨fun e => (Finset.mem_erase.1 hu').1 (Subtype.ext e), hu⟩⟩
  · have mem : ∀ {w} (hw : w ∈ J.erase z), (⟨w, (Finset.mem_erase.1 hw).2⟩ : (J : Set V)) ∈
        (Finset.univ.erase (⟨z, hz⟩ : (J : Set V))) := fun hw => Finset.mem_erase.2
      ⟨fun e => (Finset.mem_erase.1 hw).1 (congrArg Subtype.val e), Finset.mem_univ _⟩
    have mem' : ∀ {w : (J : Set V)}, w ∈ (Finset.univ.erase (⟨z, hz⟩ : (J : Set V))) →
        w.1 ∈ J.erase z := fun {w} hw => Finset.mem_erase.2
      ⟨fun e => (Finset.mem_erase.1 hw).1 (Subtype.ext e), w.2⟩
    obtain ⟨a, ha, hXa⟩ := hX
    exact h2.2 (fun w => X w.1) ⟨_, mem ha, hXa⟩ (fun w hw hXw w' hw' hadj =>
      hcl w.1 (mem' hw) hXw w'.1 (mem' hw') hadj) _ (mem hu)

end Eppdc.Long
