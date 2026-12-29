module

public import Eppdc.Main.Words
public import Mathlib.Tactic.FinCases

/-!
# Connected graphs with three or four vertices

For every graph on `Fin 3` and `Fin 4` a table contains either a proper nonempty union of
components or a cover in cyclic order.  The table is checked by the kernel (`decide`), one graph
after another.  This replaces the case distinction of the paper by isomorphism types.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

/-- The conditions that a table entry has to satisfy for the graph with adjacency `adj`. -/
def Cert {n : ℕ} (adj : Fin n → Fin n → Bool) : List Bool ⊕ List (List (Fin n)) → Prop
  | .inl S => (∃ i : Fin n, S.getD i false = true) ∧ (∃ i : Fin n, S.getD i false = false) ∧
      ∀ i j, adj i j = true → S.getD i false = true → S.getD j false = true
  | .inr L =>
      (∀ i j : Fin n, (L.getD i []).headD i = (L.getD j []).headD j → i = j) ∧
      (∀ k : Fin n, (L.getD k []).head? = some ((L.getD k []).headD k)) ∧
      (∀ k : Fin n, (L.getD k []).getLast? =
        some ((L.getD (finRotate n k) []).headD (finRotate n k))) ∧
      (∀ k : Fin n, (L.getD k []).IsChain fun a b => adj a b = true) ∧
      (∀ k : Fin n, (L.getD k []).Nodup) ∧
      ∀ a b, adj a b = true →
        (Finset.univ.filter fun k : Fin n => UsesEdge (L.getD k []) a b).card = 2

instance {n : ℕ} (adj : Fin n → Fin n → Bool) (c : List Bool ⊕ List (List (Fin n))) :
    Decidable (Cert adj c) :=
  match c with
  | .inl _ => inferInstanceAs (Decidable (_ ∧ _))
  | .inr _ => inferInstanceAs (Decidable (_ ∧ _))

/-- A certified connected graph has a cover in cyclic order. -/
theorem Cert.hasCyclicCover {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {adj : Fin n → Fin n → Bool} (hadj : ∀ i j, adj i j = true ↔ G.Adj i j)
    {c : List Bool ⊕ List (List (Fin n))} (h : Cert adj c) : HasCyclicCover G := by
  cases c with
  | inl S =>
    exfalso
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, h⟩ := h
    obtain ⟨p⟩ := hG i j
    obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {i | S.getD i false = true} hi
      (by simp only [Set.mem_ofPred_eq, hj]; simp)
    exact h2 (h _ _ ((hadj _ _).2 d.adj) h1)
  | inr L =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨n, fun k => (L.getD k []).headD k, fun k => L.getD k [],
      Finite.injective_iff_bijective.1 fun i j => h1 i j, h2, h3,
      fun k => (h4 k).imp fun a b hab => (hadj a b).1 hab, h5,
      fun a b hab => h6 a b ((hadj a b).2 hab)⟩

/-- For every graph on `Fin 3`, in the order of its code: a union of components (as a list of
truth values) if it is disconnected, and otherwise a cover given in cyclic order. -/
def table3 : List (List Bool ⊕ List (List (Fin 3))) :=
  [ .inl [true, false, false],
    .inl [true, false, false],
    .inl [true, false, true],
    .inr [[0, 2, 1], [1, 2], [2, 0]],
    .inl [true, true, false],
    .inr [[0, 1], [1, 2], [2, 1, 0]],
    .inr [[0, 1], [1, 0, 2], [2, 0]],
    .inr [[0, 2, 1], [1, 0, 2], [2, 1, 0]] ]

/-- The adjacency of the graph on `Fin 3` with the edges `01`, `02`, `12` selected by `a b c`. -/
def adj3 (a b c : Bool) (i j : Fin 3) : Bool :=
  match i.1, j.1 with
  | 0, 1 | 1, 0 => a
  | 0, 2 | 2, 0 => b
  | 1, 2 | 2, 1 => c
  | _, _ => false

theorem cert3 : ∀ a b c : Bool, Cert (adj3 a b c)
    (table3.getD (4 * a.toNat + 2 * b.toNat + c.toNat) (.inl [])) := by
  decide

/-- For every graph on `Fin 4`, in the order of its code: a union of components (as a list of
truth values) if it is disconnected, and otherwise a cover given in cyclic order. -/
def table4 : List (List Bool ⊕ List (List (Fin 4))) :=
  [ .inl [true, false, false, false],
    .inl [true, false, false, false],
    .inl [true, false, false, false],
    .inl [true, false, false, false],
    .inl [true, false, false, false],
    .inl [true, false, false, false],
    .inl [true, false, false, false],
    .inl [true, false, false, false],
    .inl [true, false, false, true],
    .inl [true, false, true, true],
    .inl [true, true, false, true],
    .inr [[0, 3, 1], [1, 3, 2], [2, 3], [3, 0]],
    .inl [true, false, false, true],
    .inr [[0, 3, 2, 1], [1, 2], [2, 3], [3, 0]],
    .inr [[0, 3, 1], [1, 2], [2, 1, 3], [3, 0]],
    .inr [[0, 3, 2, 1], [1, 3, 2], [2, 1, 3], [3, 0]],
    .inl [true, false, true, false],
    .inl [true, false, true, true],
    .inl [true, false, true, false],
    .inr [[0, 2, 3, 1], [1, 3], [3, 2], [2, 0]],
    .inl [true, true, true, false],
    .inr [[0, 2, 1], [1, 2], [2, 3], [3, 2, 0]],
    .inr [[0, 2, 1], [1, 3], [3, 1, 2], [2, 0]],
    .inr [[0, 2, 1], [1, 3, 2], [2, 3], [3, 1, 2, 0]],
    .inl [true, false, true, true],
    .inl [true, false, true, true],
    .inr [[0, 3, 1], [1, 3], [3, 0, 2], [2, 0]],
    .inr [[0, 3, 1], [1, 3, 2], [2, 0, 3], [3, 2, 0]],
    .inr [[0, 2, 1], [1, 2], [2, 0, 3], [3, 0]],
    .inr [[0, 3, 2, 1], [1, 2], [2, 0, 3], [3, 2, 0]],
    .inr [[0, 2, 1], [1, 3, 0, 2], [2, 1, 3], [3, 0]],
    .inr [[0, 3, 2, 1], [1, 3, 2], [2, 0, 3], [3, 1, 2, 0]],
    .inl [true, true, false, false],
    .inl [true, true, false, false],
    .inl [true, true, false, true],
    .inr [[0, 1], [1, 3, 2], [2, 3], [3, 1, 0]],
    .inl [true, true, true, false],
    .inr [[0, 1], [1, 2], [2, 3], [3, 2, 1, 0]],
    .inr [[0, 1], [1, 2], [2, 1, 3], [3, 1, 0]],
    .inr [[0, 1], [1, 3, 2], [2, 1, 3], [3, 2, 1, 0]],
    .inl [true, true, false, true],
    .inr [[0, 1], [1, 0, 3, 2], [2, 3], [3, 0]],
    .inl [true, true, false, true],
    .inr [[0, 3, 1], [1, 0, 3, 2], [2, 3], [3, 1, 0]],
    .inr [[0, 1], [1, 2], [2, 1, 0, 3], [3, 0]],
    .inr [[0, 1], [1, 2, 3], [3, 0, 1, 2], [2, 3, 0]],
    .inr [[0, 3, 1], [1, 2], [2, 1, 0, 3], [3, 1, 0]],
    .inr [[0, 3, 1], [1, 3, 2], [2, 1, 0, 3], [3, 2, 1, 0]],
    .inl [true, true, true, false],
    .inr [[0, 1], [1, 0, 2], [2, 3], [3, 2, 0]],
    .inr [[0, 1], [1, 3], [3, 1, 0, 2], [2, 0]],
    .inr [[0, 1], [1, 3, 2], [2, 0, 1, 3], [3, 2, 0]],
    .inl [true, true, true, false],
    .inr [[0, 2, 1], [1, 0, 2], [2, 3], [3, 2, 1, 0]],
    .inr [[0, 1], [1, 2], [2, 0, 1, 3], [3, 1, 2, 0]],
    .inr [[0, 2, 1], [1, 3, 2], [2, 0, 1, 3], [3, 2, 1, 0]],
    .inr [[0, 1], [1, 0, 2], [2, 0, 3], [3, 0]],
    .inr [[0, 1], [1, 0, 3, 2], [2, 0, 3], [3, 2, 0]],
    .inr [[0, 1], [1, 3, 0, 2], [2, 0, 3], [3, 1, 0]],
    .inr [[0, 3, 1], [1, 0, 3, 2], [2, 0, 1, 3], [3, 2, 0]],
    .inr [[0, 2, 1], [1, 0, 2], [2, 1, 0, 3], [3, 0]],
    .inr [[0, 2, 1], [1, 0, 3, 2], [2, 0, 3], [3, 2, 1, 0]],
    .inr [[0, 1], [1, 3, 0, 2], [2, 1, 0, 3], [3, 1, 2, 0]],
    .inr [[0, 2, 3, 1], [1, 0, 3, 2], [2, 1, 0, 3], [3, 1, 2, 0]] ]

/-- The adjacency of the graph on `Fin 4` with the edges `01`, `02`, `03`, `12`, `13`, `23`
selected by `a b c d e f`. -/
def adj4 (a b c d e f : Bool) (i j : Fin 4) : Bool :=
  match i.1, j.1 with
  | 0, 1 | 1, 0 => a
  | 0, 2 | 2, 0 => b
  | 0, 3 | 3, 0 => c
  | 1, 2 | 2, 1 => d
  | 1, 3 | 3, 1 => e
  | 2, 3 | 3, 2 => f
  | _, _ => false

theorem cert4 : ∀ a b c d e f : Bool, Cert (adj4 a b c d e f)
    (table4.getD (32 * a.toNat + 16 * b.toNat + 8 * c.toNat + 4 * d.toNat + 2 * e.toNat +
      f.toNat) (.inl [])) := by
  decide

theorem hasCyclicCover_fin_three (G : SimpleGraph (Fin 3)) (hG : G.Connected) :
    HasCyclicCover G := by
  classical
  refine (cert3 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 1 2))).hasCyclicCover hG
    fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [adj3, G.adj_comm] <;> exact G.adj_comm _ _

theorem hasCyclicCover_fin_four (G : SimpleGraph (Fin 4)) (hG : G.Connected) :
    HasCyclicCover G := by
  classical
  refine (cert4 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))).hasCyclicCover hG
    fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [adj4, G.adj_comm] <;> exact G.adj_comm _ _

/-- Connected graphs with three or four vertices have covers in cyclic order. -/
theorem hasCyclicCover_of_card {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) (h : Fintype.card V = 3 ∨ Fintype.card V = 4) : HasCyclicCover G := by
  rcases h with h | h
  · let e : V ≃ Fin 3 := Fintype.equivFinOfCardEq h
    let f : G ≃g G.map e.toEmbedding := Iso.map e G
    exact (hasCyclicCover_fin_three _ (f.connected_iff.1 hG)).of_iso f.symm
  · let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq h
    let f : G ≃g G.map e.toEmbedding := Iso.map e G
    exact (hasCyclicCover_fin_four _ (f.connected_iff.1 hG)).of_iso f.symm

end Eppdc
