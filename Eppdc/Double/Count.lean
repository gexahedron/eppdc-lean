module

public import Eppdc.Double.Reach
public import Eppdc.Pair.Close

/-!
# Inventories of words and relaxed systems as sums

* `ec w u v`: the coefficient of the pair `uv` in the inventory of the word `w`.
* `lc w v`: `1` if the word `w` ends at `v`, and `0` otherwise.
* `relaxed_edge_sum`, `relaxed_term_sum`, `isRelaxedSystem_of_sums`: the two counting conditions
  for (relaxed) systems as sums over all starts.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Eppdc.Double

open Eppdc.Joining

universe u

variable {V : Type u} [DecidableEq V] {a b c u v x : V} {w l q : List V}

/-- The coefficient of the pair `uv` in the inventory of a word. -/
def ec : List V → V → V → ℕ
  | a :: b :: l, u, v => (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 1 else 0) + ec (b :: l) u v
  | _, _, _ => 0

@[simp] theorem ec_nil : ec ([] : List V) u v = 0 := rfl

@[simp] theorem ec_singleton : ec [a] u v = 0 := rfl

theorem ec_cons_cons : ec (a :: b :: l) u v =
    (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 1 else 0) + ec (b :: l) u v := rfl

theorem ec_append_cons : ec (l ++ b :: q) u v = ec (l ++ [b]) u v + ec (b :: q) u v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp [ec_cons_cons]
    | cons a' l =>
      simp only [List.cons_append, ec_cons_cons] at ih ⊢
      omega

theorem ec_append_of_last (h : w.getLast? = some b) :
    ec (w ++ q) u v = ec w u v + ec (b :: q) u v := by
  obtain ⟨l, rfl⟩ := getLast?_eq_some_iff_append.1 h
  rw [List.append_assoc, List.singleton_append, ec_append_cons]

theorem ec_concat_of_last (h : w.getLast? = some b) :
    ec (w ++ [c]) u v = ec w u v + if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then 1 else 0 := by
  rw [ec_append_of_last h, ec_cons_cons, ec_singleton, add_zero]

@[simp] theorem ec_reverse : ec w.reverse u v = ec w u v := by
  induction w with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.reverse_cons, ec_concat_of_last (b := b) (by simp), ih, ec_cons_cons, add_comm]
      congr 1
      exact if_congr or_comm rfl rfl

theorem ec_pos_iff : 0 < ec w u v ↔ UsesEdge w u v := by
  induction w with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [ec_cons_cons, usesEdge_cons_cons, ← ih]
      split_ifs with h
      · simp [h]
      · simp [h]

theorem ec_eq_zero_of_not_mem (h : u ∉ w ∨ v ∉ w) : ec w u v = 0 := by
  by_contra h0
  have := (ec_pos_iff.1 (Nat.pos_of_ne_zero h0)).mem
  tauto

theorem ec_le_one (hn : w.Nodup) : ec w u v ≤ 1 := by
  induction w with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [ec_cons_cons]
      have h1 := ih (List.nodup_cons.1 hn).2
      split_ifs with h
      · have h2 : ec (b :: l) u v = 0 := ec_eq_zero_of_not_mem (by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (List.nodup_cons.1 hn).1
          · exact Or.inr (List.nodup_cons.1 hn).1)
        omega
      · omega

theorem ec_eq_ite (hn : w.Nodup) : ec w u v = if UsesEdge w u v then 1 else 0 := by
  have h1 := ec_le_one (u := u) (v := v) hn
  have h2 := ec_pos_iff (w := w) (u := u) (v := v)
  split_ifs with h
  · have := h2.2 h; omega
  · have : ¬ 0 < ec w u v := fun h3 => h (h2.1 h3)
    omega

/-- A word in which every edge is an edge of the graph is a chain. -/
theorem isChain_of_ec {G : SimpleGraph V} (h : ∀ u v, 0 < ec w u v → G.Adj u v) :
    w.IsChain G.Adj := by
  induction w with
  | nil => exact List.isChain_nil
  | cons a l ih =>
    cases l with
    | nil => exact List.isChain_singleton _
    | cons b l =>
      refine List.isChain_cons_cons.2 ⟨h a b ?_, ih fun u v huv => h u v ?_⟩
      · rw [ec_cons_cons]; simp
      · rw [ec_cons_cons]; omega

/-- `1` if the word ends at `v`. -/
def lc (w : List V) (v : V) : ℕ := if w.getLast? = some v then 1 else 0

theorem lc_of_last (h : w.getLast? = some a) : lc w v = if v = a then 1 else 0 := by
  unfold lc
  rw [h]
  simp [eq_comm]

@[simp] theorem lc_singleton : lc [a] v = if v = a then 1 else 0 := lc_of_last rfl

/-- The last letter of a word without repetition and at least two letters is not the first one. -/
theorem last_ne_head (hn : w.Nodup) (h0 : w.head? = some a) (hl : 2 ≤ w.length) :
    w.getLast? ≠ some a := fun h => by
  rw [eq_singleton_of_last hn h0 h] at hl
  simp at hl

theorem lc_eq_zero_of_nontrivial (hn : w.Nodup) (h0 : w.head? = some a) (hl : 2 ≤ w.length) :
    lc w a = 0 
    := ite_eq_right (last_ne_head hn h0 hl)

variable {D E : OGraph V} {free : Set (Start V)} {σ : Start V → List V} {s : Start V}

theorem card_filter_usesEdge {T : Finset (Start V)} (h : ∀ s ∈ T, (σ s).Nodup) (u v : V) :
    (T.filter fun s => UsesEdge (σ s) u v).card = ∑ s ∈ T, ec (σ s) u v := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun s hs => (ec_eq_ite (h s hs)).symm

theorem card_filter_last (T : Finset (Start V)) (v : V) :
    (T.filter fun s => (σ s).getLast? = some v).card = ∑ s ∈ T, lc (σ s) v := by
  rw [Finset.card_filter]; rfl

theorem relaxed_isPath (hσ : IsRelaxedSystem D free σ) (hs : s.1 ∈ D.verts) :
    IsPathFrom D s.1 (σ s) := Pair.relaxed_isPathFrom hσ (OGraph.mem_starts.2 hs)

theorem relaxed_edge_sum (hσ : IsRelaxedSystem D free σ) (h : D.graph.Adj u v) :
    ∑ s ∈ D.starts, ec (σ s) u v = 2 := by
  rw [← hσ.edge_twice u v h, card_filter_usesEdge]
  exact fun s hs => (relaxed_isPath hσ (OGraph.mem_starts.1 hs)).2.2

theorem relaxed_term_sum (hσ : IsRelaxedSystem D free σ) (h : v ∈ D.verts) :
    ∑ s ∈ D.starts, lc (σ s) v = 2 := by
  rw [← hσ.term_twice v h, card_filter_last]

theorem system_edge_sum (hσ : IsSystem D σ) (h : D.graph.Adj u v) :
    ∑ s ∈ D.starts, ec (σ s) u v = 2 :=
  relaxed_edge_sum (Pair.isRelaxedSystem_of_isSystem hσ ∅) h

theorem system_term_sum (hσ : IsSystem D σ) (h : v ∈ D.verts) :
    ∑ s ∈ D.starts, lc (σ s) v = 2 :=
  relaxed_term_sum (Pair.isRelaxedSystem_of_isSystem hσ ∅) h

/-- A relaxed system from the two sums. -/
theorem isRelaxedSystem_of_sums (harm : ∀ s ∈ D.starts, s ∉ free → IsArm D s (σ s))
    (hpath : ∀ s ∈ D.starts, s ∈ free → IsPathFrom D s.1 (σ s))
    (hedge : ∀ u v, D.graph.Adj u v → ∑ s ∈ D.starts, ec (σ s) u v = 2)
    (hterm : ∀ v ∈ D.verts, ∑ s ∈ D.starts, lc (σ s) v = 2) : IsRelaxedSystem D free σ where
  arm := harm
  path := hpath
  edge_twice u v h := by
    rw [← hedge u v h, card_filter_usesEdge]
    intro s hs
    by_cases hf : s ∈ free
    · exact (hpath s hs hf).2.2
    · exact (harm s hs hf).nodup
  term_twice v h := by rw [← hterm v h, card_filter_last]

/-- A relaxed system without free starts is a system. -/
theorem isSystem_of_relaxed (h : IsRelaxedSystem D ∅ σ) : IsSystem D σ where
  arm s hs := h.arm s hs (Set.notMem_empty s)
  edge_twice := h.edge_twice
  term_twice := h.term_twice

/-- Splitting off the two starts of a vertex in a sum over starts. -/
theorem sum_starts_erase {W : Finset V} (hx : x ∈ W) (f : Start V → ℕ) :
    ∑ s ∈ W ×ˢ (Finset.univ : Finset Bool), f s =
      f (x, true) + f (x, false) + ∑ s ∈ W.erase x ×ˢ (Finset.univ : Finset Bool), f s := by
  rw [Finset.sum_product, Finset.sum_product, ← Finset.add_sum_erase W _ hx]
  simp

theorem mem_prod_univ {W : Finset V} : s ∈ W ×ˢ (Finset.univ : Finset Bool) ↔ s.1 ∈ W := by simp

/-- Letters of paths are vertices. -/
theorem path_mem_verts (h : IsPathFrom D v w) (hv : v ∈ D.verts) : ∀ u ∈ w, u ∈ D.verts :=
  mem_verts_of_isChain h.2.1 fun x hx => by
    rw [h.1] at hx
    obtain rfl : v = x := by simpa using hx
    exact hv

end Eppdc.Double
