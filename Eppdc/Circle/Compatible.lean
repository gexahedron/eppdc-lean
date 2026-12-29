module

public import Eppdc.Circle.Cover

/-!
# Compatible covers

Corollary `cor:compatible`: a graph without isolated vertices has a perfect path double cover in
which the two end edges at every vertex are distinct if and only if it has no vertex of degree one.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

variable {V : Type u}

/-- The neighbour at an end of a nontrivial member is adjacent to the end. -/
lemma PathFamily.adj_endNbr {G : SimpleGraph V} {ι : Type*} (P : PathFamily G ι) (x : ι × Bool)
    (h : ¬ (P.walk x.1).Nil) : G.Adj (P.endVert x) (P.endNbr x) := by
  obtain ⟨i, b⟩ := x
  cases b
  · exact Walk.adj_snd h
  · exact (Walk.adj_penultimate h).symm

/-- The two ends of a trivial member have the same vertex and the same neighbour entry. -/
lemma PathFamily.ends_of_nil {G : SimpleGraph V} {ι : Type*} (P : PathFamily G ι) (i : ι)
    (h : (P.walk i).Nil) : P.endVert (i, false) = P.endVert (i, true) ∧
      P.endNbr (i, false) = P.endNbr (i, true) := by
  have hl := Walk.length_eq_zero_iff.2 h
  refine ⟨h.eq, ?_⟩
  change (P.walk i).getVert 1 = (P.walk i).getVert ((P.walk i).length - 1)
  rw [Walk.getVert_of_length_le _ (by omega), Walk.getVert_of_length_le _ (by omega)]

/-- Corollary `cor:compatible`, necessity: a compatible cover forces minimum degree at least two. -/
theorem degree_ne_one_of_compatible [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ι : Type*} [Fintype ι] (P : PathFamily G ι) (hP : P.IsPPDC)
    (hc : P.IsCompatible) (v : V) : G.degree v ≠ 1 := by
  classical
  intro hd
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hd
  have hu : ∀ u, G.Adj v u → u = w := fun u h => by
    rw [← mem_neighborFinset, hw] at h
    exact Finset.mem_singleton.1 h
  have hnil : ∀ i, ¬ (P.walk i).Nil := fun i h =>
    hc (i, false) (i, true) (by simp) (P.ends_of_nil i h).1 (P.ends_of_nil i h).2
  obtain ⟨x, y, hxy, h⟩ := Finset.card_eq_two.1 (hP.end_twice v)
  have hx : P.endVert x = v := by
    have : x ∈ ({x, y} : Finset _) := by simp
    rw [← h] at this
    exact (Finset.mem_filter.1 this).2
  have hy : P.endVert y = v := by
    have : y ∈ ({x, y} : Finset _) := by simp
    rw [← h] at this
    exact (Finset.mem_filter.1 this).2
  refine hc x y hxy (hx.trans hy.symm) ?_
  have h1 := P.adj_endNbr x (hnil _)
  have h2 := P.adj_endNbr y (hnil _)
  rw [hx] at h1
  rw [hy] at h2
  exact (hu _ h1).trans (hu _ h2).symm

/-- Corollary `cor:compatible`. -/
theorem exists_compatible_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ v, ∃ w, G.Adj v w) :
    (∃ (ι : Type u) (_ : Fintype ι) (P : PathFamily G ι), P.IsPPDC ∧ P.IsCompatible) ↔
      ∀ v, G.degree v ≠ 1 := by
  classical
  constructor
  · rintro ⟨ι, hι, P, hP, hc⟩ v
    exact degree_ne_one_of_compatible G P hP hc v
  · intro hd
    obtain ⟨ι, hι, P, hP⟩ := exists_circleCover G (Fintype.equivFin V)
    refine ⟨ι, hι, P, hP.ppdc, fun x y hxy hv hn => ?_⟩
    obtain ⟨a, b, hab, ha, hb, hf, hl⟩ := hP.ends _ (hG (P.endVert x))
    have hne : P.endNbr a ≠ P.endNbr b := by
      intro h
      apply hd (P.endVert x)
      refine Finset.card_eq_one.2 ⟨P.endNbr a, ?_⟩
      ext u
      rw [mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro hu
        exact Circle.cwDist_inj _ (le_antisymm (h ▸ hl.2 u hu) (hf.2 u hu))
      · rintro rfl
        exact hf.1
    have hset : ({a, b} : Finset (ι × Bool)) =
        Finset.univ.filter fun z => P.endVert z = P.endVert x := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · simpa using ha
        · obtain rfl := Finset.mem_singleton.1 hz
          simpa using hb
      · rw [hP.ppdc.end_twice, Finset.card_pair hab]
    have hx : x ∈ ({a, b} : Finset (ι × Bool)) := by rw [hset]; simp
    have hy : y ∈ ({a, b} : Finset (ι × Bool)) := by rw [hset]; simp [hv]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact hne hn
    · exact hne hn.symm
    · exact hxy rfl

end Eppdc
