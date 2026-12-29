module

public import Eppdc.Long.Tools

/-!
# Universal vertices (Section `s:universal`)

* `mem_arm_of_universal`: if `u` is adjacent to all other vertices, then `u` lies on the arm at `v⁺`
  of every system, for every `v < u`.
* `flexibleSet_of_universal`: consequently a flexible order whose smallest vertex is `v` gives a fully
  linked single unit, if some vertex other than `v` is universal.
-/

@[expose] public section

namespace Eppdc.Long

open SimpleGraph Joining

universe u

variable {V : Type u} [DecidableEq V]

/-- The number of edges at `u` on a path, together with the ends of the path at `u`. -/
theorem star_count {w : List V} (hn : w.Nodup) (u : V) (S : Finset V) :
    (S.filter fun y => UsesEdge w u y).card + (if w.getLast? = some u then 1 else 0) +
      (if w.head? = some u then 1 else 0) ≤ 2 ∧
    (u ∉ w → (S.filter fun y => UsesEdge w u y).card + (if w.getLast? = some u then 1 else 0) = 0) := by
  constructor
  · by_cases hu : u ∈ w
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem hu
      obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hn
      have huB : u ∉ B := (List.nodup_cons.1 n2).1
      have huA : u ∉ A := fun h => n3 u h u (by simp) rfl
      have k1 : ∀ y, UsesEdge (u :: B) u y → B.head? = some y := by
        intro y h
        cases B with
        | nil => simp at h
        | cons b l =>
          rcases usesEdge_cons_cons.1 h with (⟨-, rfl⟩ | ⟨rfl, -⟩) | h
          · rfl
          · simp at huB
          · exact absurd h.mem.1 huB
      have k2 : ∀ y, UsesEdge (A ++ [u]) u y → A.getLast? = some y := by
        intro y h
        rcases List.eq_nil_or_concat A with rfl | ⟨A', a, rfl⟩
        · simp at h
        · rw [List.concat_eq_append] at *
          rcases (usesEdge_concat_of_last (b := a) (by simp)).1 h with h | ⟨rfl, -⟩ | ⟨-, rfl⟩
          · exact absurd h.mem.1 huA
          · simp at huA
          · simp
      have k3 : (S.filter fun y => UsesEdge (A ++ u :: B) u y) ⊆
          A.getLast?.toFinset ∪ B.head?.toFinset := by
        intro y hy
        rcases usesEdge_append_cons.1 (Finset.mem_filter.1 hy).2 with h | h
        · exact Finset.mem_union_left _ (by simp [k2 y h])
        · exact Finset.mem_union_right _ (by simp [k1 y h])
      have k4 := (Finset.card_le_card k3).trans (Finset.card_union_le _ _)
      have k5 : A.getLast?.toFinset.card + (if (A ++ u :: B).head? = some u then 1 else 0) ≤ 1 := by
        cases A with
        | nil => simp
        | cons a l =>
          have h1 : a ≠ u := by rintro rfl; simp at huA
          have h2 : ((a :: l) ++ u :: B).head? = some a := rfl
          rw [h2, ite_eq_right (by simpa using h1)]
          cases (a :: l).getLast? <;> simp
      have k6 : B.head?.toFinset.card + (if (A ++ u :: B).getLast? = some u then 1 else 0) ≤ 1 := by
        rw [getLast?_cut]
        cases B with
        | nil => simp
        | cons b l =>
          rw [List.getLast?_cons_cons, ite_eq_right fun h => huB (List.mem_of_getLast? h)]
          simp
      omega
    · have h1 : (S.filter fun y => UsesEdge w u y) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun y _ h => hu h.mem.1
      rw [h1, ite_eq_right fun h => hu (List.mem_of_getLast? h), ite_eq_right fun h => hu (List.mem_of_head? h)]
      simp
  · intro hu
    have h1 : (S.filter fun y => UsesEdge w u y) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun y _ h => hu h.mem.1
    rw [h1, ite_eq_right fun h => hu (List.mem_of_getLast? h)]
    simp

variable {E : OGraph V} {σ : Start V → List V} {u v : V}

omit [DecidableEq V] in
theorem notMem_arm {s : Start V} {w : List V} (h : IsArm E s w) (hne : u ≠ s.1)
    (hs : ¬ SignOK E s u) : u ∉ w := fun hu => by
  have h1 : w = s.1 :: w.tail := List.eq_cons_of_mem_head? h.1
  rw [h1] at hu
  rcases List.mem_cons.1 hu with e | hu
  · exact hne e
  · exact hs (h.sign u hu)

/-- **Section `s:universal`.**  If `u` is adjacent to all other vertices of `E`, then `u` lies on the
arm at `v⁺` of every system, for every vertex `v < u`. -/
theorem mem_arm_of_universal (h : IsSystem E σ) (hu : u ∈ E.verts) (hv : v ∈ E.verts)
    (hvu : E.rank v < E.rank u) (huniv : ∀ y ∈ E.verts, y ≠ u → E.graph.Adj u y) :
    u ∈ σ (v, true) := by
  by_contra hno
  let f : Start V → ℕ := fun s => (E.verts.filter fun y => UsesEdge (σ s) u y).card +
    if (σ s).getLast? = some u then 1 else 0
  have harm : ∀ (w : V) (b : Bool), w ∈ E.verts → IsArm E (w, b) (σ (w, b)) := fun w b hw =>
    h.arm (w, b) (OGraph.mem_starts.2 hw)
  have hzero : ∀ (w : V) (b : Bool), w ∈ E.verts → u ∉ σ (w, b) → f (w, b) = 0 := fun w b hw hn =>
    (star_count (harm w b hw).nodup u E.verts).2 hn
  -- the total number
  have h1 : ∑ s ∈ E.starts, f s = 2 * E.verts.card := by
    have e1 : ∑ s ∈ E.starts, (E.verts.filter fun y => UsesEdge (σ s) u y).card =
        ∑ y ∈ E.verts, (E.starts.filter fun s => UsesEdge (σ s) u y).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have e2 : (E.starts.filter fun s => UsesEdge (σ s) u u).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun s hs hus => ((h.arm s hs).adj_of_usesEdge hus).ne rfl
    have e3 : ∑ y ∈ E.verts.erase u, (E.starts.filter fun s => UsesEdge (σ s) u y).card =
        ∑ _y ∈ E.verts.erase u, 2 := Finset.sum_congr rfl fun y hy =>
      h.edge_twice u y (huniv y (Finset.mem_erase.1 hy).2 (Finset.mem_erase.1 hy).1)
    have e4 := h.term_twice u hu
    rw [Finset.card_filter] at e4
    change ∑ s ∈ E.starts, (_ + _) = _
    rw [Finset.sum_add_distrib, e1, e4, ← Finset.add_sum_erase _ _ hu, e2, e3, Finset.sum_const,
      Finset.card_erase_of_mem hu]
    have := Finset.card_pos.2 ⟨u, hu⟩
    simp only [smul_eq_mul]
    omega
  have h2 : ∑ s ∈ E.starts, f s = ∑ w ∈ E.verts, (f (w, true) + f (w, false)) := by
    unfold OGraph.starts
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun w _ => Fintype.sum_bool _
  have h3 : ∀ w ∈ E.verts, f (w, true) + f (w, false) ≤ 2 := by
    intro w hw
    have b1 : ∀ b, f (w, b) + (if (σ (w, b)).head? = some u then 1 else 0) ≤ 2 := fun b =>
      (star_count (harm w b hw).nodup u E.verts).1
    have b2 := b1 true
    have b3 := b1 false
    by_cases hwu : w = u
    · subst hwu
      rw [(harm w true hw).1, ite_eq_left rfl] at b2
      rw [(harm w false hw).1, ite_eq_left rfl] at b3
      omega
    · rcases lt_or_gt_of_ne (rank_ne hw hu hwu) with hlt | hlt
      · have := hzero w false hw (notMem_arm (harm w false hw) (Ne.symm hwu) fun hs => by
          have := signOK_false.1 hs
          omega)
        omega
      · have := hzero w true hw (notMem_arm (harm w true hw) (Ne.symm hwu) fun hs => by
          have := signOK_true.1 hs
          omega)
        omega
  have h4 : ∑ w ∈ E.verts, (f (w, true) + f (w, false)) < ∑ _w ∈ E.verts, 2 := by
    refine Finset.sum_lt_sum h3 ⟨v, hv, ?_⟩
    have hvu' : u ≠ v := by rintro rfl; exact lt_irrefl _ hvu
    rw [hzero v true hv hno, hzero v false hv (notMem_arm (harm v false hv) hvu' fun hs => by
      have := signOK_false.1 hs
      omega)]
    decide
  rw [← h2, h1, Finset.sum_const, smul_eq_mul] at h4
  omega

/-- A flexible order whose smallest vertex is `v` gives a fully linked single unit, if a vertex other
than `v` is adjacent to all other vertices. -/
theorem flexibleSet_of_universal (h : IsFlexible E) (hu : u ∈ E.verts) (hv : v ∈ E.verts)
    (hvu : E.rank v < E.rank u) (huniv : ∀ y ∈ E.verts, y ≠ u → E.graph.Adj u y) :
    FlexibleSet E {σ | IsSystem E σ ∧ σ (v, true) ≠ [v]} := by
  refine ⟨fun σ hσ => hσ.1, fun M => ?_⟩
  obtain ⟨σ, hσ, hc⟩ := h M
  refine ⟨σ, ⟨hσ, fun e => ?_⟩, hc⟩
  have h1 := mem_arm_of_universal hσ hu hv hvu huniv
  rw [e, List.mem_singleton] at h1
  subst h1
  exact lt_irrefl _ hvu

end Eppdc.Long
