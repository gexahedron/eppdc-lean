module

public import Eppdc.Short.Tools

/-!
# Six clique vertices and two deleted edges (Lemma `A2:sixtwo`)

`m = 6`, `N = {1, 3, 4, 5}` or `N = {1, 2, 3, 4, 5}`, and the edges `13`, `45` are deleted.  The left
side is `D₆(2; 13)` or `D₆(-; 13)`.  The words at the positive starts are the reflections of words
`L₀, …, L₆`, which depend on the exterior matching: the start `i⁻` before the reflection is the
start `(6 - i)⁺`.
-/

@[expose] public section

namespace Eppdc.Short

open Relation

set_option maxRecDepth 100000

/-- The case `{0⁻, 1⁻} ∉ M̂` of `A2:sixtwo`. -/
theorem sixTwo_one {adj : ℕ → ℕ → Bool} {Bs : List Block} (h : Fits 6 adj Bs)
    (hc : (constB Bs (6, true) 6 && constB Bs (5, true) 6 &&
      [0, 1, 2, 3, 4, 5].all (linkedB (Bs.flatMap Block.links) 0)) = true)
    (M : PerfMatching (Start (Fin 7))) (hM : M.mate (6, true) ≠ (5, true)) :
    ∃ L, IsFam 6 adj L ∧ ∀ x y, Conn M (tlab 6 L) x y := by
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  refine h.exists_closes M 0 fun L hL v hv => ?_
  have H := h.isFam hL
  have hrest : ∀ v ≤ 6, v ≠ 6 →
      ReflTransGen (Linked (product Bs) (tlab 6) M L) 0 v := fun v hv h0 => by
    refine h.linked_of_linkedB M (c3 v ?_) hL
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  by_cases hv1 : v = 6
  · rw [hv1]
    exact reach_one H.paired
      (P := fun v => ReflTransGen (Linked (product Bs) (tlab 6) M L) 0 v) (reach_mate M)
      (a := (6, true)) (b := (5, true)) (by decide) (tlab_const h hL (6, true) 6 c1)
      (tlab_const h hL (5, true) 6 c2) hM fun x hx => hrest _ (H.tlab_le x) hx
  · exact hrest v hv hv1

/-- The case `{0⁻, 1⁻} ∈ M̂`, `{2⁻, 3⁻} ∉ M̂` of `A2:sixtwo`. -/
theorem sixTwo_two {adj : ℕ → ℕ → Bool} {Bs : List Block} (h : Fits 6 adj Bs)
    (hc : (constB Bs (6, true) 6 && constB Bs (4, true) 6 && constB Bs (5, true) 5 &&
      constB Bs (3, true) 5 &&
      [0, 1, 2, 3, 4].all (linkedB (Bs.flatMap Block.links) 0)) = true)
    (M : PerfMatching (Start (Fin 7))) (h1 : M.mate (6, true) = (5, true))
    (h2 : M.mate (4, true) ≠ (3, true)) :
    ∃ L, IsFam 6 adj L ∧ ∀ x y, Conn M (tlab 6 L) x y := by
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨c0, c3⟩, c1⟩, c2⟩, c4⟩ := hc
  refine h.exists_closes M 0 fun L hL v hv => ?_
  have H := h.isFam hL
  have hrest : ∀ v ≤ 6, v ≠ 6 → v ≠ 5 →
      ReflTransGen (Linked (product Bs) (tlab 6) M L) 0 v := fun v hv h0 h1 => by
    refine h.linked_of_linkedB M (c4 v ?_) hL
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have h1' : M.mate (5, true) = (6, true) := M.mate_eq_comm.1 h1
  obtain ⟨k0, k1⟩ := reach_two H.paired
    (P := fun v => ReflTransGen (Linked (product Bs) (tlab 6) M L) 0 v) (reach_mate M)
    (a := (6, true)) (b := (4, true)) (c := (5, true)) (d := (3, true)) (by decide) (by decide)
    (tlab_const h hL (6, true) 6 c0) (tlab_const h hL (4, true) 6 c3)
    (tlab_const h hL (5, true) 5 c1) (tlab_const h hL (3, true) 5 c2)
    (by rw [h1]; decide) (by rw [h1']; decide) (fun e => h2 e.2)
    (fun e => absurd (h1.symm.trans e.1) (by decide))
    fun x h0 h1 => hrest _ (H.tlab_le x) h0 h1
  by_cases hv0 : v = 6
  · exact hv0 ▸ k0
  by_cases hv1 : v = 5
  · exact hv1 ▸ k1
  · exact hrest v hv hv0 hv1

/-- The case `{0⁻, 1⁻}, {2⁻, 3⁻} ∈ M̂` of `A2:sixtwo`. -/
theorem sixTwo_three {adj : ℕ → ℕ → Bool} {Bs : List Block} (h : Fits 6 adj Bs)
    (hc : (constB Bs (6, true) 6 && constB Bs (5, true) 5 && constB Bs (4, true) 5 &&
      constB Bs (3, true) 4 &&
      [0, 1, 2, 3, 4].all (linkedB (Bs.flatMap Block.links) 0)) = true)
    (M : PerfMatching (Start (Fin 7))) (h1 : M.mate (6, true) = (5, true))
    (h2 : M.mate (4, true) = (3, true)) :
    ∃ L, IsFam 6 adj L ∧ ∀ x y, Conn M (tlab 6 L) x y := by
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩ := hc
  refine h.exists_closes M 0 fun L hL v hv => ?_
  have hrest : ∀ v ≤ 4, ReflTransGen (Linked (product Bs) (tlab 6) M L) 0 v := fun v hv => by
    refine h.linked_of_linkedB M (c4 v ?_) hL
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have k5 : ReflTransGen (Linked (product Bs) (tlab 6) M L) 0 5 := by
    have := reach_mate (Bs := Bs) (L := L) M (v₀ := 0) (4, true) (by
      rw [h2, tlab_const h hL (3, true) 4 c3]; exact hrest 4 le_rfl)
    rwa [tlab_const h hL (4, true) 5 c2] at this
  have k6 : ReflTransGen (Linked (product Bs) (tlab 6) M L) 0 6 := by
    have := reach_mate (Bs := Bs) (L := L) M (v₀ := 0) (6, true) (by
      rw [h1, tlab_const h hL (5, true) 5 c1]; exact k5)
    rwa [tlab_const h hL (6, true) 6 c0] at this
  rcases Nat.lt_or_ge 4 v with h' | h'
  · obtain rfl | rfl : v = 5 ∨ v = 6 := by omega
    · exact k5
    · exact k6
  · exact hrest v h'

/-- `A2:sixtwo`, `d = 4`: `N = {1, 3, 4, 5}`, deleted 13 and 45. -/
theorem case_6_4_2 : Good 6 4 2 := by
  refine ⟨[0, 1, 5, 2, 3, 4, 6], by decide, isFlexible_of_exists fun M => ?_⟩
  by_cases h1 : M.mate (6, true) = (5, true)
  · by_cases h2 : M.mate (4, true) = (3, true)
    · exact sixTwo_three (Bs := sideD6_2_13 ++ [sixTwo3fix, sixTwo3].map (·.refl 6)) (by decide)
        (by decide) M h1 h2
    · exact sixTwo_two (Bs := sideD6_2_13 ++ [sixTwo2fix, nearSix].map (·.refl 6)) (by decide)
        (by decide) M h1 h2
  · exact sixTwo_one (Bs := sideD6_2_13 ++ [sixTwo1fix, sixTwo1, nearSix].map (·.refl 6))
      (by decide) (by decide) M h1

/-- `A2:sixtwo`, `d = 5`: `N = {1, 2, 3, 4, 5}`, deleted 13 and 45. -/
theorem case_6_5_2 : Good 6 5 2 := by
  refine ⟨[0, 1, 5, 2, 3, 4, 6], by decide, isFlexible_of_exists fun M => ?_⟩
  by_cases h1 : M.mate (6, true) = (5, true)
  · by_cases h2 : M.mate (4, true) = (3, true)
    · exact sixTwo_three (Bs := sideD6_none_13 ++ [sixTwo3fix, sixTwo3].map (·.refl 6)) (by decide)
        (by decide) M h1 h2
    · exact sixTwo_two (Bs := sideD6_none_13 ++ [sixTwo2fix, nearSix].map (·.refl 6)) (by decide)
        (by decide) M h1 h2
  · exact sixTwo_one (Bs := sideD6_none_13 ++ [sixTwo1fix, sixTwo1, nearSix].map (·.refl 6))
      (by decide) (by decide) M h1

end Eppdc.Short
