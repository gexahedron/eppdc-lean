module

public import Eppdc.Short.Tools

/-!
# Six clique vertices, few neighbours, one deleted edge (Lemma `A2:sixlow`)

`m = 6`, `N = {1, 3}` or `N = {1, 2, 3}`, and the edge `13` is deleted.  The set of systems depends
on the exterior matching `M`.
-/

@[expose] public section

namespace Eppdc.Short

open Relation

set_option maxRecDepth 100000

/-- The case `{1⁻, 2⁻} ∈ M` of `A2:sixlow`. -/
theorem sixLow_one {adj : ℕ → ℕ → Bool} {Bs : List Block} (h : Fits 6 adj Bs)
    (hc : (constB Bs (1, false) 1 && constB Bs (2, false) 2 &&
      [0, 2, 3, 4, 5, 6].all (linkedB (Bs.flatMap Block.links) 2)) = true)
    (M : PerfMatching (Start (Fin 7))) (hM : M.mate (1, false) = (2, false)) :
    ∃ L, IsFam 6 adj L ∧ ∀ x y, Conn M (tlab 6 L) x y := by
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  refine h.exists_closes M 2 fun L hL v hv => ?_
  by_cases hv1 : v = 1
  · subst hv1
    have := reach_mate (Bs := Bs) (L := L) M (v₀ := 2) (1, false) (by
      rw [hM, tlab_const h hL (2, false) 2 c2])
    rwa [tlab_const h hL (1, false) 1 c1] at this
  · refine h.linked_of_linkedB M (c3 v ?_) hL
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- The case `{1⁻, 2⁻} ∉ M`, `{0⁻, 3⁻} ∉ M'` of `A2:sixlow`: rows 1 and 2.  The pair `{0⁻, 3⁻}`
belongs to the induced matching `M'` iff it belongs to `M`, or `0⁻` and `3⁻` are paired in `M` with
`1⁻` and `2⁻`. -/
theorem sixLow_two {adj : ℕ → ℕ → Bool} {Bs : List Block} (h : Fits 6 adj Bs)
    (hc : (constB Bs (0, false) 0 && constB Bs (3, false) 0 && constB Bs (1, false) 1 &&
      constB Bs (2, false) 1 &&
      [2, 3, 4, 5, 6].all (linkedB (Bs.flatMap Block.links) 2)) = true)
    (M : PerfMatching (Start (Fin 7))) (h1 : M.mate (1, false) ≠ (2, false))
    (h2 : M.mate (0, false) ≠ (3, false))
    (h3 : ¬ (M.mate (0, false) = (1, false) ∧ M.mate (3, false) = (2, false)))
    (h4 : ¬ (M.mate (0, false) = (2, false) ∧ M.mate (3, false) = (1, false))) :
    ∃ L, IsFam 6 adj L ∧ ∀ x y, Conn M (tlab 6 L) x y := by
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨c0, c3⟩, c1⟩, c2⟩, c4⟩ := hc
  refine h.exists_closes M 2 fun L hL v hv => ?_
  have H := h.isFam hL
  have hrest : ∀ v ≤ 6, v ≠ 0 → v ≠ 1 →
      ReflTransGen (Linked (product Bs) (tlab 6) M L) 2 v := fun v hv h0 h1 => by
    refine h.linked_of_linkedB M (c4 v ?_) hL
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  obtain ⟨k0, k1⟩ := reach_two H.paired
    (P := fun v => ReflTransGen (Linked (product Bs) (tlab 6) M L) 2 v) (reach_mate M)
    (a := (0, false)) (b := (3, false)) (c := (1, false)) (d := (2, false)) (by decide) (by decide)
    (tlab_const h hL (0, false) 0 c0) (tlab_const h hL (3, false) 0 c3)
    (tlab_const h hL (1, false) 1 c1) (tlab_const h hL (2, false) 1 c2) h2 h1 h3 h4
    fun x h0 h1 => hrest _ (H.tlab_le x) h0 h1
  by_cases hv0 : v = 0
  · exact hv0 ▸ k0
  by_cases hv1 : v = 1
  · exact hv1 ▸ k1
  · exact hrest v hv hv0 hv1

/-- The case `{1⁻, 2⁻} ∉ M`, `{0⁻, 3⁻} ∈ M'` of `A2:sixlow`: rows 3 and 4. -/
theorem sixLow_three {adj : ℕ → ℕ → Bool} {Bs : List Block} (h : Fits 6 adj Bs)
    {o₃ o₄ : List Entry} (hB : (⟨[o₃, o₄], []⟩ : Block) ∈ Bs)
    (hc : (constB Bs (0, false) 0 && constB Bs (3, false) 2 && constB Bs (1, false) 1 &&
      constB Bs (2, false) 1 &&
      [3, 4, 5, 6].all (linkedB (Bs.flatMap Block.links) 3)) = true)
    (hr₃ : (valB o₃ (4, false) 3 && valB o₃ (5, false) 0 && valB o₃ (6, false) 2) = true)
    (hr₄ : (valB o₄ (4, false) 2 && valB o₄ (5, false) 3 && valB o₄ (6, false) 0) = true)
    (hk : ∀ o ∈ [o₃, o₄], o.map Prod.fst = [(3, false), (4, false), (5, false), (6, false)])
    (M : PerfMatching (Start (Fin 7))) (h1 : M.mate (1, false) ≠ (2, false))
    (h2 : M.mate (0, false) = (3, false) ∨
      (M.mate (0, false) = (1, false) ∧ M.mate (3, false) = (2, false)) ∨
      (M.mate (0, false) = (2, false) ∧ M.mate (3, false) = (1, false))) :
    ∃ L, IsFam 6 adj L ∧ ∀ x y, Conn M (tlab 6 L) x y := by
  simp only [Bool.and_eq_true, List.all_eq_true] at hc hr₃ hr₄
  obtain ⟨⟨⟨⟨c0, c3⟩, c1⟩, c2⟩, c4⟩ := hc
  obtain ⟨⟨r4, r5⟩, r6⟩ := hr₃
  obtain ⟨⟨s4, s5⟩, s6⟩ := hr₄
  -- the link between `0⁻` and `3⁻`
  have hlink : ∀ L ∈ product Bs, Conn M (tlab 6 L) (0, false) (3, false) := by
    intro L hL
    have e : Conn M (tlab 6 L) (1, false) (2, false) := Conn.of_eq
      ((tlab_const h hL (1, false) 1 c1).trans (tlab_const h hL (2, false) 1 c2).symm)
    have m0 := Conn.mate M (tlab 6 L) (0, false)
    have m3 := Conn.mate M (tlab 6 L) (3, false)
    rcases h2 with h2 | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rwa [h2] at m0
    · rw [h2] at m0; rw [h3] at m3
      exact (m0.trans e).trans m3.symm
    · rw [h2] at m0; rw [h3] at m3
      exact (m0.trans e.symm).trans m3.symm
  refine h.exists_closes M 3 fun L hL v hv => ?_
  have H := h.isFam hL
  have t0 := tlab_const h hL (0, false) 0 c0
  have t3 := tlab_const h hL (3, false) 2 c3
  have l02 : Linked (product Bs) (tlab 6) M L 0 2 := by
    have := linked_of_conn (𝔖 := product Bs) (t := tlab 6) (hlink L hL)
    rwa [t0, t3] at this
  -- one of the labels 0 and 2 is linked to 3
  have l3 : Linked (product Bs) (tlab 6) M L 3 0 ∨ Linked (product Bs) (tlab 6) M L 3 2 := by
    obtain ⟨o, ho, hoL, hsw⟩ := h.swap hB hL
    have hout : ∀ z : Start (Fin 7), z ≠ (3, false) → z ≠ (4, false) → z ≠ (5, false) →
        z ≠ (6, false) → ((z.1 : ℕ), z.2) ∉ o.map Prod.fst := by
      intro z
      rw [hk o ho]
      revert z
      decide
    rcases List.mem_cons.1 ho with rfl | ho'
    · obtain ⟨L', hL', hoL', hrest⟩ := hsw o₄ (by simp)
      have H' := h.isFam hL'
      have a4 := tlab_val H hoL (4, false) 3 r4
      have a5 := tlab_val H hoL (5, false) 0 r5
      have a6 := tlab_val H hoL (6, false) 2 r6
      have b4 := tlab_val H' hoL' (4, false) 2 s4
      have b5 := tlab_val H' hoL' (5, false) 3 s5
      have b6 := tlab_val H' hoL' (6, false) 0 s6
      have b3 := tlab_const h hL' (3, false) 2 c3
      left
      refine ⟨(4, false), (5, false), a4, a5, fun hn => ⟨L', hL', ?_⟩⟩
      refine improve_three (d := (6, false)) (p := (0, false)) (q := (3, false)) H.paired
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (b4.trans a6.symm) (b5.trans a4.symm) (b6.trans a5.symm) ?_
        (t0.trans a5.symm) (t3.trans a6.symm) (hlink L' hL') hn
      intro z h4 h5 h6
      by_cases hz : z = (3, false)
      · rw [hz, b3, t3]
      · exact hrest z (hout z hz h4 h5 h6)
    · obtain rfl : o = o₄ := by simpa using ho'
      obtain ⟨L', hL', hoL', hrest⟩ := hsw o₃ (by simp)
      have H' := h.isFam hL'
      have a4 := tlab_val H hoL (4, false) 2 s4
      have a5 := tlab_val H hoL (5, false) 3 s5
      have a6 := tlab_val H hoL (6, false) 0 s6
      have b4 := tlab_val H' hoL' (4, false) 3 r4
      have b5 := tlab_val H' hoL' (5, false) 0 r5
      have b6 := tlab_val H' hoL' (6, false) 2 r6
      have b3 := tlab_const h hL' (3, false) 2 c3
      right
      refine ⟨(5, false), (4, false), a5, a4, fun hn => ⟨L', hL', ?_⟩⟩
      refine improve_three (d := (6, false)) (p := (3, false)) (q := (0, false)) H.paired
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (b5.trans a6.symm) (b4.trans a5.symm) (b6.trans a4.symm) ?_
        (t3.trans a4.symm) (t0.trans a6.symm) (hlink L' hL').symm hn
      intro z h5 h4 h6
      by_cases hz : z = (3, false)
      · rw [hz, b3, t3]
      · exact hrest z (hout z hz h4 h5 h6)
  have k02 : ReflTransGen (Linked (product Bs) (tlab 6) M L) 3 0 ∧
      ReflTransGen (Linked (product Bs) (tlab 6) M L) 3 2 := by
    rcases l3 with l3 | l3
    · exact ⟨.single l3, (ReflTransGen.single l3).tail l02⟩
    · exact ⟨(ReflTransGen.single l3).tail l02.symm, .single l3⟩
  have hrest : ∀ v ≤ 6, v ≠ 1 → ReflTransGen (Linked (product Bs) (tlab 6) M L) 3 v := by
    intro v hv hv1
    by_cases h0 : v = 0
    · exact h0 ▸ k02.1
    by_cases h2 : v = 2
    · exact h2 ▸ k02.2
    · refine h.linked_of_linkedB M (c4 v ?_) hL
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  by_cases hv1 : v = 1
  · rw [hv1]
    exact reach_one H.paired
      (P := fun v => ReflTransGen (Linked (product Bs) (tlab 6) M L) 3 v) (reach_mate M)
      (a := (1, false)) (b := (2, false)) (by decide) (tlab_const h hL (1, false) 1 c1)
      (tlab_const h hL (2, false) 1 c2) h1 fun x hx => hrest _ (H.tlab_le x) hx
  · exact hrest v hv hv1

/-- `A2:sixlow`, `d = 2`: `N = {1, 3}`, deleted 13. -/
theorem case_6_2_1 : Good 6 2 1 := by
  refine ⟨[0, 1, 3, 2, 4, 5, 6], by decide, isFlexible_of_exists fun M => ?_⟩
  by_cases h1 : M.mate (1, false) = (2, false)
  · exact sixLow_one (Bs := [sixLow1fix2, sixLow1bij2] ++ sideFplus 6) (by decide) (by decide) M h1
  by_cases h2 : M.mate (0, false) = (3, false) ∨
      (M.mate (0, false) = (1, false) ∧ M.mate (3, false) = (2, false)) ∨
      (M.mate (0, false) = (2, false) ∧ M.mate (3, false) = (1, false))
  · exact sixLow_three (Bs := [sixLow2fix, sixLow2r34_2] ++ sideFplus 6) (by decide)
      (o₃ := sixLow2r34_2.opts.getD 0 []) (o₄ := sixLow2r34_2.opts.getD 1 [])
      (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide) (by decide) (by decide)
      M h1 h2
  · simp only [not_or] at h2
    exact sixLow_two (Bs := [sixLow2fix, sixLow2r12_2] ++ sideFplus 6) (by decide) (by decide) M h1
      h2.1 h2.2.1 h2.2.2

/-- `A2:sixlow`, `d = 3`: `N = {1, 2, 3}`, deleted 13. -/
theorem case_6_3_1 : Good 6 3 1 := by
  refine ⟨[0, 1, 3, 2, 4, 5, 6], by decide, isFlexible_of_exists fun M => ?_⟩
  by_cases h1 : M.mate (1, false) = (2, false)
  · exact sixLow_one (Bs := [sixLow1fix3, sixLow1bij3] ++ sideFplus 6) (by decide) (by decide) M h1
  by_cases h2 : M.mate (0, false) = (3, false) ∨
      (M.mate (0, false) = (1, false) ∧ M.mate (3, false) = (2, false)) ∨
      (M.mate (0, false) = (2, false) ∧ M.mate (3, false) = (1, false))
  · exact sixLow_three (Bs := [sixLow2fix, sixLow2r34_3] ++ sideFplus 6) (by decide)
      (o₃ := sixLow2r34_3.opts.getD 0 []) (o₄ := sixLow2r34_3.opts.getD 1 [])
      (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide) (by decide) (by decide)
      M h1 h2
  · simp only [not_or] at h2
    exact sixLow_two (Bs := [sixLow2fix, sixLow2r12_3] ++ sideFplus 6) (by decide) (by decide) M h1
      h2.1 h2.2.1 h2.2.2

end Eppdc.Short
