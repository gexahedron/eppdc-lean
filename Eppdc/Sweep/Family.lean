module

public import Eppdc.Sweep.Words

/-!
# The family `Φ` of Lemma `cuts:sweep` is a double system

* `Setup.first_path`, `Setup.first_sign`: paths and signs of the first parts.
* `Setup.edge_twice`: every edge lies on exactly two of the first parts and arms of `Σ`.
* `Setup.isRelaxedSystem`: `Φ` is a relaxed system in which only the path at `G` is free.
-/

@[expose] public section

namespace Eppdc.Sweep

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

variable {V : Type u} {E : OGraph V} {v x j : V} {J N U : Finset V} {opt : Bool}

namespace Setup

section Basic

variable (S : Setup E v x j J N U opt) (c : Choice E N U)
include S

theorem hd_lt_x (a : Option {t // t ∈ N}) : E.rank (hd v a) < E.rank x := by
  rcases a with _ | t
  · exact S.v_lt_x
  · exact S.lt_x _ (S.N_sub t.2)

theorem hd_adj (a : Option {t // t ∈ N}) : E.graph.Adj (hd v a) x := by
  rcases a with _ | t
  · exact S.adj_vx
  · exact ((S.mem_N _).1 t.2).2.1.symm

theorem hd_lt (t : {t // t ∈ N}) : E.rank (hd v (c.p (some t))) < E.rank t.1 := by
  rcases h : c.p (some t) with _ | t'
  · exact S.v_lt _ (S.N_sub t.2)
  · exact c.p_lt t t' h

omit S in
theorem ne_of_rank_lt {a b : V} (h : E.rank a < E.rank b) : a ≠ b := fun e => by
  rw [e] at h; exact lt_irrefl _ h

/-! ### Paths and signs -/

theorem first_path (i : Idx J N U j) :
    IsPathFrom E (startOf v x c i).1 (first v x opt c i) := by
  have hvj := S.ne_v S.j_mem
  have hxj := S.ne_x S.j_mem
  have hvx := S.v_ne_x
  rcases i with (_ | t) | (u | _ | _) | _ | _ | k
  · have h1 := S.hd_adj (c.p none)
    exact ⟨rfl, by simp [first, h1], by simp [first, h1.ne]⟩
  · have h1 := S.hd_adj (c.p (some t))
    have h2 := ne_of_rank_lt (S.hd_lt c t)
    have h3 := ((S.mem_N _).1 t.2).2.1
    exact ⟨rfl, by simp [first, h1, h3], by simp [first, h1.ne, h2, h3.ne]⟩
  · have h1 := ((S.mem_U _).1 u.2).2.2
    rcases h : c.ρ (Sum.inl u) with m | m
    · have h2 := ((S.mem_U _).1 m.2).2.2
      have h3 := ne_of_rank_lt (c.ρ_lt u m h)
      exact ⟨rfl, by simp [first, Q, h, h1.symm, h2], by simp [first, Q, h, h1.ne', h2.ne, h3.symm]⟩
    · exact ⟨rfl, by simp [first, Q, h, h1.symm], by simp [first, Q, h, h1.ne']⟩
  · rcases h : c.ρ (Sum.inr false) with m | m
    · have h2 := ((S.mem_U _).1 m.2).2.2
      exact ⟨rfl, by simp [first, Q, h, S.adj_vj.symm, h2],
        by simp [first, Q, h, hvj, h2.ne, (S.U_ne m.2).symm]⟩
    · exact ⟨rfl, by simp [first, Q, h, S.adj_vj.symm], by simp [first, Q, h, hvj]⟩
  · rcases h : c.ρ (Sum.inr true) with m | m
    · have h2 := ((S.mem_U _).1 m.2).2.2
      have h3 := (S.ne_x (S.U_sub m.2)).symm
      cases opt
      · exact ⟨rfl, by simp [first, Q, h, S.adj_vj.symm, S.adj_xj, h2],
          by simp [first, Q, h, hvj, h2.ne, (S.U_ne m.2).symm, hxj.symm, hvx.symm, h3]⟩
      · exact ⟨rfl, by simp [first, Q, h, S.adj_vx.symm, h2],
          by simp [first, Q, h, h2.ne, hvx.symm, h3]⟩
    · cases opt
      · exact ⟨rfl, by simp [first, Q, h, S.adj_vj.symm, S.adj_xj],
          by simp [first, Q, h, hvj, hxj.symm, hvx.symm]⟩
      · exact ⟨rfl, by simp [first, Q, h, S.adj_vx.symm], by simp [first, Q, h, hvx.symm]⟩
  · cases opt
    · exact ⟨rfl, by simp [first, S.adj_vx, S.adj_xj], by simp [first, hvj.symm, hxj.symm, hvx]⟩
    · exact ⟨rfl, by simp [first, S.adj_vj], by simp [first, hvj.symm]⟩
  · exact ⟨rfl, by simp [first], by simp [first]⟩
  · exact ⟨rfl, by simp [first], by simp [first]⟩

theorem first_sign (i : Idx J N U j) (hi : startOf v x c i ∉ ({(v, false)} : Set (Start V))) :
    ∀ y ∈ (first v x opt c i).tail, SignOK E (startOf v x c i) y := by
  rcases i with (_ | t) | (u | _ | _) | _ | _ | k
  · have h1 := S.hd_lt_x (c.p none)
    simpa [first, startOf] using h1
  · have h1 := S.hd_lt_x (c.p (some t))
    have h2 := S.hd_lt c t
    simpa [first, startOf] using ⟨h1, h2⟩
  · have h1 := S.v_lt _ (S.U_sub u.2)
    rcases h : c.ρ (Sum.inl u) with m | m
    · simpa [first, startOf, Q, h] using ⟨h1, c.ρ_lt u m h⟩
    · simpa [first, startOf, Q, h] using h1
  · have h1 := S.v_lt _ S.j_mem
    rcases h : c.ρ (Sum.inr false) with m | m
    · simpa [first, startOf, Q, h] using ⟨h1, S.U_lt m.2⟩
    · simpa [first, startOf, Q, h] using h1
  · have h1 := S.lt_x _ S.j_mem
    have h2 := S.v_lt_x
    rcases h : c.ρ (Sum.inr true) with m | m
    · have h3 := S.lt_x _ (S.U_sub m.2)
      cases opt
      · simpa [first, startOf, Q, h] using ⟨h1, h2, h3⟩
      · simpa [first, startOf, Q, h] using ⟨h2, h3⟩
    · cases opt
      · simpa [first, startOf, Q, h] using ⟨h1, h2⟩
      · simpa [first, startOf, Q, h] using h2
  · exact absurd rfl hi
  · simp [first]
  · simp [first]

omit S in
/-- The first part of a word that is continued ends at the vertex which it feeds. -/
theorem first_last (k : JIdx J N U j) :
    (first v x opt c (own c k)).getLast? = some (jstart k).1 := by
  rcases k with t | u | _ | k
  · simp [first, own, jstart]
  · simp [first, own, jstart, List.getLast?_append]
  · cases opt <;> simp [first, own, jstart]
  · simp [first, own, jstart]

/-- The vertices that follow in the arm at a start of `J` avoid the first part of the word that
feeds it, and they satisfy its sign condition. -/
theorem cont_ok (k : JIdx J N U j) {y : V} (hy : y ∈ J) (hs : SignOK E (jstart k) y) :
    y ∉ first v x opt c (own c k) ∧ (startOf v x c (own c k) ∉ ({(v, false)} : Set (Start V)) →
      SignOK E (startOf v x c (own c k)) y) := by
  have h1 := S.ne_v hy
  have h2 := S.ne_x hy
  have h3 := hs.ne_origin
  rcases k with t | u | _ | k
  · have h4 := S.hd_lt c t
    have h5 : E.rank t.1 < E.rank y := by simpa [jstart] using hs
    have h6 := (ne_of_rank_lt (h4.trans h5)).symm
    refine ⟨by simpa [first, own] using ⟨h6, h2, h3⟩, fun _ => ?_⟩
    simpa [startOf, own] using h4.trans h5
  · have h5 : E.rank y < E.rank u.1 := by simpa [jstart] using hs
    have h3 : y ≠ u.1 := h3
    have hj : y ≠ j := ne_of_rank_lt (h5.trans (S.U_lt u.2))
    rcases hb : c.ρ.symm (Sum.inl u) with b | _ | _
    · have h6 := h5.trans (c.ρ_lt b u (by rw [← hb]; simp))
      refine ⟨?_, fun _ => ?_⟩
      · simp only [own, first]
        rw [hb]
        simp only [Q, ← hb, Equiv.apply_symm_apply]
        simp [h1, h3, ne_of_rank_lt h6]
      · simp only [own, hb]; simpa [startOf] using h6
    · refine ⟨?_, fun _ => ?_⟩
      · simp only [own, first]
        rw [hb]
        simp only [Q, ← hb, Equiv.apply_symm_apply]
        simp [h1, h3, hj]
      · simp only [own, hb]; simpa [startOf] using h5.trans (S.U_lt u.2)
    · refine ⟨?_, fun _ => ?_⟩
      · simp only [own, first]
        rw [hb]
        simp only [Q, ← hb, Equiv.apply_symm_apply]
        cases opt <;> simp [h1, h2, h3, hj]
      · simp only [own, hb]; simpa [startOf] using S.lt_x _ hy
  · have h3 : y ≠ j := h3
    refine ⟨?_, fun h => absurd rfl h⟩
    cases opt <;> simp [first, own, h1, h2, h3]
  · have h3 : y ≠ k.1.1 := h3
    exact ⟨by simpa [first, own] using h3, fun _ => hs⟩

end Basic

end Setup

end Eppdc.Sweep
