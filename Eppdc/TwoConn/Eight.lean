module

public import Eppdc.TwoConn.Orders

/-!
# One graph with eight vertices (Lemma `ind:eight`)

The four vertices `w, p, t, q` induce the paw of `lem:four`; the four-clique `y, a, b, x` is appended
by `lem:kfour` in its relaxed form.
-/

@[expose] public section

namespace Eppdc.TwoConn

open SimpleGraph Joining Pair

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W : Finset V} {x : V}

/-- **Lemma `ind:eight`.**  The vertices are `w, p, t, q, y, a, b, x`; the sets `{p, t, q}` and
`{y, a, b}` induce triangles, `w` is adjacent to `t` and `y`, the vertex `x` is adjacent to all
vertices except `w`, and there are no further edges except possibly `yt`.  Part of this is contained
in `CliqueData`.  Then there is a flexible order with smallest vertex `x` (the reverse of the order
`w, p, t, q, y, a, b, x`). -/
theorem hasFlexibleOrderFrom_eight (hpaw : PawRelaxedStatement) {w p t q y a b : V}
    (H : CliqueData G W {w, p, t, q} y a b x q) (wt : G.Adj w t) (pt : G.Adj p t) (pq : G.Adj p q)
    (tq : G.Adj t q) (wp : ¬ G.Adj w p) (wq : ¬ G.Adj w q) (nwp : w ≠ p) (nwq : w ≠ q)
    (wy : G.Adj w y) (wx : ¬ G.Adj w x) (px : G.Adj p x) (py : ¬ G.Adj p y) :
    HasFlexibleOrderFrom G W x := by
  obtain ⟨𝔖, h𝔖⟩ := hpaw
  obtain ⟨D, hD⟩ : ∃ D : Finset V, D = {w, p, t, q} := ⟨_, rfl⟩
  rw [← hD] at H
  obtain ⟨φ, hφd⟩ : ∃ φ : Fin 4 → V, φ = ![w, p, t, q] := ⟨_, rfl⟩
  have hφ : Function.Injective φ := hφd ▸ injective_four nwp wt.ne nwq pt.ne pq.ne tq.ne
  have hDφ : ∀ v, v ∈ D ↔ ∃ i, φ i = v := by
    intro v
    rw [hD, hφd]
    simp only [Fin.exists_fin_succ, Finset.mem_insert, Finset.mem_singleton, eq_comm (b := v)]
    simp
  have hφD : ∀ i, φ i ∈ D := fun i => (hDφ _).2 ⟨i, rfl⟩
  have hadj : ∀ i j, G.Adj (φ i) (φ j) ↔ pawFour.Adj i j := by
    subst hφd
    refine adj_iff_of_lt fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | simp [pawFour, wt, pt, pq, tq, wp, wq]
  obtain ⟨r, hr₀⟩ : ∃ r : V → ℤ, ∀ i, r (φ i) = (i.1 : ℤ) :=
    ⟨Function.extend φ (fun i => (i.1 : ℤ)) 0, fun i => hφ.extend_apply _ _ i⟩
  have hr : Set.InjOn r D := by
    intro u hu v hv huv
    obtain ⟨i, rfl⟩ := (hDφ u).1 hu
    obtain ⟨j, rfl⟩ := (hDφ v).1 hv
    rw [hr₀, hr₀] at huv
    rw [Fin.ext (Int.ofNat_inj.1 huv)]
  have e0 : φ 0 = w := by rw [hφd]; rfl
  have e1 : φ 1 = p := by rw [hφd]; rfl
  have e3 : φ 3 = q := by rw [hφd]; rfl
  have w1 : y ∈ W := (H.mem_iff y).2 (by simp)
  have w2 : a ∈ W := (H.mem_iff a).2 (by simp)
  have w3 : b ∈ W := (H.mem_iff b).2 (by simp)
  have w4 : x ∈ W := (H.mem_iff x).2 (by simp)
  have w5 : ∀ v ∈ D, v ∈ W := fun v hv => (H.mem_iff v).2 (by simp [hv])
  have hwD : w ∈ D := e0 ▸ hφD 0
  have hpD : p ∈ D := e1 ▸ hφD 1
  refine appendClique_aux H hr (fun v hv => ?_) fun r' hr' he hT g1 g2 g3 htop hlast => ?_
  · obtain ⟨i, rfl⟩ := (hDφ v).1 hv
    rw [← e3, hr₀, hr₀]
    have := i.2
    have : ((3 : Fin 4) : ℕ) = 3 := rfl
    omega
  · have hr' : ∀ i, r' (φ i) = (i.1 : ℤ) := fun i => by rw [he _ (hφD i), hr₀]
    obtain ⟨𝔗, h𝔗⟩ := relaxedFlexibleSet_of_embedding (φ := φ)
      (D' := (OGraph.induce G W r' (by assumption)).sub (W \ {y, a, b, x}) Finset.sdiff_subset) hφ
      (by
        change W \ {y, a, b, x} = Finset.univ.image φ
        rw [hT]; ext v
        rw [hDφ, Finset.mem_image]; simp)
      (fun i _ j _ => by
        change (G.Adj (φ i) (φ j) ∧ φ i ∈ W ∧ φ j ∈ W) ∧ φ i ∈ W \ _ ∧ φ j ∈ W \ _ ↔ pawFour.Adj i j
        rw [hT, hadj]
        exact ⟨fun h => h.1.1, fun h => ⟨⟨h, w5 _ (hφD i), w5 _ (hφD j)⟩, hφD i, hφD j⟩⟩)
      (fun i _ j _ => by
        change r' (φ i) < r' (φ j) ↔ (i.1 : ℤ) < (j.1 : ℤ)
        rw [hr', hr']) h𝔖
    have hfree : mapStart φ '' {((1 : Fin 4), true)} = {(p, true)} := by
      rw [Set.image_singleton, mapStart, e1]
    rw [hfree] at h𝔗
    have wpE : r' w < r' p := by rw [← e0, ← e1, hr', hr']; decide
    refine isFlexible_append_four_clique_relaxed (E := OGraph.induce G W r' (by assumption))
      (c := p) w1 w2 w3 w4 g1 g2 g3 htop ⟨H.ya, w1, w2⟩
      ⟨H.yb, w1, w3⟩ ⟨H.yx, w1, w4⟩ ⟨H.ab, w2, w3⟩ ⟨H.ax, w2, w4⟩ ⟨H.bx, w3, w4⟩
      (fun v hv => ⟨fun h => (H.mid v (hT ▸ hv)).1 h.1, fun h => (H.mid v (hT ▸ hv)).2 h.1⟩)
      ⟨w, by change w ∈ W \ _; rwa [hT], ⟨wy, w5 w hwD, w1⟩, fun h => wx h.1⟩ hlast
      ⟨by change q ∈ W \ _; rw [hT]; exact H.hz, ⟨H.zx, w5 q H.hz, w4⟩, fun h => H.zy h.1⟩
      ⟨⟨by change p ∈ W \ _; rwa [hT], Or.inr ⟨px, w5 p hpD, w4⟩⟩, Or.inr (Or.inl
        ⟨⟨by change p ∈ W \ _; rwa [hT], ⟨px, w5 p hpD, w4⟩, fun h => py h.1⟩, ?_⟩)⟩
      (Or.inr pq.ne) h𝔗
    -- the only contact smaller than `p` is `w`
    rintro d ⟨hd, -⟩ hdp
    have hd' : d ∈ D := hT ▸ hd
    have hdp : r' d < r' p := hdp
    obtain ⟨i, rfl⟩ := (hDφ d).1 hd'
    have hi : i = 0 := by
      rw [← e1, hr', hr'] at hdp
      have : ((1 : Fin 4) : ℕ) = 1 := rfl
      exact Fin.ext (by simp only [Fin.val_zero]; omega)
    subst hi
    rw [e0] at hd ⊢
    exact ⟨hd, ⟨wy, w5 w hwD, w1⟩, fun h => wx h.1⟩

end Eppdc.TwoConn
