module

public import Eppdc.SmallCut.Basic

/-!
# A connected graph `J` with two vertices: Proposition `cutsb:order-two` for `n ≥ 7`
-/

@[expose] public section

namespace Eppdc.SmallCut

open SimpleGraph Eppdc.TwoConn Eppdc.Joining

universe u

/-- **Proposition `cutsb:order-two`** for `n ≥ 7`: if `J = Y - x` is connected and has two
vertices, then there is a flexible order with smallest vertex `x`. -/
theorem orderTwo (hglue : CutGlueStatement.{u}) (hdense : DenseThreeStatement.{u})
    (hdiam : DiamondDoubleStatement) :
    ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x v : V) (Y : Finset V),
      CutSetup G W → 7 ≤ W.card → Eligible G W x →
      (∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj x a ∧ G.Adj x b) →
      IsCutVertexOn G W v → IsComponentAt G W v Y → x ∈ Y →
      (G.induce ((Y.erase x : Finset V) : Set V)).Connected → (Y.erase x).card = 2 →
      HasFlexibleOrderFrom G W x := by
  intro V _ G W x v Y S h7 _ _ hcut hY hx hJ hJ2
  have hv := hcut.1
  have hvY := hY.2.1
  have hYc : Y.card = 3 := by rw [← Finset.card_erase_add_one hx, hJ2]
  obtain ⟨a, b, hab', hJe⟩ := Finset.card_eq_two.1 hJ2
  have hYe : ∀ w, w ∈ Y ↔ w = x ∨ w = a ∨ w = b := fun w => by
    rw [← Finset.insert_erase hx, hJe]; simp
  have hxa : x ≠ a := by
    rintro rfl
    exact Finset.notMem_erase x Y (hJe ▸ Finset.mem_insert_self _ _)
  have hxb : x ≠ b := by
    rintro rfl
    exact Finset.notMem_erase x Y (hJe ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hab : G.Adj a b := by
    have h := (conn_iff.2 hJ)
    rw [hJe] at h
    obtain ⟨p, hp, q, hq, h1, h2, h3⟩ := h.exists_adj (· = a) (a := a) (b := b) (by simp) rfl
      (by simp) hab'.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    subst h1
    exact hq.resolve_left h2 ▸ h3
  have hout : ∃ w ∈ W, w ≠ v ∧ w ∉ Y := by
    by_contra hcon
    push Not at hcon
    have : W ⊆ insert v Y := fun w hw => by
      by_cases e : w = v
      · simp [e]
      · simp [hcon w hw e]
    have := (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
    omega
  have hYconn : Conn G Y := conn_iff.2 hY.2.2.1
  have hdeg : ∃ q ∈ Y, q ≠ x ∧ G.Adj x q := by
    obtain ⟨p, hp, q, hq, h1, h2, h3⟩ := hYconn.exists_adj (· = x) hx rfl ((hYe a).2 (by simp))
      hxa.symm
    subst h1
    exact ⟨q, hq, h2, h3⟩
  have h2c := two_contacts S hv hY hout (by omega)
  -- a leaf `x` of the path `Y`
  have path : ∀ a b : V, (∀ w, w ∈ Y ↔ w = x ∨ w = a ∨ w = b) → x ≠ b → G.Adj a b →
      G.Adj x a → ¬ G.Adj x b → HasFlexibleOrderFrom G W x := by
    intro a b hYe hxb hab h1 h2
    have hYe' : Y = {x, a, b} := by ext w; simp [hYe]
    obtain ⟨k1, k2, k3, k4⟩ := path_three h1 hab h2 hxb
    refine glue_flexible hglue S hv hY hout (by omega) hx ?_
    rw [hYe']
    exact hasFlexibleOrderFrom_small k1 (Or.inl k2) (by simp) (by simp) hxb k3 k4
  by_cases h1 : G.Adj x a
  · by_cases h2 : G.Adj x b
    · refine glue_double hglue S hv hY hout (by omega) hx ?_
      by_cases hvx : G.Adj v x
      · refine strongTo_of_dense hdense hvY (by omega) (fun p hp q hq hpq => ?_) hx hvx h2c
        rcases (hYe p).1 hp with rfl | rfl | rfl <;> rcases (hYe q).1 hq with rfl | rfl | rfl <;>
          first | exact absurd rfl hpq | assumption | (apply SimpleGraph.Adj.symm; assumption)
      · have hva : G.Adj v a ∧ G.Adj v b := by
          obtain ⟨p, hp, q, hq, hpq, k1, k2⟩ := h2c
          rcases (hYe p).1 hp with rfl | rfl | rfl <;> rcases (hYe q).1 hq with rfl | rfl | rfl <;>
            first | exact absurd rfl hpq | exact absurd k1 hvx | exact absurd k2 hvx |
              exact ⟨k1, k2⟩ | exact ⟨k2, k1⟩
        have nva : v ≠ x := fun e => hvY (e ▸ hx)
        obtain ⟨𝔖, h𝔖, -⟩ := hdiam
        refine strongTo_of_fin (H := diamondFour) (e := ![v, a, b, x]) (i₀ := 0) (i₁ := 3)
          (injective_four hva.1.ne hva.2.ne nva hab.ne hxa.symm hxb.symm) (by decide) (fun w => ?_)
          (fun i j hij => ?_) ⟨𝔖, h𝔖⟩
        · simp only [Finset.mem_insert, hYe, Fin.exists_fin_succ, Matrix.cons_val_zero,
            Matrix.cons_val_succ, eq_comm (a := w)]
          simp
          tauto
        · fin_cases i <;> fin_cases j <;> simp [diamondFour] at hij ⊢ <;>
            simp [hva, hvx, hab, h1.symm, h2.symm]
    · exact path a b hYe hxb hab h1 h2
  · obtain ⟨q, hq, hqx, hxq⟩ := hdeg
    have hb : G.Adj x b := by
      rcases (hYe q).1 hq with rfl | rfl | rfl
      · exact absurd rfl hqx
      · exact absurd hxq h1
      · exact hxq
    exact path b a (fun w => by rw [hYe]; tauto) hxa hab.symm hb h1

end Eppdc.SmallCut
