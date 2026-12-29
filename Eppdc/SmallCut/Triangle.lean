module

public import Eppdc.SmallCut.Three
public import Eppdc.SmallCut.Universal
public import Eppdc.SmallCut.Explicit

/-!
# The graph `J` is a triangle: Proposition `cutsb:K3` for `n ≥ 7`

* `Three.triangle_full`: the case `A = J`.
* `Three.triangle_chain`: the case `U = A = {u}`.
* `Three.triangle_table`: the case `U = J \ A = {u}`.
* `Three.triangle`: Proposition `cutsb:K3`.
-/

@[expose] public section

namespace Eppdc.SmallCut

open SimpleGraph Eppdc.TwoConn Eppdc.Joining

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W Y B : Finset V} {x v a b c : V}

omit [DecidableEq V] in
theorem nadj (h : ¬ G.Adj a b) : ¬ G.Adj b a := fun h' => h h'.symm

/-- An enumeration of a set with `n` elements by `Fin n` is injective. -/
theorem injective_of_card {n : ℕ} {e : Fin n → V} (hW : ∀ w, w ∈ W ↔ ∃ i, e i = w)
    (hc : W.card = n) : Function.Injective e := by
  have h : Finset.univ.image e = W := by ext w; simp [hW]
  have h' : (Finset.univ.image e).card = (Finset.univ : Finset (Fin n)).card := by
    rw [h, hc, Finset.card_univ, Fintype.card_fin]
  exact fun i j hij => Finset.card_image_iff.1 h' (Finset.mem_coe.2 (Finset.mem_univ i))
    (Finset.mem_coe.2 (Finset.mem_univ j)) hij

namespace Three

/-- The vertex `v` with the four vertices of `Y`. -/
theorem mem_insert_v (T : Three G W Y B x v a b c) (w : V) :
    w ∈ insert v Y ↔ w = v ∨ w = x ∨ w = a ∨ w = b ∨ w = c := by
  rw [Finset.mem_insert, T.memY]

/-- `cutsb:K3`, the case `A = J`. -/
theorem triangle_full (hglue : CutGlueStatement.{u}) (hdense : DenseThreeStatement.{u})
    (htwo : DenseTwoGreatestStatement.{u}) (T : Three G W Y B x v a b c) (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) (h1 : G.Adj x a) (h2 : G.Adj x b) (h3 : G.Adj x c) :
    HasFlexibleOrderFrom G W x := by
  have hvY := T.comp.2.1
  have hc4 := T.cardY
  have hK : ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → G.Adj p q := by
    intro p hp q hq hpq
    rcases (T.memY p).1 hp with rfl | rfl | rfl | rfl <;>
      rcases (T.memY q).1 hq with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hpq | assumption | (apply SimpleGraph.Adj.symm; assumption)
  by_cases hvx : G.Adj v x
  · exact glue_double hglue T.setup T.hv T.comp T.out (by omega) T.hx
      (strongTo_of_dense hdense hvY (by omega) hK T.hx hvx T.contacts)
  · obtain ⟨p, hp, -, -, -, hvp, -⟩ := T.contacts
    obtain ⟨r, hr, hmin, hmax, hf⟩ := htwo V G Y v x hvY (Or.inl hc4) hK ⟨p, hp, hvp⟩ T.hx hvx
    have hv0 : v ∈ insert v Y := Finset.mem_insert_self _ _
    have hlt : ∀ d ∈ Y, r v < r d := fun d hd =>
      lt_of_le_of_ne (hmin d (Finset.mem_insert_of_mem hd)) fun e =>
        hvY (hr hv0 (Finset.mem_insert_of_mem hd) e ▸ hd)
    refine glue_single hglue T.setup T.hv T.comp T.out (by omega) T.hx hr hlt
      (fun d hd => hmax d (Finset.mem_insert_of_mem hd)) ?_
    refine flexibleSet_of_universal (D := OGraph.induce G (insert v Y) r hr) (u := p) hf hv0
      (Finset.mem_insert_of_mem hp) (fun w hw hwp => ⟨?_, Finset.mem_insert_of_mem hp, hw⟩)
      (hlt p hp)
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hvp.symm
    · exact hK p hp w hw hwp.symm

/-- `cutsb:K3`, the case `U = A = {a}`: the cut vertex `a` is used, and three triangles in a
chain are the exception. -/
theorem triangle_chain (hleaf : LeafOrderStatement.{u}) (hglue : CutGlueStatement.{u})
    (hchain : ChainStatement) (T : Three G W Y B x v a b c) (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) (hvx : G.Adj v x) (h1 : G.Adj x a) (h2 : ¬ G.Adj x b) (h3 : ¬ G.Adj x c)
    (k1 : G.Adj v a) (k2 : ¬ G.Adj v b) (k3 : ¬ G.Adj v c) : HasFlexibleOrderFrom G W x := by
  have e1 := T.cardB
  have e2 := T.h7
  have hfar : ∀ w ∈ B, w ≠ v → ¬ G.Adj x w := fun w hw h => (T.far w hw h).1
  by_cases htri : B.card = 3 ∧ ∀ p ∈ B, ∀ q ∈ B, p ≠ q → G.Adj p q
  · obtain ⟨h3', hB⟩ := htri
    obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.1 (by
      rw [Finset.card_erase_of_mem T.vB, h3'] : (B.erase v).card = 2)
    have hBe : ∀ w, w ∈ B ↔ w = v ∨ w = p ∨ w = q := fun w => by
      rw [← Finset.insert_erase T.vB, hpq']; simp
    have hp : p ∈ B := (hBe p).2 (by simp)
    have hq : q ∈ B := (hBe q).2 (by simp)
    have hpv : p ≠ v := (Finset.mem_erase.1 (hpq' ▸ Finset.mem_insert_self p {q})).1
    have hqv : q ≠ v := (Finset.mem_erase.1
      (hpq' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
    have a1 := hB p hp v T.vB hpv
    have a2 := hB p hp q hq hpq
    have a3 := hB v T.vB q hq hqv.symm
    obtain ⟨p1, p2, p3, p4⟩ := T.far p hp hpv
    obtain ⟨q1, q2, q3, q4⟩ := T.far q hq hqv
    have hW : ∀ w, w ∈ W ↔ ∃ i, (![x, p, v, b, a, q, c] : Fin 7 → V) i = w := fun w => by
      rw [T.memW, hBe]
      simp only [Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.exists_iff, or_false, eq_comm (b := w)]
      tauto
    refine hasOrder_of_fin (H := chainSeven) (e := ![x, p, v, b, a, q, c]) (i₀ := 0)
      (injective_of_card hW (by omega)) hW (fun i j hij => ?_) hchain (fun i => Fin.zero_le i)
    fin_cases i <;> fin_cases j <;> simp [chainSeven] at hij ⊢ <;>
      simp [h1, h2, h3, k1, k2, k3, hac, hbc, hab.symm, hvx.symm, a1, a2, a3, p1, q1, q2, q3,
        nadj p2, nadj p3, nadj p4, nadj q4]
  · have h := hleaf V G B x v W.card T.setup.ih (conn_iff.1 T.conn) (by omega) (by omega) htri T.xB
      T.vB hvx.symm fun w hw h => by
        by_contra e
        exact hfar w hw e h
    refine glue_flexible hglue T.setup (c := a) ((T.memW a).2 (by simp)) (D := insert x B)
      ⟨fun w hw => ?_, by simp [T.xa.symm, T.aB], conn_iff.1 (T.conn.insert T.vB hvx.symm),
        fun d hd w hw hwa hdw => ?_⟩ ⟨b, (T.memW b).2 (by simp), T.ab.symm, by simp [T.xb.symm, T.bB]⟩
      ?_ (Finset.mem_insert_self _ _) h
    · rw [T.memW]
      rcases Finset.mem_insert.1 hw with h | h <;> tauto
    · have hn : ¬ G.Adj d b ∧ ¬ G.Adj d c := by
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact ⟨h2, h3⟩
        · by_cases e : d = v
          · subst e; exact ⟨k2, k3⟩
          · obtain ⟨-, -, f1, f2⟩ := T.far d hd e
            exact ⟨nadj f1, nadj f2⟩
      rcases (T.memW w).1 hw with h | rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem h
      · exact Finset.mem_insert_self _ _
      · exact absurd rfl hwa
      · exact absurd hdw hn.1
      · exact absurd hdw hn.2
    · rw [Finset.card_insert_of_notMem T.xB]; omega

/-- `cutsb:K3`, the case `A = {a, b}` and `U = {c}`: the strong double system of the table. -/
theorem triangle_table (hglue : CutGlueStatement.{u})
    (T : Three G W Y B x v a b c) (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) (hvx : G.Adj v x) (h1 : G.Adj x a) (h2 : G.Adj x b) (h3 : ¬ G.Adj x c)
    (k1 : ¬ G.Adj v a) (k2 : ¬ G.Adj v b) (k3 : G.Adj v c) : HasFlexibleOrderFrom G W x := by
  have hW : ∀ w, w ∈ insert v Y ↔ ∃ i, (![v, c, b, a, x] : Fin 5 → V) i = w := fun w => by
    rw [T.mem_insert_v]
    simp only [Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.exists_iff, or_false, eq_comm (b := w)]
    tauto
  refine glue_double hglue T.setup T.hv T.comp T.out (by rw [T.cardY]; omega) T.hx ?_
  refine strongTo_of_fin (H := tableGraph) (e := ![v, c, b, a, x]) (i₀ := 0) (i₁ := 4)
    (injective_of_card hW ?_) (by decide) hW (fun i j hij => ?_) strongDouble_table
  · rw [Finset.card_insert_of_notMem T.comp.2.1, T.cardY]
  · fin_cases i <;> fin_cases j <;> simp [tableGraph] at hij ⊢ <;>
      simp [hab.symm, hac.symm, hbc.symm, hvx, h1.symm, h2.symm, nadj h3, k1, k2, k3]

/-- **Proposition `cutsb:K3`** for `n ≥ 7`. -/
theorem triangle (hleaf : LeafOrderStatement.{u}) (hglue : CutGlueStatement.{u})
    (hdense : DenseThreeStatement.{u}) (htwo : DenseTwoGreatestStatement.{u})
    (hchain : ChainStatement) (T : Three G W Y B x v a b c) (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) : HasFlexibleOrderFrom G W x := by
  -- the pair test
  have test : ∀ {y p q : V}, Three G W Y B x v y p q → G.Adj y p → G.Adj y q → G.Adj p q →
      G.Adj x y → ¬ G.Adj x q → G.Adj v p → HasFlexibleOrderFrom G W x :=
    fun T' _ h2 h3 h4 h5 h6 => T'.pairTest h4.symm h6.symm h3 (Or.inl ⟨h2.symm, nadj h5⟩)
      ⟨_, Or.inr (Or.inr rfl), h2.symm, nadj h5⟩
  -- the case `|A| = 1`
  have one : ∀ {a b c : V}, Three G W Y B x v a b c → G.Adj a b → G.Adj a c → G.Adj b c →
      G.Adj x a → ¬ G.Adj x b → ¬ G.Adj x c → HasFlexibleOrderFrom G W x := by
    intro a b c T hab hac hbc h1 h2 h3
    by_cases k2 : G.Adj v b
    · exact test T hab hac hbc h1 h3 k2
    by_cases k3 : G.Adj v c
    · exact test T.swap' hac hab hbc.symm h1 h2 k3
    obtain ⟨k, k'⟩ := T.contacts_v
    exact T.triangle_chain hleaf hglue hchain hab hac hbc (by by_contra h; have := k' h; tauto)
      h1 h2 h3 (by tauto) k2 k3
  -- the case `|A| = 2`
  have two : ∀ {a b c : V}, Three G W Y B x v a b c → G.Adj a b → G.Adj a c → G.Adj b c →
      G.Adj x a → G.Adj x b → ¬ G.Adj x c → HasFlexibleOrderFrom G W x := by
    intro a b c T hab hac hbc h1 h2 h3
    by_cases k1 : G.Adj v a
    · exact test T.swap hab.symm hbc hac h2 h3 k1
    by_cases k2 : G.Adj v b
    · exact test T hab hac hbc h1 h3 k2
    obtain ⟨k, k'⟩ := T.contacts_v
    exact T.triangle_table hglue hab hac hbc (by by_contra h; have := k' h; tauto)
      h1 h2 h3 k1 k2 (by tauto)
  by_cases h1 : G.Adj x a <;> by_cases h2 : G.Adj x b <;> by_cases h3 : G.Adj x c
  · exact T.triangle_full hglue hdense htwo hab hac hbc h1 h2 h3
  · exact two T hab hac hbc h1 h2 h3
  · exact two T.swap' hac hab hbc.symm h1 h3 h2
  · exact one T hab hac hbc h1 h2 h3
  · exact two T.rotate hbc hab.symm hac.symm h2 h3 h1
  · exact one T.swap hab.symm hbc hac h2 h1 h3
  · exact one T.rotate.rotate hac.symm hbc.symm hab h3 h1 h2
  · have := T.contacts_x.1; tauto

end Three

end Eppdc.SmallCut
