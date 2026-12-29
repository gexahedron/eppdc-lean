module

public import Eppdc.BigBridge.Side

/-!
# Bridges with two non-trivial sides (Lemma `ind:bridge` for `n ≥ 7`)

* `conn_side`: a side of a bridge is connected.
* `hasOrder_of_bridge`: the lemma with the names of the paper, `x ∈ B` and the bridge `uv` with
  `u ∈ D`, `v ∈ B`.
* `bridgeStep`: the statement `BridgeStepStatement`.
-/

@[expose] public section

namespace Eppdc.BigBridge

open Eppdc SimpleGraph Branch TwoConn

universe u

variable {V : Type u} {G : SimpleGraph V} {W A B D : Finset V} {u v x : V}

/-- If all edges between `A ⊆ W` and the rest of the connected set `W` have the same end `u` in `A`,
then `A` is connected. -/
theorem conn_side (hW : Conn G W) (hA : A ⊆ W) (hu : u ∈ A)
    (h : ∀ a ∈ A, ∀ b ∈ W, b ∉ A → G.Adj a b → a = u) : Conn G A := by
  refine ⟨⟨u, hu⟩, ?_⟩
  rintro X ⟨a, ha, hX⟩ hcl t ht
  have := hW.2 (fun t => (t ∈ A ∧ X t) ∨ (t ∉ A ∧ X u)) ⟨a, hA ha, Or.inl ⟨ha, hX⟩⟩ (by
    rintro p hp hXp q hq hpq
    by_cases hqA : q ∈ A
    · refine Or.inl ⟨hqA, ?_⟩
      rcases hXp with ⟨hpA, hXp⟩ | ⟨hpA, hXu⟩
      · exact hcl p hpA hXp q hqA hpq
      · rw [h q hqA p hp hpA hpq.symm]; exact hXu
    · refine Or.inr ⟨hqA, ?_⟩
      rcases hXp with ⟨hpA, hXp⟩ | ⟨hpA, hXu⟩
      · rw [← h p hpA q hq hqA hpq]; exact hXp
      · exact hXu) t (hA ht)
  rcases this with h | h
  · exact h.2
  · exact absurd ht h.1

variable [DecidableEq V]

/-- **Lemma `ind:bridge` for `n ≥ 7`**, with the names of the paper: `D` and `B` are the sides of the
bridge `uv`, where `u ∈ D` and `v, x ∈ B`. -/
theorem hasOrder_of_bridge (htl : TriangleLeafStatement) (hBD : Disjoint B D)
    (hW : Conn G (B ∪ D)) (h7 : 7 ≤ (B ∪ D).card) (hu : u ∈ D) (hv : v ∈ B) (hx : x ∈ B)
    (hx' : Conn G ((B ∪ D).erase x)) (hD2 : 2 ≤ D.card) (hB2 : 2 ≤ B.card)
    (hadj : ∀ b ∈ B, ∀ d ∈ D, (G.Adj b d ↔ b = v ∧ d = u)) (ih : RootBelow.{u} (B ∪ D).card) :
    HasFlexibleOrderFrom G (B ∪ D) x := by
  have hcard : (B ∪ D).card = B.card + D.card := Finset.card_union_of_disjoint hBD
  have hBD' : ∀ t ∈ B, t ∉ D := fun t ht => Finset.disjoint_left.1 hBD ht
  have hmem : ∀ {t}, t ∈ B ∪ D → t ∉ B → t ∈ D := fun h h' =>
    (Finset.mem_union.1 h).resolve_left h'
  have hmem' : ∀ {t}, t ∈ B ∪ D → t ∉ D → t ∈ B := fun h h' =>
    (Finset.mem_union.1 h).resolve_right h'
  have huB : u ∉ B := fun h => hBD' u h hu
  have hvD : v ∉ D := hBD' v hv
  -- `x` is not the end `v` of the bridge
  have hxv : x ≠ v := by
    rintro rfl
    obtain ⟨t, ht, htx⟩ := Finset.exists_mem_ne hB2 x
    obtain ⟨p, hp, q, hq, k1, k2, k3⟩ := hx'.exists_adj (· ∈ D)
      (Finset.mem_erase.2 ⟨fun e : u = x => huB (by rw [e]; exact hx), Finset.mem_union_right _ hu⟩) hu
      (Finset.mem_erase.2 ⟨htx, Finset.mem_union_left _ ht⟩) (hBD' t ht)
    have hq' := Finset.mem_erase.1 hq
    exact hq'.1 ((hadj q (hmem' hq'.2 k2) p k1).1 k3.symm).1
  have hxu : x ≠ u := fun e => huB (e ▸ hx)
  -- the two sides are connected, and so is `B - x`
  have hB : Conn G B := conn_side hW Finset.subset_union_left hv fun a ha b hb hb' h =>
    ((hadj a ha b (hmem hb hb')).1 h).1
  have hD : Conn G D := conn_side hW Finset.subset_union_right hu fun a ha b hb hb' h =>
    ((hadj b (hmem' hb hb') a ha).1 h.symm).2
  have hBx : Conn G (B.erase x) := by
    refine conn_side hx' (Finset.erase_subset_erase x Finset.subset_union_left)
      (Finset.mem_erase.2 ⟨hxv.symm, hv⟩) fun a ha b hb hb' h => ?_
    have hb1 := Finset.mem_erase.1 hb
    exact ((hadj a (Finset.mem_of_mem_erase ha) b
      (hmem hb1.2 fun h' => hb' (Finset.mem_erase.2 ⟨hb1.1, h'⟩))).1 h).1
  -- the orders of the two sides
  obtain ⟨f, hf, f1, f2⟩ := exists_sideOrder (z := u) (c := v) (y := x) htl ih hB hB2 (by omega) huB hv
    (fun s hs => by rw [G.adj_comm, hadj s hs u hu]; exact and_iff_left rfl) (Or.inr ⟨hx, hxv, hBx⟩)
  obtain ⟨g, hg, g1, g2⟩ := exists_sideOrder (z := v) (c := u) (y := v) htl ih hD hD2 (by omega) hvD hu
    (fun s hs => by rw [hadj v hv s hs]; exact and_iff_right rfl) (Or.inl rfl)
  have hg' : ∀ d ∈ D, g v < g d := fun d hd =>
    lt_of_le_of_ne (g1 d (Finset.mem_insert_of_mem hd)) fun e => hvD (by
      rw [hg (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hd)) e]
      exact hd)
  obtain ⟨r, hr, r1, r2, r3, -⟩ := exists_order_bridge hBD' hu hv hadj hf hg (Or.inr hg') (by
    rcases f2 with f2 | ⟨f3, f2⟩
    · exact Or.inl ⟨f2, g2.elim Or.inl And.right⟩
    · rcases g2 with g2 | ⟨g3, -⟩
      · exact Or.inr ⟨f2, g2⟩
      · omega)
  refine ⟨r, hr, fun t ht => ?_, r1⟩
  rcases Finset.mem_union.1 ht with ht | ht
  · exact not_lt.1 fun h => (f1 t (Finset.mem_insert_of_mem ht)).not_gt ((r2 t ht x hx).1 h)
  · refine ((r3 x hx t ht).2 (lt_of_le_of_ne (f1 u (Finset.mem_insert_self _ _)) fun e => hxu ?_)).le
    exact hf (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
      (Finset.mem_coe.2 (Finset.mem_insert_self _ _)) e

/-- **Lemma `ind:bridge` for `n ≥ 7`.**  If the graph has a bridge both of whose sides have at least two
vertices, then it has a flexible order whose smallest vertex is `x`.  The hypothesis is Lemma
`branch:triangle-leaf`. -/
theorem bridgeStep (htl : TriangleLeafStatement) : BridgeStepStatement.{u} := by
  rintro V _ G W x hW h7 ⟨hx, hx', -⟩ ⟨A, u, v, hA, hu, hv, hvA, huv, hA2, hB2, hadj⟩ ih
  have hW := conn_iff.2 hW
  have hx' : Conn G (W.erase x) := conn_of_connected hx' (by ext t; simp [and_comm])
  have hvB : v ∈ W \ A := Finset.mem_sdiff.2 ⟨hv, hvA⟩
  by_cases hxA : x ∈ A
  · have e : A ∪ W \ A = W := Finset.union_sdiff_of_subset hA
    have := hasOrder_of_bridge (B := A) (D := W \ A) (u := v) (v := u) (x := x) (G := G) htl
      Finset.disjoint_sdiff (by rwa [e]) (by rwa [e]) hvB hu hxA (by rwa [e]) hB2 hA2
      (fun b hb d hd => ⟨hadj b hb d hd, fun h => by rw [h.1, h.2]; exact huv⟩) (by rwa [e])
    rwa [e] at this
  · have e : W \ A ∪ A = W := Finset.sdiff_union_of_subset hA
    have := hasOrder_of_bridge (B := W \ A) (D := A) (u := u) (v := v) (x := x) (G := G) htl
      Finset.sdiff_disjoint (by rwa [e]) (by rwa [e]) hu hvB (Finset.mem_sdiff.2 ⟨hx, hxA⟩)
      (by rwa [e]) hA2 hB2
      (fun b hb d hd => ⟨fun h => (hadj d hd b hb h.symm).symm, fun h => by
        rw [h.1, h.2]; exact huv.symm⟩) (by rwa [e])
    rwa [e] at this

end Eppdc.BigBridge
