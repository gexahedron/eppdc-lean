module

public import Eppdc.StepStatements
public import Eppdc.SmallStatements
public import Eppdc.Branch.Bridge
public import Eppdc.TwoConn.Orders
public import Eppdc.Compute.Transport

/-!
# The order of one side of a bridge

`SideOrder G S z y`: the graph induced on the side `S` of a bridge together with the artificial leaf
`z` has an order with smallest vertex `y` that is flexible, or `S` has three vertices and the order
is flexible up to a pair with exactly one start of `z`.  `exists_sideOrder` constructs it in the
situations of the proof of Lemma `ind:bridge`.
-/

@[expose] public section

namespace Eppdc.BigBridge

open Eppdc SimpleGraph Branch TwoConn Joining

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {a b c z y : V}

/-- The order of a side `S` of a bridge with the artificial leaf `z`, with smallest vertex `y`: it is
flexible, or `S` has three vertices and the hypothesis `LeafFlexible` of `lem:bridge` holds. -/
def SideOrder (G : SimpleGraph V) (S : Finset V) (z y : V) : Prop :=
  ∃ (f : V → ℤ) (hf : Set.InjOn f (insert z S : Finset V)), (∀ t ∈ insert z S, f y ≤ f t) ∧
    (IsFlexible (OGraph.induce G (insert z S) f hf) ∨
      (S.card = 3 ∧ LeafFlexible (OGraph.induce G (insert z S) f hf) z))

theorem SideOrder.of_flexible (h : HasFlexibleOrderFrom G (insert z S) y) : SideOrder G S z y :=
  let ⟨f, hf, h1, h2⟩ := h
  ⟨f, hf, h1, Or.inl h2⟩

/-- The order `z, c, a, b` of `branch:triangle-leaf` and its reverse on a triangle `c, a, b` of `G`
with a leaf `z` at `c`. -/
theorem sideOrder_triangle (htl : TriangleLeafStatement) (hzc : G.Adj z c) (hza : ¬ G.Adj z a)
    (hzb : ¬ G.Adj z b) (nza : z ≠ a) (nzb : z ≠ b) (hca : G.Adj c a) (hcb : G.Adj c b)
    (hab : G.Adj a b) : SideOrder G {c, a, b} z z ∧ SideOrder G {c, a, b} z b := by
  have nzc := hzc.ne
  have nca := hca.ne
  have ncb := hcb.ne
  have nab := hab.ne
  have hcard : ({c, a, b} : Finset V).card = 3 := Finset.card_eq_three.2 ⟨c, a, b, nca, ncb, nab, rfl⟩
  let φ : Fin 4 → V := ![z, c, a, b]
  let ψ : V → Fin 4 := fun t => if t = z then 0 else if t = c then 1 else if t = a then 2 else 3
  let r : V → ℤ := fun t => ((ψ t).1 : ℤ)
  have pz : ψ z = 0 := by simp [ψ]
  have pc : ψ c = 1 := by simp [ψ, nzc.symm]
  have pa : ψ a = 2 := by simp [ψ, nza.symm, nca.symm]
  have pb : ψ b = 3 := by simp [ψ, nzb.symm, ncb.symm, nab.symm]
  have hmem : ∀ t, t ∈ insert z ({c, a, b} : Finset V) ↔ t = z ∨ t = c ∨ t = a ∨ t = b := by simp
  have hψφ : ∀ i, ψ (φ i) = i := by
    intro i; fin_cases i
    · exact pz
    · exact pc
    · exact pa
    · exact pb
  have hφψ : ∀ t ∈ insert z ({c, a, b} : Finset V), φ (ψ t) = t := by
    intro t ht
    rcases (hmem t).1 ht with rfl | rfl | rfl | rfl
    · rw [pz]; rfl
    · rw [pc]; rfl
    · rw [pa]; rfl
    · rw [pb]; rfl
  have hφ : ∀ i, φ i ∈ insert z ({c, a, b} : Finset V) := by
    intro i; rw [hmem]; fin_cases i <;> simp [φ]
  have hr : Set.InjOn r (insert z ({c, a, b} : Finset V) : Finset V) := by
    intro s hs t ht e
    have : ψ s = ψ t := Fin.ext (Int.ofNat_inj.1 e)
    rw [← hφψ s hs, this, hφψ t ht]
  have hadj : ∀ i j, G.Adj (φ i) (φ j) ↔ triangleLeafFour.Adj i j := by
    refine adj_iff_of_lt fun i j hij => ?_
    fin_cases i <;> fin_cases j <;>
      simp [φ, triangleLeafFour, hzc, hza, hzb, hca, hcb, hab] at hij ⊢
  let e : Compute.OGraph.Iso (natOrder triangleLeafFour)
      (OGraph.induce G (insert z {c, a, b}) r hr) :=
    { fwd := φ
      inv := ψ
      to_mem := fun i _ => hφ i
      inv_mem := fun _ _ => Finset.mem_univ _
      inv_to := fun i _ => hψφ i
      to_inv := hφψ
      adj_to := fun i j h => ⟨(hadj i j).2 h, hφ i, hφ j⟩
      adj_inv := fun s t h => by
        refine (hadj _ _).1 ?_
        rw [hφψ s h.2.1, hφψ t h.2.2]; exact h.1
      lt_iff := fun i _ j _ => by
        change ((i.1 : ℤ) < (j.1 : ℤ)) ↔ (((ψ (φ i)).1 : ℤ) < ((ψ (φ j)).1 : ℤ))
        rw [hψφ, hψφ] }
  have h1 := e.flexibleUpTo_mp htl
  have h2 := leafFlexible_of_triangleLeaf (K := OGraph.induce G (insert z {c, a, b}) r hr)
    (z := z) (c := c) (Finset.mem_insert_self _ _) ((hmem c).2 (by simp)) nzc.symm h1
  refine ⟨⟨r, hr, fun t _ => ?_, Or.inr ⟨hcard, h2.1⟩⟩,
    ⟨fun t => - r t, fun _ hs _ ht e => hr hs ht (neg_injective e), fun t _ => ?_,
      Or.inr ⟨hcard, h2.2⟩⟩⟩
  · change ((ψ z).1 : ℤ) ≤ ((ψ t).1 : ℤ)
    rw [pz]; exact Int.natCast_nonneg _
  · change -((ψ b).1 : ℤ) ≤ -((ψ t).1 : ℤ)
    rw [pb]
    have := (ψ t).2
    change -(3 : ℤ) ≤ _
    omega

/-- A side with three vertices `c, a, b`, where `b` is not the end `c` of the bridge and `ca` is an
edge: both the artificial leaf `z` and `b` can be prescribed as the smallest vertex. -/
theorem sideOrder_three (htl : TriangleLeafStatement) (hzc : G.Adj z c) (hza : ¬ G.Adj z a)
    (hzb : ¬ G.Adj z b) (nza : z ≠ a) (nzb : z ≠ b) (nab : a ≠ b) (ncb : c ≠ b) (hca : G.Adj c a)
    (hb : G.Adj b c ∨ G.Adj b a) : SideOrder G {c, a, b} z z ∧ SideOrder G {c, a, b} z b := by
  by_cases hbc : G.Adj b c
  · by_cases hba : G.Adj b a
    · exact sideOrder_triangle htl hzc hza hzb nza nzb hca hbc.symm hba.symm
    -- a star with centre `c`
    have hC : Conn G (insert z {c, a, b}) := conn_of_hub (c := c) (by simp) (by
      simp [hzc.symm, hca, hbc.symm])
    have hW : (insert z ({c, a, b} : Finset V)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hzc.ne, nza, nzb]),
        Finset.card_eq_three.2 ⟨c, a, b, hca.ne, ncb, nab, rfl⟩]
    have l1 : IsLeafIn G (insert z {c, a, b}) z := ⟨c, by simp, by
      simp [hzc, hza, hzb, hca.ne', ncb.symm, hzc.ne]⟩
    have l2 : IsLeafIn G (insert z {c, a, b}) b := ⟨c, by simp, by
      simp [hbc, hba, show ¬ G.Adj b z from fun h => hzb h.symm, hca.ne', ncb.symm, hzc.ne]⟩
    exact ⟨.of_flexible (hasFlexibleOrderFrom_small hC (Or.inr hW) (by simp) (by simp) nzb l1 l2),
      .of_flexible (hasFlexibleOrderFrom_small hC (Or.inr hW) (by simp) (by simp) nzb.symm l2 l1)⟩
  · -- a path `z, c, a, b`
    have hba := hb.resolve_left hbc
    obtain ⟨h1, h2, h3, h4⟩ := path_four hzc hca hba.symm hza hzb (fun h => hbc h.symm) nza nzb ncb
    exact ⟨.of_flexible (hasFlexibleOrderFrom_small h1 (Or.inr h2) (by simp) (by simp) nzb h3 h4),
      .of_flexible (hasFlexibleOrderFrom_small h1 (Or.inr h2) (by simp) (by simp) nzb.symm h4 h3)⟩

/-- **The two sides in the proof of Lemma `ind:bridge`.**  Let `S` be a connected set with at least
two vertices, let `z ∉ S` have the single neighbour `c` in `S`, and let `y` be the leaf `z` or a vertex
of `S` different from `c` for which `S - y` is connected.  Then `S + z` has an order with smallest
vertex `y` as required by Lemma `lem:bridge`. -/
theorem exists_sideOrder (htl : TriangleLeafStatement) {n : ℕ} (ih : RootBelow.{u} n)
    (hS : Conn G S) (h2 : 2 ≤ S.card) (hn : S.card + 1 < n) (hz : z ∉ S) (hc : c ∈ S)
    (hzS : ∀ s ∈ S, (G.Adj z s ↔ s = c))
    (hy : y = z ∨ (y ∈ S ∧ y ≠ c ∧ Conn G (S.erase y))) : SideOrder G S z y := by
  have hzc : G.Adj z c := (hzS c hc).2 rfl
  have hz' : ∀ s ∈ S, s ≠ c → ¬ G.Adj z s := fun s hs h h' => h ((hzS s hs).1 h')
  have hne : ∀ s ∈ S, z ≠ s := fun s hs e => hz (e ▸ hs)
  have hcard : (insert z S).card = S.card + 1 := Finset.card_insert_of_notMem hz
  obtain ⟨d, hd, hdc⟩ := Finset.exists_mem_ne h2 c
  rcases Nat.lt_or_ge S.card 4 with h4 | h4
  · have h23 : S.card = 2 ∨ S.card = 3 := by omega
    rcases h23 with h2 | h3
    · -- a path with three vertices
      have hS2 : S = {c, d} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hc (Finset.singleton_subset_iff.2 hd)) (by
          rw [h2, Finset.card_pair hdc.symm])).symm
      have hcd : G.Adj c d := by
        obtain ⟨s, hs, t, ht, e1, e2, e3⟩ := hS.exists_adj (· = c) hc rfl hd hdc
        rw [hS2] at ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        obtain rfl : t = d := ht.resolve_left e2
        exact e1 ▸ e3
      obtain ⟨k1, k2, k3, k4⟩ := path_three hzc hcd (hz' d hd hdc) (hne d hd)
      refine .of_flexible ?_
      have hy' : y = z ∨ y = d := hy.imp_right fun h => by
        have := h.1
        rw [hS2] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left h.2.1
      rw [hS2]
      rcases hy' with rfl | rfl
      · exact hasFlexibleOrderFrom_small k1 (Or.inl k2) (by simp) (by simp) (hne d hd) k3 k4
      · exact hasFlexibleOrderFrom_small k1 (Or.inl k2) (by simp) (by simp) (hne y hd).symm k4 k3
    · -- three vertices `c, a, b`; `b = y` if `y ≠ z`
      have key : ∃ a b, S = {c, a, b} ∧ a ≠ b ∧ c ≠ b ∧ G.Adj c a ∧ (y = z ∨ y = b) := by
        have third : ∀ p ∈ S, p ≠ c → ∃ q, S = {c, p, q} ∧ p ≠ q ∧ c ≠ q := fun p hp hpc => by
          obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (show ((S.erase c).erase p).card = 1 by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpc, hp⟩),
              Finset.card_erase_of_mem hc, h3])
          have hq' : q ∈ (S.erase c).erase p := by rw [hq]; simp
          simp only [Finset.mem_erase] at hq'
          refine ⟨q, ?_, hq'.1.symm, hq'.2.1.symm⟩
          rw [← hq, Finset.insert_erase (Finset.mem_erase.2 ⟨hpc, hp⟩), Finset.insert_erase hc]
        rcases hy with rfl | ⟨hyS, hyc, hconn⟩
        · obtain ⟨s, hs, t, ht, e1, e2, e3⟩ := hS.exists_adj (· = c) hc rfl hd hdc
          obtain ⟨q, k1, k2, k3⟩ := third t ht e2
          exact ⟨t, q, k1, k2, k3, e1 ▸ e3, Or.inl rfl⟩
        · obtain ⟨q, k1, k2, k3⟩ := third y hyS hyc
          refine ⟨q, y, by rw [k1, Finset.pair_comm], k2.symm, hyc.symm, ?_, Or.inr rfl⟩
          have hq : q ∈ S.erase y := Finset.mem_erase.2 ⟨k2.symm, by rw [k1]; simp⟩
          obtain ⟨s, hs, t, ht, e1, e2, e3⟩ := hconn.exists_adj (· = c)
            (Finset.mem_erase.2 ⟨hyc.symm, hc⟩) rfl hq k3.symm
          have ht' := Finset.mem_erase.1 ht
          rw [k1] at ht'
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
          obtain rfl : t = q := (ht'.2.resolve_left e2).resolve_left ht'.1
          exact e1 ▸ e3
      obtain ⟨a, b, hS3, hab, hcb, hca, hy'⟩ := key
      have ha : a ∈ S := by rw [hS3]; simp
      have hb : b ∈ S := by rw [hS3]; simp
      have hbn : G.Adj b c ∨ G.Adj b a := by
        obtain ⟨s, hs, t, ht, e1, e2, e3⟩ := hS.exists_adj (· = b) hb rfl hc hcb
        rw [hS3] at ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        subst e1
        rcases ht with rfl | rfl | rfl
        · exact Or.inl e3
        · exact Or.inr e3
        · exact absurd rfl e2
      have := sideOrder_three htl hzc (hz' a ha hca.ne') (hz' b hb hcb.symm) (hne a ha) (hne b hb)
        hab hcb hca hbn
      rw [hS3]
      rcases hy' with rfl | rfl
      · exact this.1
      · exact this.2
  · -- the induction hypothesis
    have hSz : Conn G (insert z S) := hS.insert hc hzc
    refine .of_flexible ?_
    rcases hy with rfl | ⟨hyS, hyc, hconn⟩
    · exact hasOrder_of_rootBelow ih hSz (by omega) (by omega) (Finset.mem_insert_self _ _)
        (by rwa [Finset.erase_insert hz])
        ⟨d, Finset.mem_insert_of_mem hd, (hne d hd).symm, hz' d hd hdc⟩
    · refine hasOrder_of_rootBelow ih hSz (by omega) (by omega) (Finset.mem_insert_of_mem hyS) ?_
        ⟨z, Finset.mem_insert_self _ _, hne y hyS, fun h => hz' y hyS hyc h.symm⟩
      rw [Finset.erase_insert_of_ne (hne y hyS)]
      exact hconn.insert (Finset.mem_erase.2 ⟨hyc.symm, hc⟩) hzc

end Eppdc.BigBridge
