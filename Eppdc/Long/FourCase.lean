module

public import Eppdc.Long.NonEdge

/-!
# Proposition `cutsb:long` for `|J| = 4` when `vx` is not an edge

* `CutFacts.test4`: the test of the proof, for `J = {y, z, r, s}`.
* `CutFacts.fourThree`: `v` has three neighbours in `J`.
* `CutFacts.pawOrder`: an order of `H - a` in which `v, d, b, c` appear in this order, when `d, b, c` are
  pairwise adjacent and `b` is the only one of them that is adjacent to `v`.
* `CutFacts.appendPair`: `a, x` are appended to this order.
* `CutFacts.fourTwo`: `v` has two neighbours in `J`.
-/

@[expose] public section

namespace Eppdc.Long

open SimpleGraph Joining TwoConn Pair

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W J B Y K S : Finset V} {x v : V}

namespace CutFacts

variable (F : CutFacts G W x v J B)

include F

/-- The test in the proof of `cutsb:long` for `|J| = 4`. -/
theorem test4 (h4 : J.card = 4) (hJ : Conn G J) (hxc : ∀ j ∈ J, G.Adj x j) (hnvx : ¬ G.Adj v x)
    {y z r s : V} (hm : ∀ u, u ∈ J ↔ u = y ∨ u = z ∨ u = r ∨ u = s) (hyz : y ≠ z) (hyr : y ≠ r)
    (hys : y ≠ s) (hzr : z ≠ r) (hzs : z ≠ s) (hn : ¬ G.Adj y z) (hvy : G.Adj v y)
    (hc : Conn G {v, r, s}) : HasFlexibleOrderFrom G W x := by
  have hy : y ∈ J := (hm y).2 (by simp)
  have hz : z ∈ J := (hm z).2 (by simp)
  have hvJ := F.hvJ
  have e2 : insert v ((J.erase y).erase z) = {v, r, s} := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton, hm]
    have k1 : u = r → u ≠ y ∧ u ≠ z := fun e => e ▸ ⟨hyr.symm, hzr.symm⟩
    have k2 : u = s → u ≠ y ∧ u ≠ z := fun e => e ▸ ⟨hys.symm, hzs.symm⟩
    tauto
  have e1 : insert v (J.erase y) = insert z {v, r, s} := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton, hm]
    have k1 : u = r → u ≠ y := fun e => e ▸ hyr.symm
    have k2 : u = s → u ≠ y := fun e => e ▸ hys.symm
    have k3 : u = z → u ≠ y := fun e => e ▸ hyz.symm
    tauto
  obtain ⟨p, -, q, hq, rfl, k2, k3⟩ := hJ.exists_adj (· = z) hz rfl hy hyz
  refine F.pairTest h4.ge hxc hnvx hy hz hyz hn hvy ?_ (by rw [e2]; exact hc)
  rw [e1]
  refine hc.insert (b := q) ?_ k3
  rcases (hm q).1 hq with rfl | rfl | rfl | rfl
  · exact absurd k3.symm hn
  · exact absurd rfl k2
  · simp
  · simp

/-- `|J| = 4`, and `v` is adjacent to exactly three vertices of `J`. -/
theorem fourThree (h4 : J.card = 4) (hJ : Conn G J) (hxc : ∀ j ∈ J, G.Adj x j) (hnvx : ¬ G.Adj v x)
    (hnc : ∃ p ∈ J, ∃ q ∈ J, p ≠ q ∧ ¬ G.Adj p q) {a b c q : V}
    (hm : ∀ u, u ∈ J ↔ u = a ∨ u = b ∨ u = c ∨ u = q) (hab : a ≠ b) (hac : a ≠ c) (haq : a ≠ q)
    (hbc : b ≠ c) (hbq : b ≠ q) (hcq : c ≠ q) (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c) :
    HasFlexibleOrderFrom G W x := by
  have hub : ∀ {r s : V}, G.Adj v r → G.Adj v s → Conn G {v, r, s} := fun h1 h2 =>
    conn_of_hub (c := v) (by simp) (by
      intro u hu huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact h1
      · exact h2)
  have hub' : ∀ {r s : V}, G.Adj v r → G.Adj r s → Conn G {v, r, s} := fun {r s} h1 h2 =>
    conn_of_hub (c := r) (by simp) (by
      intro u hu huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact h1.symm
      · exact absurd rfl huv
      · exact h2)
  by_cases h1 : G.Adj a q
  swap
  · exact F.test4 h4 hJ hxc hnvx (y := a) (z := q) (r := b) (s := c) (fun u => (hm u).trans (by tauto)) haq
      hab hac hbq.symm hcq.symm h1 hva (hub hvb hvc)
  by_cases h2 : G.Adj b q
  swap
  · exact F.test4 h4 hJ hxc hnvx (y := b) (z := q) (r := a) (s := c) (fun u => (hm u).trans (by tauto)) hbq
      hab.symm hbc haq.symm hcq.symm h2 hvb (hub hva hvc)
  by_cases h3 : G.Adj c q
  swap
  · exact F.test4 h4 hJ hxc hnvx (y := c) (z := q) (r := a) (s := b) (fun u => (hm u).trans (by tauto)) hcq
      hac.symm hbc.symm haq.symm hbq.symm h3 hvc (hub hva hvb)
  by_cases h5 : G.Adj a b
  swap
  · exact F.test4 h4 hJ hxc hnvx (y := a) (z := b) (r := c) (s := q) (fun u => (hm u).trans (by tauto)) hab
      hac haq hbc hbq h5 hva (hub' hvc h3)
  by_cases h6 : G.Adj a c
  swap
  · exact F.test4 h4 hJ hxc hnvx (y := a) (z := c) (r := b) (s := q) (fun u => (hm u).trans (by tauto)) hac
      hab haq hbc.symm hcq h6 hva (hub' hvb h2)
  by_cases h7 : G.Adj b c
  swap
  · exact F.test4 h4 hJ hxc hnvx (y := b) (z := c) (r := a) (s := q) (fun u => (hm u).trans (by tauto)) hbc
      hab.symm hbq hac.symm hcq h7 hvb (hub' hva h1)
  exfalso
  obtain ⟨p, hp, p', hp', hne, hn⟩ := hnc
  rcases (hm p).1 hp with rfl | rfl | rfl | rfl <;> rcases (hm p').1 hp' with rfl | rfl | rfl | rfl <;>
    first
      | exact hne rfl
      | exact hn (by assumption)
      | exact hn (SimpleGraph.Adj.symm (by assumption))

/-- **The claim in the last case of the proof of `cutsb:long`**: `B` and the triangle `dbc`, joined by
the edge `vb`, have a flexible order in which `v, d, b, c` appear in this order. -/
theorem pawOrder (hleaf : LeafOrderStatement.{u}) (hfour : FourStatement) (hbar : BarbellStatement)
    {d b c : V} (hd : d ∈ J) (hb : b ∈ J) (hc : c ∈ J) (hdb : G.Adj d b) (hdc : G.Adj d c)
    (hbc : G.Adj b c) (hvb : G.Adj v b) (hvd : ¬ G.Adj v d) (hvc : ¬ G.Adj v c) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r (B ∪ {d, b, c} : Finset V)),
      IsFlexible (OGraph.induce G (B ∪ {d, b, c}) r hr) ∧ r v < r d ∧ r d < r b ∧ r b < r c := by
  have hvd' : v ≠ d := fun e => F.hvJ (e ▸ hd)
  have hvb' := hvb.ne
  have hvc' : v ≠ c := fun e => F.hvJ (e ▸ hc)
  have hDJ : ∀ u ∈ ({d, b, c} : Finset V), u ∈ J := fun u hu => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hdv : ¬ G.Adj d v := fun h => hvd h.symm
  have hcv : ¬ G.Adj c v := fun h => hvc h.symm
  have hcJ : 3 ≤ J.card := by
    rw [← Finset.card_eq_three.2 ⟨d, b, c, hdb.ne, hdc.ne, hbc.ne, rfl⟩]
    exact Finset.card_le_card hDJ
  have hcard := F.card
  by_cases ht : B.card = 3 ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b
  · obtain ⟨l, r', hT⟩ := exists_isTri F.hv ht
    have hl : l ∈ B := by rw [hT.eq]; simp
    have hr' : r' ∈ B := by rw [hT.eq]; simp
    have n1 : ∀ {p q : V}, p ∈ B → p ≠ v → q ∈ J → ¬ G.Adj p q ∧ ¬ G.Adj q p := fun h1 h2 h3 =>
      ⟨F.cross _ h1 h2 _ (Or.inr h3), fun h => F.cross _ h1 h2 _ (Or.inr h3) h.symm⟩
    have n2 : ∀ {p q : V}, p ∈ B → q ∈ J → p ≠ q ∧ q ≠ p := fun h1 h2 =>
      ⟨(F.ne_of h2 h1).symm, F.ne_of h2 h1⟩
    have hlv := hT.ya.ne'
    have hrv := hT.yb.ne'
    let φ : Fin 6 → V := ![l, v, d, b, r', c]
    have hφ : Function.Injective φ := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [φ, hlv, hlv.symm, hrv, hrv.symm, hT.ab.ne, hT.ab.ne', n2 hl hd, n2 hl hb, n2 hl hc,
          n2 hr' hd, n2 hr' hb, n2 hr' hc, n2 F.hv hd, n2 F.hv hb, n2 F.hv hc, hdb.ne, hdb.ne',
          hdc.ne, hdc.ne', hbc.ne, hbc.ne']
    have hS : ∀ u, u ∈ B ∪ {d, b, c} ↔ ∃ i, φ i = u := fun u => by
      rw [hT.eq]
      simp only [φ, Fin.exists_fin_succ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      simp [eq_comm (a := u)]
      tauto
    obtain ⟨f, hf, hf'⟩ := exists_rank_fin hφ fun u hu => (hS u).1 hu
    refine ⟨f, hf, (isoOfInj (K := barbellSix) (D := OGraph.induce G _ f hf) hφ hS (fun i j => ?_)
      fun i j hij => ?_).isFlexible_iff.1 hbar, ?_, ?_, ?_⟩
    · have hm : ∀ i, φ i ∈ B ∪ {d, b, c} := fun i => (hS _).2 ⟨i, rfl⟩
      refine (and_iff_left ⟨hm i, hm j⟩ : _ ↔ G.Adj _ _).trans ?_
      unfold barbellSix
      fin_cases i <;> fin_cases j <;>
        simp [φ, hT.ya, hT.ya.symm, hT.yb, hT.yb.symm, hT.ab, hT.ab.symm, hdb, hdb.symm, hdc, hdc.symm,
          hbc, hbc.symm, hvb, hvb.symm, hvd, hvc, hdv, hcv, n1 hl hlv hd, n1 hl hlv hb, n1 hl hlv hc,
          n1 hr' hrv hd, n1 hr' hrv hb, n1 hr' hrv hc]
    · change f _ < f _
      rw [hf' i, hf' j]; exact_mod_cast hij
    · have k1 := hf' 1; have k2 := hf' 2
      change f v = 1 at k1; change f d = 2 at k2; omega
    · have k1 := hf' 2; have k2 := hf' 3
      change f d = 2 at k1; change f b = 3 at k2; omega
    · have k1 := hf' 3; have k2 := hf' 5
      change f b = 3 at k1; change f c = 5 at k2; omega
  · -- the side `B` with the leaf `b` as greatest vertex
    have hbB := F.disj b hb
    obtain ⟨f, hf, f1, f2⟩ := HasFlexibleOrderFrom.exists_greatest
      (hleaf V G B b v W.card F.ih (conn_iff.1 F.connB) F.cardB (by omega) ht hbB F.hv hvb.symm
        fun a ha h => F.eq_v ha (Or.inr hb) h.symm)
    have f3 : ∀ u ∈ B, f u < f b := fun u hu =>
      lt_of_le_of_ne (f1 u (Finset.mem_insert_of_mem hu)) fun e => hbB
        (hf (Finset.mem_insert_of_mem hu) (Finset.mem_insert_self _ _) e ▸ hu)
    -- the triangle with the leaf `v`
    let φ : Fin 4 → V := ![v, d, b, c]
    have hφ : Function.Injective φ := injective_four hvd' hvb' hvc' hdb.ne hdc.ne hbc.ne
    have hS : ∀ u, u ∈ insert v ({d, b, c} : Finset V) ↔ ∃ i, φ i = u := fun u => by
      simp [φ, Fin.exists_fin_succ, eq_comm (a := u)]
    obtain ⟨g, hg, hg'⟩ := exists_rank_fin hφ fun u hu => (hS u).1 hu
    have g0 : g v = 0 := hg' 0
    have g1 : g d = 1 := hg' 1
    have g2 : g b = 2 := hg' 2
    have g3 : g c = 3 := hg' 3
    have hup : Branch.LeafFlexible (OGraph.induce G (insert v {d, b, c}) g hg) v := by
      have h := orderUpTo_of_inj (H := pawFour) (D := OGraph.induce G (insert v {d, b, c}) g hg) hφ hS
        (fun i j => by
          have hm : ∀ i, φ i ∈ insert v ({d, b, c} : Finset V) := fun i => (hS _).2 ⟨i, rfl⟩
          refine (and_iff_left ⟨hm i, hm j⟩ : _ ↔ G.Adj _ _).trans ?_
          unfold pawFour
          fin_cases i <;> fin_cases j <;>
            simp [φ, hdb, hdb.symm, hdc, hdc.symm, hbc, hbc.symm, hvb, hvb.symm, hvd, hvc, hdv, hcv])
        (fun i j hij => by
          change g _ < g _
          rw [hg' i, hg' j]; exact_mod_cast hij) hfour.2.1
      exact Or.inr ⟨_, _, hvc'.symm, rfl, h.symm⟩
    have hext : ∀ u ∈ ({d, b, c} : Finset V), g v < g u := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> omega
    obtain ⟨r, hr, r1, -, r2, -, r3⟩ := Branch.exists_order_bridge (Γ := G) (B := B) (D := {d, b, c})
      (u := b) (v := v) (fun u hu hu' => F.disj u (hDJ u hu') hu) (by simp) F.hv (fun p hp q hq => by
        constructor
        · intro h
          have hpv := F.eq_v hp (Or.inr (hDJ q hq)) h
          subst hpv
          refine ⟨rfl, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl
          · exact absurd h hvd
          · rfl
          · exact absurd h hvc
        · rintro ⟨rfl, rfl⟩; exact hvb) hf hg (Or.inr hext) (Or.inl ⟨f2, hup⟩)
    have r4 := r3 (Or.inr ⟨f3 v F.hv, hext⟩)
    exact ⟨r, hr, r1, (r2 v F.hv d (by simp)).2 (f3 v F.hv), (r4 d (by simp) b (by simp)).2 (by omega),
      (r4 b (by simp) c (by simp)).2 (by omega)⟩

/-- `a, x` are appended to the order of `pawOrder` by Lemma `lem:pair` (ii). -/
theorem appendPair (hxc : ∀ j ∈ J, G.Adj x j) (hnvx : ¬ G.Adj v x) {a b c d : V}
    (hm : ∀ u, u ∈ J ↔ u = a ∨ u = b ∨ u = c ∨ u = d) (hab' : a ≠ b) (hva : G.Adj v a)
    (hnab : ¬ G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d) {r : V → ℤ}
    {hr : Set.InjOn r (B ∪ {d, b, c} : Finset V)}
    (hflex : IsFlexible (OGraph.induce G (B ∪ {d, b, c}) r hr)) (r1 : r v < r d) (r2 : r d < r b)
    (r3 : r b < r c) : HasFlexibleOrderFrom G W x := by
  obtain ⟨D, hD⟩ : ∃ D : Finset V, D = B ∪ {d, b, c} := ⟨_, rfl⟩
  have hmD : ∀ u, u ∈ D ↔ u ∈ B ∨ u = d ∨ u = b ∨ u = c := fun u => by
    rw [hD]; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨hr, hflex⟩ := isFlexible_congr hD.symm hflex
  have ha : a ∈ J := (hm a).2 (by simp)
  have hb : b ∈ J := (hm b).2 (by simp)
  have hc : c ∈ J := (hm c).2 (by simp)
  have hd : d ∈ J := (hm d).2 (by simp)
  have hax := (hxc a ha).symm
  have haD : a ∉ D := fun h => by
    rcases (hmD a).1 h with h | h | h | h
    · exact F.disj a ha h
    · exact had.ne h
    · exact hab' h
    · exact hac.ne h
  obtain ⟨p1, hp1, e1, l1⟩ := exists_rank_insert hr haD
  have hxD : x ∉ insert a D := fun h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact hax.ne h.symm
    · rcases (hmD x).1 h with h | h | h | h
      · exact F.hxB h
      · exact F.hxJ (h ▸ hd)
      · exact F.hxJ (h ▸ hb)
      · exact F.hxJ (h ▸ hc)
  obtain ⟨p2, hp2, e2, l2⟩ := exists_rank_insert hp1 hxD
  have hW : insert x (insert a D) = W := by
    ext u; simp only [Finset.mem_insert, hmD, F.mem, hm]; tauto
  rw [hW] at hp2
  have e3 : ∀ u ∈ D, p2 u = r u := fun u hu => by
    rw [e2 u (Finset.mem_insert_of_mem hu), e1 u hu]
  have l3 : p2 a < p2 x := l2 a (Finset.mem_insert_self _ _)
  have l4 : ∀ u ∈ D, p2 u < p2 a := fun u hu => by
    rw [e3 u hu, e2 a (Finset.mem_insert_self _ _), ← e1 u hu]; exact l1 u hu
  have hDW : ∀ u ∈ D, u ∈ W := fun u hu => by
    rw [← hW]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
  have hT : W \ {a, x} = D := by
    ext u
    rw [← hW]
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    have k1 : u = a → u ∉ D := fun e => e ▸ haD
    have k2 : u = x → u ∉ D := fun e h => hxD (e ▸ Finset.mem_insert_of_mem h)
    tauto
  have vD : v ∈ D := (hmD v).2 (Or.inl F.hv)
  have dD : d ∈ D := (hmD d).2 (by simp)
  have bD : b ∈ D := (hmD b).2 (by simp)
  have cD : c ∈ D := (hmD c).2 (by simp)
  have haW := F.hJW ha
  have hxW := F.hxW
  -- the contacts of `a, x`
  have hcon : ∀ u ∈ D, (G.Adj u a ∨ G.Adj u x) → u = v ∨ u = d ∨ u = b ∨ u = c := by
    intro u hu h
    rcases (hmD u).1 hu with h1 | h1
    · left
      rcases h with h | h
      · exact F.eq_v h1 (Or.inr ha) h
      · exact F.eq_v h1 (Or.inl rfl) h
    · exact Or.inr h1
  have v1 := e3 v vD
  have v2 := e3 d dD
  have v3 := e3 b bD
  have v4 := e3 c cD
  let E := OGraph.induce G W p2 hp2
  have adj : ∀ {p q : V}, p ∈ W → q ∈ W → G.Adj p q → E.graph.Adj p q := fun h1 h2 h => ⟨h, h1, h2⟩
  have hlast : IsLastContact E (E.verts \ {a, x}) a x c := by
    refine ⟨⟨by change c ∈ W \ _; rwa [hT], Or.inl (adj (hDW c cD) haW hac.symm)⟩, ?_⟩
    rintro u ⟨hu, hu'⟩ huc
    change u ∈ W \ _ at hu
    rw [hT] at hu
    change p2 u < p2 c
    rcases hcon u hu (hu'.imp And.left And.left) with rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · exact absurd rfl huc
  refine hasFlexibleOrderFrom_of_greatest (r := p2) (hr := hp2) (fun u hu => ?_) ?_
  · rcases eq_or_ne u x with rfl | hux
    · exact le_rfl
    · refine (l2 u ?_).le
      rw [← hW] at hu
      exact (Finset.mem_insert.1 hu).resolve_left hux
  · refine isFlexible_upper_pair_two (E := E) (a := a) (b := x) (h := b) (i := c) haW hxW
      (adj haW hxW hax) l3 (fun u hu h1 h2 => l4 u ?_) (isFlexible_sub_of_agree hflex e3 hT _)
      ⟨v, by change v ∈ W \ _; rwa [hT], adj (hDW v vD) haW hva, fun h => hnvx h.1⟩ hlast
      ⟨by change c ∈ W \ _; rwa [hT], adj (hDW c cD) haW hac.symm, adj (hDW c cD) hxW (hxc c hc).symm⟩
      ⟨⟨by change b ∈ W \ _; rwa [hT], Or.inr (adj (hDW b bD) hxW (hxc b hb).symm)⟩, c, hlast,
        fun e => by rw [e] at r3; exact lt_irrefl _ r3, ?_⟩
      ⟨by change b ∈ W \ _; rwa [hT], adj (hDW b bD) hxW (hxc b hb).symm, fun h => hnab h.1.symm⟩
    · rw [← hT]
      exact Finset.mem_sdiff.2 ⟨hu, by simp [h1, h2]⟩
    · rintro u ⟨hu, hu'⟩ huc hub
      change u ∈ W \ _ at hu
      rw [hT] at hu
      change p2 u < p2 b
      rcases hcon u hu (hu'.imp And.left And.left) with rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact absurd rfl hub
      · exact absurd rfl huc

set_option maxHeartbeats 2000000 in
/-- `|J| = 4`, the vertex `v` is adjacent to `a, b` and not to `c, d`, and `ac`, `bd` are edges. -/
theorem fourTwo_aux (hleaf : LeafOrderStatement.{u}) (htl : TriangleLeafStatement)
    (hfour : FourStatement) (hbar : BarbellStatement) (hJ : Conn G J) (hxc : ∀ j ∈ J, G.Adj x j)
    (hnvx : ¬ G.Adj v x) (hnc : ∃ p ∈ J, ∃ q ∈ J, p ≠ q ∧ ¬ G.Adj p q) {a b c d : V}
    (hm : ∀ u, u ∈ J ↔ u = a ∨ u = b ∨ u = c ∨ u = d) (hab : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d)
    (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hvc : ¬ G.Adj v c) (hvd : ¬ G.Adj v d) (hac : G.Adj a c) (hbd : G.Adj b d)
    (hiff : G.Adj a d ↔ G.Adj b c) : HasFlexibleOrderFrom G W x := by
  have ha : a ∈ J := (hm a).2 (by simp)
  have hb : b ∈ J := (hm b).2 (by simp)
  have hc : c ∈ J := (hm c).2 (by simp)
  have hd : d ∈ J := (hm d).2 (by simp)
  have hvJ := F.hvJ
  have nva : v ≠ a := hva.ne
  have nvb : v ≠ b := hvb.ne
  have nvc : v ≠ c := fun e => hvJ (e ▸ hc)
  have nvd : v ≠ d := fun e => hvJ (e ▸ hd)
  have key : HasFlexibleOrderFrom G {v, b, d, c} v → HasFlexibleOrderFrom G W x := fun h => by
    refine F.prefixAppend hleaf htl hnvx ha (hxc a ha).symm hva.symm ?_
    have e : insert v (J.erase a) = {v, b, d, c} := by
      ext u
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton, hm]
      have k1 : u = b → u ≠ a := fun e => e ▸ hab.symm
      have k2 : u = c → u ≠ a := fun e => e ▸ hac'.symm
      have k3 : u = d → u ≠ a := fun e => e ▸ had'.symm
      tauto
    rwa [e]
  by_cases h1 : G.Adj a d
  · have h2 := hiff.1 h1
    by_cases h3 : G.Adj c d
    · -- all of `ad`, `bc`, `cd` are edges
      have hnab : ¬ G.Adj a b := by
        intro h
        obtain ⟨p, hp, q, hq, hpq, hn⟩ := hnc
        rcases (hm p).1 hp with rfl | rfl | rfl | rfl <;>
          rcases (hm q).1 hq with rfl | rfl | rfl | rfl <;>
          first
            | exact hpq rfl
            | exact hn (by assumption)
            | exact hn (SimpleGraph.Adj.symm (by assumption))
      obtain ⟨r, hr, r0, r1, r2, r3⟩ := F.pawOrder hleaf hfour hbar hd hb hc hbd.symm h3.symm h2 hvb
        hvd hvc
      exact F.appendPair hxc hnvx hm hab hva hnab hac h1 r0 r1 r2 r3
    · -- a star with the centre `b`
      refine key (hasFlexibleOrderFrom_small (h := c) (conn_of_hub (c := b) (by simp) ?_) (Or.inr ?_)
        (by simp) (by simp) nvc ⟨b, by simp, ?_⟩ ⟨b, by simp, ?_⟩)
      · intro u hu hub
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hvb.symm
        · exact absurd rfl hub
        · exact hbd
        · exact h2
      · rw [Finset.card_insert_of_notMem (by simp [nvb, nvc, nvd]),
          Finset.card_eq_three.2 ⟨b, d, c, hbd', hbc', hcd'.symm, rfl⟩]
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · simp [nvb]
        · simp [hvb]
        · simp [hvd, hbd'.symm]
        · simp [hvc, hbc'.symm]
      · have hcv : ¬ G.Adj c v := fun h => hvc h.symm
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · simp [nvb, hcv]
        · simp [h2.symm]
        · simp [h3, hbd'.symm]
        · simp [hbc'.symm]
  · have h2 : ¬ G.Adj b c := fun h => h1 (hiff.2 h)
    by_cases h3 : G.Adj c d
    · obtain ⟨p1, p2, p3, p4⟩ := path_four hvb hbd h3.symm hvd hvc h2 nvd nvc hbc'
      exact key (hasFlexibleOrderFrom_small p1 (Or.inr p2) (by simp) (by simp) nvc p3 p4)
    · -- the path `cabd`
      refine F.allCut hleaf hJ hxc hnvx fun y hy hvy hcon => ?_
      rcases (hm y).1 hy with rfl | rfl | rfl | rfl
      · obtain ⟨p, -, q, hq, rfl, k2, k3⟩ := hcon.exists_adj (· = c)
          (Finset.mem_erase.2 ⟨hac'.symm, hc⟩) rfl (Finset.mem_erase.2 ⟨hab.symm, hb⟩) hbc'
        obtain ⟨q1, q2⟩ := Finset.mem_erase.1 hq
        rcases (hm q).1 q2 with rfl | rfl | rfl | rfl
        · exact q1 rfl
        · exact h2 k3.symm
        · exact k2 rfl
        · exact h3 k3
      · obtain ⟨p, -, q, hq, rfl, k2, k3⟩ := hcon.exists_adj (· = d)
          (Finset.mem_erase.2 ⟨hbd'.symm, hd⟩) rfl (Finset.mem_erase.2 ⟨hab, ha⟩) had'
        obtain ⟨q1, q2⟩ := Finset.mem_erase.1 hq
        rcases (hm q).1 q2 with rfl | rfl | rfl | rfl
        · exact h1 k3.symm
        · exact q1 rfl
        · exact h3 k3.symm
        · exact k2 rfl
      · exact hvc hvy
      · exact hvd hvy

/-- `|J| = 4`, and `v` is adjacent to exactly two vertices of `J`. -/
theorem fourTwo (hleaf : LeafOrderStatement.{u}) (htl : TriangleLeafStatement)
    (hfour : FourStatement) (hbar : BarbellStatement) (h4 : J.card = 4) (hJ : Conn G J)
    (hxc : ∀ j ∈ J, G.Adj x j) (hnvx : ¬ G.Adj v x)
    (hnc : ∃ p ∈ J, ∃ q ∈ J, p ≠ q ∧ ¬ G.Adj p q) {a b c d : V}
    (hm : ∀ u, u ∈ J ↔ u = a ∨ u = b ∨ u = c ∨ u = d) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hvc : ¬ G.Adj v c) (hvd : ¬ G.Adj v d) : HasFlexibleOrderFrom G W x := by
  have hub : ∀ {r s : V}, G.Adj v r → G.Adj r s → Conn G {v, r, s} := fun {r s} h1 h2 =>
    conn_of_hub (c := r) (by simp) (by
      intro u hu huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact h1.symm
      · exact absurd rfl huv
      · exact h2)
  by_cases k1 : G.Adj a c <;> by_cases k2 : G.Adj b d
  rotate_left
  · exact F.test4 h4 hJ hxc hnvx (y := b) (z := d) (r := a) (s := c) (fun u => (hm u).trans (by tauto)) hbd
      hab.symm hbc had.symm hcd.symm k2 hvb (hub hva k1)
  · exact F.test4 h4 hJ hxc hnvx (y := a) (z := c) (r := b) (s := d) (fun u => (hm u).trans (by tauto)) hac
      hab had hbc.symm hcd k1 hva (hub hvb k2)
  all_goals
    by_cases k3 : G.Adj a d <;> by_cases k4 : G.Adj b c
  · exact F.fourTwo_aux hleaf htl hfour hbar hJ hxc hnvx hnc (a := a) (b := b) (c := d) (d := c)
      (fun u => (hm u).trans (by tauto)) hab had hac hbd hbc hcd.symm hva hvb hvd hvc k3 k4
      (iff_of_false k1 k2)
  · exact F.test4 h4 hJ hxc hnvx (y := b) (z := c) (r := a) (s := d) (fun u => (hm u).trans (by tauto)) hbc
      hab.symm hbd hac.symm hcd k4 hvb (hub hva k3)
  · exact F.test4 h4 hJ hxc hnvx (y := a) (z := d) (r := b) (s := c) (fun u => (hm u).trans (by tauto)) had
      hab hac hbd.symm hcd.symm k3 hva (hub hvb k4)
  · exfalso
    obtain ⟨p, hp, q, hq, m1, m2, m3⟩ := hJ.exists_adj (fun u => u = a ∨ u = b) ((hm a).2 (by simp))
      (Or.inl rfl) ((hm c).2 (by simp)) (by simp [hac.symm, hbc.symm])
    rcases (hm q).1 hq with rfl | rfl | rfl | rfl
    · exact m2 (Or.inl rfl)
    · exact m2 (Or.inr rfl)
    · rcases m1 with rfl | rfl
      · exact k1 m3
      · exact k4 m3
    · rcases m1 with rfl | rfl
      · exact k3 m3
      · exact k2 m3
  · exact F.fourTwo_aux hleaf htl hfour hbar hJ hxc hnvx hnc hm hab hac had hbc hbd hcd hva hvb hvc hvd
      k1 k2 (iff_of_true k3 k4)
  · exact F.test4 h4 hJ hxc hnvx (y := b) (z := c) (r := a) (s := d) (fun u => (hm u).trans (by tauto)) hbc
      hab.symm hbd hac.symm hcd k4 hvb (hub hva k3)
  · exact F.test4 h4 hJ hxc hnvx (y := a) (z := d) (r := b) (s := c) (fun u => (hm u).trans (by tauto)) had
      hab hac hbd.symm hcd.symm k3 hva (hub hvb k4)
  · exact F.fourTwo_aux hleaf htl hfour hbar hJ hxc hnvx hnc hm hab hac had hbc hbd hcd hva hvb hvc hvd
      k1 k2 (iff_of_false k3 k4)

end CutFacts

end Eppdc.Long
