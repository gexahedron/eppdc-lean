module

public import Eppdc.Relay.Orders

/-!
# The pieces in the last step of `cuts:disconnected`

Let `v` and `x` be adjacent and let `x` be complete to the piece `P`.

* `conn_four`: a connected graph with four vertices is complete, or has two leaves, or is a square, a
  diamond or a paw.
* `piece_four`, `piece_large`, `piece_path`, `piece_complete`: the piece `P` is relayed, and
  `v, P, x` is strongly double with one mark, for suitable orders of `P`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Eppdc.Relay

open Eppdc SimpleGraph PerfMatching Joining Branch TwoConn Pair

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {v x : V} {K P W : Finset V}

/-- The graph on `a, b, c, d` is the square, the diamond or the paw of `lem:four`, in this order. -/
def FourCase (G : SimpleGraph V) (a b c d : V) : Prop :=
  (G.Adj a b ∧ ¬ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ ¬ G.Adj b d ∧ G.Adj c d) ∨
  (G.Adj a b ∧ G.Adj a c ∧ ¬ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d) ∨
  (¬ G.Adj a b ∧ G.Adj a c ∧ ¬ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d)

set_option maxHeartbeats 1000000 in
/-- A connected graph with four vertices that is not complete has two leaves or is the square, the
diamond or the paw. -/
theorem conn_four (hP : Conn G P) (h4 : P.card = 4) {p q : V} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q)
    (hn : ¬ G.Adj p q) :
    (∃ l ∈ P, ∃ s ∈ P, l ≠ s ∧ IsLeafIn G P l ∧ IsLeafIn G P s) ∨
    ∃ a b c d, P = {a, b, c, d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      FourCase G a b c d := by
  have h2 : ((P.erase p).erase q).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, hq⟩), Finset.card_erase_of_mem hp]
    omega
  obtain ⟨s, t, hst, hE⟩ := Finset.card_eq_two.1 h2
  have hs : s ≠ q ∧ s ≠ p ∧ s ∈ P := by
    have : s ∈ (P.erase p).erase q := by rw [hE]; simp
    simpa using this
  have ht : t ≠ q ∧ t ≠ p ∧ t ∈ P := by
    have : t ∈ (P.erase p).erase q := by rw [hE]; simp
    simpa using this
  have hm : ∀ y, y ∈ P ↔ y = p ∨ y = q ∨ y = s ∨ y = t := by
    intro y
    have : y ∈ (P.erase p).erase q ↔ y ∈ ({s, t} : Finset V) := by rw [hE]
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at this
    constructor
    · intro h; tauto
    · rintro (rfl | rfl | rfl | rfl)
      · exact hp
      · exact hq
      · exact hs.2.2
      · exact ht.2.2
  have hnb : ∀ y ∈ P, ∃ u ∈ P, G.Adj y u := by
    intro y hy
    obtain ⟨w, hw, hwy⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) y
    obtain ⟨a, ha, b, hb, k1, k2, k3⟩ := hP.exists_adj (· = y) hy rfl hw hwy
    exact ⟨b, hb, k1 ▸ k3⟩
  have hP4 : ∀ a b c d, (∀ y, (y = p ∨ y = q ∨ y = s ∨ y = t) ↔ (y = a ∨ y = b ∨ y = c ∨ y = d)) →
      P = {a, b, c, d} := fun a b c d h => by
    ext y; rw [hm, h]; simp
  have hqp : ¬ G.Adj q p := fun h => hn h.symm
  have np : ¬ G.Adj p p := fun h => h.ne rfl
  have nq : ¬ G.Adj q q := fun h => h.ne rfl
  -- leaves among `p` and `q`
  have leafp : ∀ {y z : V}, (y = p ∧ z = q ∨ y = q ∧ z = p) → ∀ {a b : V}, (a = s ∧ b = t ∨ a = t ∧ b = s) →
      G.Adj y a → ¬ G.Adj y b → IsLeafIn G P y := by
    intro y z hyz a b hab h1 h2
    refine ⟨a, (hm a).2 (by tauto), fun w hw => ⟨fun h => ?_, fun h => h ▸ h1⟩⟩
    by_contra h3
    have h4 := (hm w).1 hw
    rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h4 with rfl | rfl | rfl | rfl <;>
      first
        | exact np h
        | exact nq h
        | exact hn h
        | exact hqp h
        | exact h2 h
        | exact h3 rfl
  have hpn := hnb p hp
  have hqn := hnb q hq
  have hp1 : G.Adj p s ∨ G.Adj p t := by
    obtain ⟨u, hu, h⟩ := hpn
    rcases (hm u).1 hu with rfl | rfl | rfl | rfl
    · exact absurd h np
    · exact absurd h hn
    · exact Or.inl h
    · exact Or.inr h
  have hq1 : G.Adj q s ∨ G.Adj q t := by
    obtain ⟨u, hu, h⟩ := hqn
    rcases (hm u).1 hu with rfl | rfl | rfl | rfl
    · exact absurd h hqp
    · exact absurd h nq
    · exact Or.inl h
    · exact Or.inr h
  -- `y` is adjacent to `a, b`, and `z` only to `a`
  have one : ∀ {y z : V}, (y = p ∧ z = q ∨ y = q ∧ z = p) → ∀ {a b : V}, (a = s ∧ b = t ∨ a = t ∧ b = s) →
      G.Adj y a → G.Adj y b → G.Adj z a → ¬ G.Adj z b →
      (∃ l ∈ P, ∃ s ∈ P, l ≠ s ∧ IsLeafIn G P l ∧ IsLeafIn G P s) ∨
      ∃ a b c d, P = {a, b, c, d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        FourCase G a b c d := by
    intro y z hyz a b hab h1 h2 h3 h4
    have hzy : ¬ G.Adj z y := by rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have nzy : z ≠ y := by
      rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpq.symm
      · exact hpq
    have nab : a ≠ b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hst
      · exact hst.symm
    have nzb : z ≠ b := by
      rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [ht.1.symm, hs.1.symm, ht.2.1.symm, hs.2.1.symm]
    have hset : ∀ w, w ∈ P ↔ (w = z ∨ w = y ∨ w = a ∨ w = b) := fun w => by
      rw [hm]
      rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    by_cases h5 : G.Adj a b
    · right
      exact ⟨z, y, a, b, by ext w; rw [hset]; simp, nzy, h3.ne, nzb, h1.ne, h2.ne, nab,
        Or.inr (Or.inr ⟨hzy, h3, h4, h1, h2, h5⟩)⟩
    · left
      refine ⟨z, (hset z).2 (by tauto), b, (hset b).2 (by tauto), nzb,
        leafp (z := y) (by tauto) hab h3 h4, y, (hset y).2 (by tauto), fun w hw => ⟨fun h => ?_,
          fun h => h ▸ h2.symm⟩⟩
      rcases (hset w).1 hw with rfl | rfl | rfl | rfl
      · exact absurd h.symm h4
      · rfl
      · exact absurd h.symm h5
      · exact absurd h (fun h => h.ne rfl)
  by_cases a1 : G.Adj p s <;> by_cases a2 : G.Adj p t <;> by_cases a3 : G.Adj q s <;>
    by_cases a4 : G.Adj q t
  · right
    by_cases a5 : G.Adj s t
    · exact ⟨p, s, t, q, hP4 _ _ _ _ fun y => by
          constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp, hs.2.1.symm, ht.2.1.symm, hpq, hst, hs.1, ht.1,
        Or.inr (Or.inl ⟨a1, a2, hn, a5, a3.symm, a4.symm⟩)⟩
    · exact ⟨p, s, q, t, hP4 _ _ _ _ fun y => by
          constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp, hs.2.1.symm, hpq, ht.2.1.symm, hs.1, hst,
        ht.1.symm, Or.inl ⟨a1, hn, a2, a3.symm, a5, a4⟩⟩
  · exact one (y := p) (z := q) (by tauto) (a := s) (b := t) (by tauto) a1 a2 a3 a4
  · exact one (y := p) (z := q) (by tauto) (a := t) (b := s) (by tauto) a2 a1 a4 a3
  · exact absurd hq1 (by tauto)
  · exact one (y := q) (z := p) (by tauto) (a := s) (b := t) (by tauto) a3 a4 a1 a2
  · exact Or.inl ⟨p, hp, q, hq, hpq, leafp (z := q) (by tauto) (a := s) (b := t) (by tauto) a1 a2,
      leafp (z := p) (by tauto) (a := s) (b := t) (by tauto) a3 a4⟩
  · exact Or.inl ⟨p, hp, q, hq, hpq, leafp (z := q) (by tauto) (a := s) (b := t) (by tauto) a1 a2,
      leafp (z := p) (by tauto) (a := t) (b := s) (by tauto) a4 a3⟩
  · exact absurd hq1 (by tauto)
  · exact one (y := q) (z := p) (by tauto) (a := t) (b := s) (by tauto) a4 a3 a2 a1
  · exact Or.inl ⟨p, hp, q, hq, hpq, leafp (z := q) (by tauto) (a := t) (b := s) (by tauto) a2 a1,
      leafp (z := p) (by tauto) (a := s) (b := t) (by tauto) a3 a4⟩
  · exact Or.inl ⟨p, hp, q, hq, hpq, leafp (z := q) (by tauto) (a := t) (b := s) (by tauto) a2 a1,
      leafp (z := p) (by tauto) (a := t) (b := s) (by tauto) a4 a3⟩
  · exact absurd hq1 (by tauto)
  all_goals exact absurd hp1 (by tauto)

/-- A rank in which the vertices `φ 0, φ 1, …` have the natural order. -/
theorem exists_rank_fin {n : ℕ} {φ : Fin n → V} (hφ : Function.Injective φ)
    (hW : ∀ y, y ∈ W ↔ ∃ i, φ i = y) :
    ∃ r : V → ℤ, Set.InjOn r W ∧ ∀ i, r (φ i) = (i.1 : ℤ) := by
  obtain ⟨r, hr⟩ : ∃ r : V → ℤ, ∀ i, r (φ i) = (i.1 : ℤ) :=
    ⟨Function.extend φ (fun i => (i.1 : ℤ)) 0, fun i => hφ.extend_apply _ _ i⟩
  refine ⟨r, fun u hu w hw huw => ?_, hr⟩
  obtain ⟨i, rfl⟩ := (hW u).1 hu
  obtain ⟨j, rfl⟩ := (hW w).1 hw
  rw [hr, hr] at huw
  rw [Fin.ext (Int.ofNat_inj.1 huw)]

/-- A strong double system on an explicit graph with the vertices `0, …, 4` gives a strongly double
order after `v`. -/
theorem relay_of_natOrder {H : SimpleGraph (Fin 5)} (h : ∃ 𝔖, StrongDouble (natOrder H) 0 𝔖)
    {φ : Fin 5 → V} (hφ : Function.Injective φ) (h0 : φ 0 = v)
    (hadj : ∀ i j, i < j → (G.Adj (φ i) (φ j) ↔ H.Adj i j)) (hW : ∀ y, y ∈ insert v P ↔ ∃ i, φ i = y)
    (hv : v ∉ P) (hx : x ∉ insert v P) (hc : ∃ y ∈ P, G.Adj x y) : HasRelay G v x P := by
  obtain ⟨𝔖, h⟩ := h
  obtain ⟨r, hr, e⟩ := exists_rank_fin hφ hW
  have hadj' := adj_iff_of_lt hadj
  have hm : ∀ i, φ i ∈ insert v P := fun i => (hW _).2 ⟨i, rfl⟩
  obtain ⟨𝔖', h', -⟩ := Double.strongDouble_transport (D := natOrder H)
    (D' := OGraph.induce G (insert v P) r hr) (φ := φ) hφ.injOn (by
      ext y
      change y ∈ insert v P ↔ y ∈ Finset.univ.image φ
      rw [hW, Finset.mem_image]
      simp) (fun i _ j _ => (and_iff_left ⟨hm i, hm j⟩).trans (hadj' i j))
    (fun i _ j _ => by
      change r (φ i) < r (φ j) ↔ ((i.1 : ℤ) < j.1)
      rw [e, e]) h
  rw [h0] at h'
  have h1 := twoFlex_of_strongDouble (mark := fun _ => True) hv h' fun _ _ => trivial
  have hr' : Set.InjOn r P := hr.mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
  exact ⟨r, hr', relayed_d hr' hv hx hc (h1.mono fun _ h => h.1)⟩

section Piece

variable (hvP : v ∉ P) (hxP : x ∉ P) (hvx : G.Adj v x) (hxall : ∀ y ∈ P, G.Adj x y)
include hvP hxP hvx hxall

omit [DecidableEq V] hvP hxall in
theorem notMem_insert' [DecidableEq V] : x ∉ insert v P := by
  rw [Finset.mem_insert]; exact fun h => h.elim hvx.ne' hxP

/-- A piece with a flexible order whose greatest vertex is a contact of `v`. -/
theorem piece_flexible (hsweep : SweepStatement.{u}) {r : V → ℤ} {hr : Set.InjOn r P} {j : V}
    (hj : j ∈ P) (hmax : ∀ y ∈ P, r y ≤ r j) (hvj : G.Adj v j) (hc : ∃ y ∈ P, y ≠ j ∧ G.Adj v y)
    (h : IsFlexible (OGraph.induce G P r hr)) : HasRelay G v x P ∧ HasOne G v x (insert x P) :=
  ⟨hasRelay_of_flexible h hvP (notMem_insert' hxP hvx) ⟨j, hj, hvj⟩ ⟨j, hj, hxall j hj⟩,
    hasOne_of_sweep hsweep hj hmax hvP hxP hvx hvj hc hxall (Or.inl h)⟩

/-- A complete piece with at least three vertices and two contacts of `v`; if it has at least four
vertices, then `v` is complete to it. -/
theorem piece_complete (hdense : DenseThreeStatement.{u}) (h3 : 3 ≤ P.card)
    (hP : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → G.Adj a b) (hc : ∃ y ∈ P, G.Adj v y)
    (h4 : 4 ≤ P.card → ∀ y ∈ P, G.Adj v y) :
    ((∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) → HasRelay G v x P) ∧
      HasOne G v x (insert x P) := by
  constructor
  · rintro ⟨a, ha, b, hb, hab, hva, hvb⟩
    exact (dense_dbl hdense hvP h3 hP hb hvb ⟨a, ha, hab, hva⟩).1.relay hvP (notMem_insert' hxP hvx)
      ⟨a, ha, hxall a ha⟩
  · obtain ⟨y, hy, hvy⟩ := hc
    have hcard := Finset.card_insert_of_notMem hxP
    refine (dense_dbl hdense (K := insert x P) (z := x) ?_ (by omega) ?_ (Finset.mem_insert_self _ _) hvx
      ⟨y, Finset.mem_insert_of_mem hy, fun e => hxP (e ▸ hy), hvy⟩).2.1 ?_
    · rw [Finset.mem_insert]; exact fun h => h.elim hvx.ne hvP
    · intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with e1 | ha <;> rcases Finset.mem_insert.1 hb with e2 | hb
      · exact absurd (e1.trans e2.symm) hab
      · rw [e1]; exact hxall b hb
      · rw [e2]; exact (hxall a ha).symm
      · exact hP a ha b hb hab
    · by_cases h5 : 4 ≤ P.card
      · left
        intro a ha
        rcases Finset.mem_insert.1 ha with e1 | ha
        · rw [e1]; exact hvx
        · exact h4 h5 a ha
      · right; omega

/-- A piece with four vertices that is not complete. -/
theorem piece_four (hsweep : SweepStatement.{u}) (hfull : FourFullStatement) (hP : Conn G P)
    (h4 : P.card = 4) (hvall : ∀ y ∈ P, G.Adj v y) {p q : V} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q)
    (hn : ¬ G.Adj p q) : HasRelay G v x P ∧ HasOne G v x (insert x P) := by
  have hx := notMem_insert' hxP hvx
  rcases conn_four hP h4 hp hq hpq hn with ⟨l, hl, s, hs, hls, h1, h2⟩ |
    ⟨a, b, c, d, hPe, nab, nac, nad, nbc, nbd, ncd, hF⟩
  · obtain ⟨r, hr, -, hmax, hf⟩ := exists_flexible_order_small (conn_iff.1 hP) (Or.inr h4) hl hs hls h1 h2
    exact piece_flexible hvP hxP hvx hxall hsweep hs hmax (hvall s hs) ⟨l, hl, hls, hvall l hl⟩ hf
  have hm : ∀ y, y ∈ P ↔ y = a ∨ y = b ∨ y = c ∨ y = d := fun y => by rw [hPe]; simp
  have ha : a ∈ P := (hm a).2 (by tauto)
  have hb : b ∈ P := (hm b).2 (by tauto)
  have hc : c ∈ P := (hm c).2 (by tauto)
  have hd : d ∈ P := (hm d).2 (by tauto)
  have va := hvall a ha
  have vb := hvall b hb
  have vc := hvall c hc
  have vd := hvall d hd
  constructor
  · obtain ⟨f1, f2, f3⟩ := hfull
    have mem5 : ∀ {a' b' c' d' : V}, (∀ y, (y = a ∨ y = b ∨ y = c ∨ y = d) ↔
        (y = a' ∨ y = b' ∨ y = c' ∨ y = d')) → ∀ y, y ∈ insert v P ↔
        ∃ i, (![v, a', b', c', d'] : Fin 5 → V) i = y := fun h y => by
      rw [← mem_five, Finset.mem_insert, hm, h]; simp
    rcases hF with ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩
    · exact relay_of_natOrder f1 (φ := ![v, a, b, c, d])
        (injective_five va.ne vb.ne vc.ne vd.ne nab nac nad nbc nbd ncd) rfl
        (adj_five (iff_of_true va (by simp [squareFull])) (iff_of_true vb (by simp [squareFull]))
          (iff_of_true vc (by simp [squareFull])) (iff_of_true vd (by simp [squareFull]))
          (iff_of_true k1 (by simp [squareFull])) (iff_of_false k2 (by simp [squareFull]))
          (iff_of_true k3 (by simp [squareFull])) (iff_of_true k4 (by simp [squareFull]))
          (iff_of_false k5 (by simp [squareFull])) (iff_of_true k6 (by simp [squareFull])))
        (mem5 fun y => by tauto) hvP hx ⟨a, ha, hxall a ha⟩
    · exact relay_of_natOrder f2 (φ := ![v, a, b, d, c])
        (injective_five va.ne vb.ne vd.ne vc.ne nab nad nac nbd nbc ncd.symm) rfl
        (adj_five (iff_of_true va (by simp [diamondFull])) (iff_of_true vb (by simp [diamondFull]))
          (iff_of_true vd (by simp [diamondFull])) (iff_of_true vc (by simp [diamondFull]))
          (iff_of_true k1 (by simp [diamondFull])) (iff_of_false k3 (by simp [diamondFull]))
          (iff_of_true k2 (by simp [diamondFull])) (iff_of_true k5 (by simp [diamondFull]))
          (iff_of_true k4 (by simp [diamondFull])) (iff_of_true k6.symm (by simp [diamondFull])))
        (mem5 fun y => by tauto) hvP hx ⟨a, ha, hxall a ha⟩
    · exact relay_of_natOrder f3 (φ := ![v, a, c, b, d])
        (injective_five va.ne vc.ne vb.ne vd.ne nac nab nad nbc.symm ncd nbd) rfl
        (adj_five (iff_of_true va (by simp [pawFull])) (iff_of_true vc (by simp [pawFull]))
          (iff_of_true vb (by simp [pawFull])) (iff_of_true vd (by simp [pawFull]))
          (iff_of_true k2 (by simp [pawFull])) (iff_of_false k1 (by simp [pawFull]))
          (iff_of_false k3 (by simp [pawFull])) (iff_of_true k4.symm (by simp [pawFull]))
          (iff_of_true k6 (by simp [pawFull])) (iff_of_true k5 (by simp [pawFull])))
        (mem5 fun y => by tauto) hvP hx ⟨a, ha, hxall a ha⟩
  · obtain ⟨φ, hφd⟩ : ∃ φ : Fin 4 → V, φ = ![a, b, c, d] := ⟨_, rfl⟩
    have hφ : Function.Injective φ := hφd ▸ injective_four nab nac nad nbc nbd ncd
    have hPφ : ∀ y, y ∈ P ↔ ∃ i, φ i = y := by
      intro y
      rw [hm, hφd]
      simp only [Fin.exists_fin_succ, eq_comm (b := y)]
      simp
    obtain ⟨r, hr, e⟩ := exists_rank_fin hφ hPφ
    have e3 : φ 3 = d := by rw [hφd]; rfl
    have hpat : FourPattern G r P := by
      have hlt : ∀ a b : Fin 4, a < b → r (φ a) < r (φ b) := fun a b hab => by
        rw [e, e]; exact Int.ofNat_lt.2 hab
      have mk : ∀ H : SimpleGraph (Fin 4), (H = squareFour ∨ H = pawFour ∨ H = diamondFour) →
          (∀ i j, i < j → (G.Adj (φ i) (φ j) ↔ H.Adj i j)) → FourPattern G r P := fun H h h' =>
        ⟨H, φ, h, hlt, hPφ, adj_iff_of_lt h'⟩
      subst hφd
      rcases hF with ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩
      · refine mk _ (Or.inl rfl) fun i j hij => ?_
        fin_cases i <;> fin_cases j <;> first
          | exact absurd hij (by decide)
          | simp [squareFour, k1, k2, k3, k4, k5, k6]
      · refine mk _ (Or.inr (Or.inr rfl)) fun i j hij => ?_
        fin_cases i <;> fin_cases j <;> first
          | exact absurd hij (by decide)
          | simp [diamondFour, k1, k2, k3, k4, k5, k6]
      · refine mk _ (Or.inr (Or.inl rfl)) fun i j hij => ?_
        fin_cases i <;> fin_cases j <;> first
          | exact absurd hij (by decide)
          | simp [pawFour, k1, k2, k3, k4, k5, k6]
    refine hasOne_of_sweep hsweep (r := r) (hr := hr) hd (fun y hy => ?_) hvP hxP hvx vd ⟨a, ha, nad, va⟩
      hxall (Or.inr ⟨hpat, hvall⟩)
    obtain ⟨i, rfl⟩ := (hPφ y).1 hy
    rw [← e3, e, e]
    have := i.2
    change (i.1 : ℤ) ≤ 3
    omega

omit [DecidableEq V] hvP hxP hvx hxall in
/-- A connected graph that is not complete has an eligible vertex. -/
theorem exists_eligible [DecidableEq V] (hP : Conn G P) {p q : V} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q)
    (hn : ¬ G.Adj p q) : ∃ y ∈ P, Conn G (P.erase y) ∧ y ≠ p ∧ ¬ G.Adj p y := by
  classical
  let N := P.filter fun u => u = p ∨ G.Adj p u
  have hN : ∀ u, u ∈ N ↔ u ∈ P ∧ (u = p ∨ G.Adj p u) := fun u => Finset.mem_filter
  let 𝒯 := P.powerset.filter fun T => N ⊆ T ∧ Conn G T ∧ T ≠ P
  have hN𝒯 : N ∈ 𝒯 := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
    Finset.Subset.refl _, conn_of_hub (c := p) ((hN p).2 ⟨hp, Or.inl rfl⟩) fun u hu hup =>
      ((hN u).1 hu).2.resolve_left hup, fun e => by
        have : q ∈ N := by rw [e]; exact hq
        exact ((hN q).1 this).2.elim hpq.symm hn⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image 𝒯 Finset.card ⟨N, hN𝒯⟩
  obtain ⟨hTP, hNT, hTc, hTne⟩ := Finset.mem_filter.1 hT
  rw [Finset.mem_powerset] at hTP
  obtain ⟨z, hz, hzT⟩ : ∃ z ∈ P, z ∉ T := by
    by_contra h
    push Not at h
    exact hTne (Finset.Subset.antisymm hTP h)
  have hpT : p ∈ T := hNT ((hN p).2 ⟨hp, Or.inl rfl⟩)
  obtain ⟨a, ha, y, hy, k1, k2, k3⟩ := hP.exists_adj (· ∈ T) hp hpT hz hzT
  have hyT : insert y T = P := by
    by_contra h
    have h1 := hmax (insert y T) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (Finset.insert_subset hy hTP), hNT.trans (Finset.subset_insert _ _), hTc.insert k1 k3.symm, h⟩)
    rw [Finset.card_insert_of_notMem k2] at h1
    omega
  refine ⟨y, hy, ?_, fun e => k2 (e ▸ hpT), fun h => k2 (hNT ((hN y).2 ⟨hy, Or.inr h⟩))⟩
  rw [← hyT, Finset.erase_insert k2]; exact hTc

/-- A piece with at least five vertices that is not complete. -/
theorem piece_large (hsweep : SweepStatement.{u}) {n : ℕ} (ih : RootBelow.{u} n) (hP : Conn G P)
    (h5 : 5 ≤ P.card) (hPn : P.card < n) (hvall : ∀ y ∈ P, G.Adj v y) {p q : V} (hp : p ∈ P)
    (hq : q ∈ P) (hpq : p ≠ q) (hn : ¬ G.Adj p q) :
    HasRelay G v x P ∧ HasOne G v x (insert x P) := by
  obtain ⟨y, hy, hyc, hyp, hpy⟩ := exists_eligible hP hp hq hpq hn
  obtain ⟨r, hr, hmax, hf⟩ := HasFlexibleOrderFrom.exists_greatest
    (hasOrder_of_rootBelow ih hP h5 hPn hy hyc ⟨p, hp, hyp.symm, fun h => hpy h.symm⟩)
  exact piece_flexible hvP hxP hvx hxall hsweep hy hmax (hvall y hy) ⟨p, hp, hyp.symm, hvall p hp⟩ hf

/-- A piece with at least four vertices, to which `v` and `x` are complete. -/
theorem piece_big (hsweep : SweepStatement.{u}) (hfull : FourFullStatement)
    (hdense : DenseThreeStatement.{u}) {n : ℕ} (ih : RootBelow.{u} n) (hP : Conn G P)
    (h4 : 4 ≤ P.card) (hPn : P.card < n) (hvall : ∀ y ∈ P, G.Adj v y) :
    HasRelay G v x P ∧ HasOne G v x (insert x P) := by
  by_cases hc : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → G.Adj a b
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < P.card)
    obtain ⟨h1, h2⟩ := piece_complete hvP hxP hvx hxall hdense (by omega) hc ⟨a, ha, hvall a ha⟩
      fun _ => hvall
    exact ⟨h1 ⟨a, ha, b, hb, hab, hvall a ha, hvall b hb⟩, h2⟩
  · push Not at hc
    obtain ⟨p, hp, q, hq, hpq, hn⟩ := hc
    rcases h4.eq_or_lt with h | h
    · exact piece_four hvP hxP hvx hxall hsweep hfull hP h.symm hvall hp hq hpq hn
    · exact piece_large hvP hxP hvx hxall hsweep ih hP h hPn hvall hp hq hpq hn

end Piece

end Eppdc.Relay
