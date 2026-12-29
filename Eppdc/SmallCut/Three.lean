module

public import Eppdc.SmallCut.Basic

/-!
# A connected graph `J` with three vertices: the setting and the pair test

* `Three G W Y B x v a b c`: the situation of Section 12 with `J = {a, b, c}`, `B = W \ Y` and at
  least seven vertices. It is symmetric in `a, b, c` (`Three.swap`, `Three.rotate`).
* `Three.pairTest`: Lemma `cutsb:pairtest` for `n ≥ 7`.
-/

@[expose] public section

namespace Eppdc.SmallCut

open SimpleGraph Eppdc.TwoConn Eppdc.Joining

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W Y B : Finset V} {x v a b c : V}

/-- The situation of Section 12 with `J = {a, b, c}` and at least seven vertices. -/
structure Three (G : SimpleGraph V) (W Y B : Finset V) (x v a b c : V) : Prop where
  setup : CutSetup G W
  h7 : 7 ≤ W.card
  elig : Eligible G W x
  deg : ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj x a ∧ G.Adj x b
  cut : IsCutVertexOn G W v
  comp : IsComponentAt G W v Y
  memY : ∀ w, w ∈ Y ↔ w = x ∨ w = a ∨ w = b ∨ w = c
  memW : ∀ w, w ∈ W ↔ w ∈ B ∨ w = x ∨ w = a ∨ w = b ∨ w = c
  eqB : B = W \ Y
  xB : x ∉ B
  aB : a ∉ B
  bB : b ∉ B
  cB : c ∉ B
  xa : x ≠ a
  xb : x ≠ b
  xc : x ≠ c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  vB : v ∈ B
  conn : Conn G B
  cardY : Y.card = 4
  cardB : B.card + 4 = W.card
  far : ∀ w ∈ B, w ≠ v → ¬ G.Adj x w ∧ ¬ G.Adj a w ∧ ¬ G.Adj b w ∧ ¬ G.Adj c w

namespace Three

theorem swap (T : Three G W Y B x v a b c) : Three G W Y B x v b a c :=
  { T with
    memY := fun w => by rw [T.memY]; tauto
    memW := fun w => by rw [T.memW]; tauto
    aB := T.bB, bB := T.aB, xa := T.xb, xb := T.xa, ab := T.ab.symm, ac := T.bc, bc := T.ac
    far := fun w hw h => by have := T.far w hw h; tauto }

theorem rotate (T : Three G W Y B x v a b c) : Three G W Y B x v b c a :=
  { T with
    memY := fun w => by rw [T.memY]; tauto
    memW := fun w => by rw [T.memW]; tauto
    aB := T.bB, bB := T.cB, cB := T.aB, xa := T.xb, xb := T.xc, xc := T.xa
    ab := T.bc, ac := T.ab.symm, bc := T.ac.symm
    far := fun w hw h => by have := T.far w hw h; tauto }

/-- The order `c, b, a`. -/
theorem flip (T : Three G W Y B x v a b c) : Three G W Y B x v c b a := T.rotate.swap

/-- The order `a, c, b`. -/
theorem swap' (T : Three G W Y B x v a b c) : Three G W Y B x v a c b := T.rotate.rotate.swap

theorem hx (T : Three G W Y B x v a b c) : x ∈ Y := (T.memY x).2 (by simp)

theorem hv (T : Three G W Y B x v a b c) : v ∈ W := T.cut.1

theorem ne {w : V} (hw : w ∉ B) (T : Three G W Y B x v a b c) : v ≠ w := fun h => hw (h ▸ T.vB)

/-- A vertex of `B` other than `v`. -/
theorem exists_far (T : Three G W Y B x v a b c) : ∃ w ∈ B, w ≠ v := by
  have h1 := T.cardB
  have h2 := T.h7
  exact Finset.exists_mem_ne (by omega) v

theorem out (T : Three G W Y B x v a b c) : ∃ w ∈ W, w ≠ v ∧ w ∉ Y := by
  obtain ⟨w, hw, hwv⟩ := T.exists_far
  rw [T.eqB, Finset.mem_sdiff] at hw
  exact ⟨w, hw.1, hwv, hw.2⟩

/-- Two contacts of `v` in `Y`, by (C3). -/
theorem contacts (T : Three G W Y B x v a b c) :
    ∃ p ∈ Y, ∃ q ∈ Y, p ≠ q ∧ G.Adj v p ∧ G.Adj v q :=
  two_contacts T.setup T.hv T.comp T.out (by rw [T.cardY]; omega)

/-- The set `U` is nonempty, and it has at least two elements if `vx` is not an edge. -/
theorem contacts_v (T : Three G W Y B x v a b c) :
    (G.Adj v a ∨ G.Adj v b ∨ G.Adj v c) ∧ (¬ G.Adj v x →
      (G.Adj v a ∧ G.Adj v b) ∨ (G.Adj v a ∧ G.Adj v c) ∨ (G.Adj v b ∧ G.Adj v c)) := by
  obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := T.contacts
  rcases (T.memY p).1 hp with rfl | rfl | rfl | rfl <;>
    rcases (T.memY q).1 hq with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hpq | tauto

/-- The set `A` is nonempty, and it has at least two elements if `vx` is not an edge. -/
theorem contacts_x (T : Three G W Y B x v a b c) :
    (G.Adj x a ∨ G.Adj x b ∨ G.Adj x c) ∧ (¬ G.Adj v x →
      (G.Adj x a ∧ G.Adj x b) ∨ (G.Adj x a ∧ G.Adj x c) ∨ (G.Adj x b ∧ G.Adj x c)) := by
  obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := T.deg
  have key : ∀ p ∈ W, G.Adj x p → p = v ∨ p = a ∨ p = b ∨ p = c := fun p hp h => by
    rcases (T.memW p).1 hp with h' | h' | h'
    · by_contra hcon
      exact (T.far p h' fun e => hcon (Or.inl e)).1 h
    · exact absurd h'.symm h.ne
    · exact Or.inr h'
  have hs : G.Adj x v ↔ G.Adj v x := G.adj_comm _ _
  rcases key p hp h1 with rfl | rfl | rfl | rfl <;> rcases key q hq h2 with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hpq | tauto

/-- **Lemma `cutsb:pairtest`** for `n ≥ 7`, with `y, p, q` in the places of `a, b, c`. -/
theorem pairTest (T : Three G W Y B x v a b c) (h1 : G.Adj a x) (h2 : G.Adj b v) (h3 : G.Adj b c)
    (h4 : (G.Adj c a ∧ ¬ G.Adj c x) ∨ (G.Adj c x ∧ ¬ G.Adj c a))
    (h5 : ∃ w, (w = v ∨ w = b ∨ w = c) ∧ G.Adj w a ∧ ¬ G.Adj w x) :
    HasFlexibleOrderFrom G W x := by
  obtain ⟨w, hw, hwv⟩ := T.exists_far
  have e1 := T.cardB
  have e2 := T.h7
  have h := order_insert_two T.setup.ih T.conn (by omega) (by omega) T.bB T.cB T.bc
    ⟨v, T.vB, h2⟩ ⟨b, Finset.mem_insert_self _ _, h3.symm⟩ ⟨w, hw, (T.far w hw hwv).2.2.2⟩
  obtain ⟨z, hz, hz'⟩ := h5
  refine append_pair (a := a) (b := x) h (fun u => ?_) ?_ ?_ h1 ⟨z, ?_, hz'⟩
    (Finset.mem_insert_self _ _) h4
  · rw [T.memW, Finset.mem_insert, Finset.mem_insert]; tauto
  · simp [T.aB, T.ab, T.ac]
  · simp [T.xB, T.xb, T.xc]
  · rcases hz with rfl | rfl | rfl <;> simp [T.vB]

end Three

/-- The situation `Three` for a component `Y` with four vertices. -/
theorem exists_three {G : SimpleGraph V} (S : CutSetup G W) (h7 : 7 ≤ W.card) (hel : Eligible G W x)
    (hdeg : ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj x a ∧ G.Adj x b) (hcut : IsCutVertexOn G W v)
    (hY : IsComponentAt G W v Y) (hx : x ∈ Y) (h3 : (Y.erase x).card = 3) :
    ∃ a b c, Y.erase x = {a, b, c} ∧ Three G W Y (W \ Y) x v a b c := by
  obtain ⟨a, b, c, hab, hac, hbc, hJ⟩ := Finset.card_eq_three.1 h3
  have hYe : ∀ w, w ∈ Y ↔ w = x ∨ w = a ∨ w = b ∨ w = c := fun w => by
    rw [← Finset.insert_erase hx, hJ]; simp
  have hne : ∀ w ∈ Y.erase x, x ≠ w := fun w hw => (Finset.mem_erase.1 hw).1.symm
  rw [hJ] at hne
  have hn : ∀ w, w = x ∨ w = a ∨ w = b ∨ w = c → w ∉ W \ Y := fun w hw h =>
    (Finset.mem_sdiff.1 h).2 ((hYe w).2 hw)
  have hY4 : Y.card = 4 := by rw [← Finset.card_erase_add_one hx, h3]
  refine ⟨a, b, c, hJ, ⟨S, h7, hel, hdeg, hcut, hY, hYe, fun w => ?_, rfl, hn _ (by simp),
    hn _ (by simp), hn _ (by simp), hn _ (by simp), hne _ (by simp), hne _ (by simp),
    hne _ (by simp), hab, hac, hbc, Finset.mem_sdiff.2 ⟨hcut.1, hY.2.1⟩,
    conn_compl (conn_iff.2 S.connected) hcut.1 hY, hY4, ?_, fun w hw hwv => ?_⟩⟩
  · rw [← hYe, Finset.mem_sdiff]
    have := @hY.1 w
    tauto
  · rw [← hY4]; exact Finset.card_sdiff_add_card_eq_card hY.1
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hw
    have : ∀ u ∈ Y, ¬ G.Adj u w := fun u hu h => h2 (hY.2.2.2 u hu w h1 hwv h)
    exact ⟨this _ ((hYe _).2 (by simp)), this _ ((hYe _).2 (by simp)), this _ ((hYe _).2 (by simp)),
      this _ ((hYe _).2 (by simp))⟩

end Eppdc.SmallCut
