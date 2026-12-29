module

public import Eppdc.SmallCut.Triangle

/-!
# The graph `J` is a path with three vertices: Proposition `cutsb:P3` for `n ≥ 7`

In the statements about `T : Three G W Y B x v a b c` the path is `a b c`. As in the paper, `A` and
`U` are the sets of the neighbours of `x` and of `v` in `J = {a, b, c}`.
-/

@[expose] public section

namespace Eppdc.SmallCut

open SimpleGraph Eppdc.TwoConn Eppdc.Joining

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W Y B : Finset V} {x v a b c : V}

/-- Lemma `lem:trees` for the path `l a b c` with first vertex `l`. -/
theorem order_path_four {l : V} (h1 : G.Adj l a) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : ¬ G.Adj a c) (h2 : ¬ G.Adj l b) (h3 : ¬ G.Adj l c) (nlb : l ≠ b) (nlc : l ≠ c)
    (nac : a ≠ c) (hW : ∀ w, w ∈ W ↔ w = l ∨ w = a ∨ w = b ∨ w = c) :
    HasFlexibleOrderFrom G W l := by
  have e : W = {l, a, b, c} := by ext w; simp [hW]
  obtain ⟨k1, k2, k3, k4⟩ := path_four h1 hab hbc h2 h3 hac nlb nlc nac
  rw [e]
  exact hasFlexibleOrderFrom_small k1 (Or.inr k2) (by simp) (by simp) nlc k3 k4

/-- Lemma `lem:trees` for the star with centre `b` and leaves `l, a, c`. -/
theorem order_star_four {l : V} (h1 : G.Adj l b) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : ¬ G.Adj a c) (h2 : ¬ G.Adj l a) (h3 : ¬ G.Adj l c) (nla : l ≠ a) (nlc : l ≠ c)
    (nac : a ≠ c) (hW : ∀ w, w ∈ W ↔ w = l ∨ w = a ∨ w = b ∨ w = c) :
    HasFlexibleOrderFrom G W l := by
  have e : W = {l, a, b, c} := by ext w; simp [hW]
  have hc : ({l, a, b, c} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [nla, h1.ne, nlc]), Finset.card_eq_three.2
      ⟨a, b, c, hab.ne, nac, hbc.ne, rfl⟩]
  rw [e]
  refine hasFlexibleOrderFrom_small (conn_of_hub (c := b) (by simp) ?_) (Or.inr hc) (h := a)
    (by simp) (by simp) nla ⟨b, by simp, ?_⟩ ⟨b, by simp, ?_⟩
  · simp [h1.symm, hab.symm, hbc]
  · simp [h1, h2, h3, h1.ne, hab.ne, hbc.ne']
  · simp [hab, hac, nadj h2, h1.ne, hab.ne, hbc.ne']

namespace Three

/-- `cutsb:P3`, the case `|A| = 1`. -/
theorem path_one (hglue : CutGlueStatement.{u}) (T : Three G W Y B x v a b c) (hab : G.Adj a b)
    (hbc : G.Adj b c) (hac : ¬ G.Adj a c)
    (h : (G.Adj x a ∧ ¬ G.Adj x b ∧ ¬ G.Adj x c) ∨ (¬ G.Adj x a ∧ G.Adj x b ∧ ¬ G.Adj x c)) :
    HasFlexibleOrderFrom G W x := by
  refine glue_flexible hglue T.setup T.hv T.comp T.out (by rw [T.cardY]; omega) T.hx ?_
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact order_path_four h1 hab hbc hac h2 h3 T.xb T.xc T.ac T.memY
  · exact order_star_four h2 hab hbc hac h1 h3 T.xa T.xc T.ac T.memY

/-- `cutsb:P3`, the case `|A| ≥ 2` and `|U| = 1`. -/
theorem path_append (happ : CutAppendStatement.{u}) (T : Three G W Y B x v a b c)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : ¬ G.Adj a c)
    (h : (G.Adj v a ∧ ¬ G.Adj v b ∧ ¬ G.Adj v c) ∨ (¬ G.Adj v a ∧ G.Adj v b ∧ ¬ G.Adj v c)) :
    HasFlexibleOrderFrom G W x := by
  have hvx : G.Adj v x := by
    by_contra h'
    have := T.contacts_v.2 h'
    tauto
  have hW : ∀ w, w ∈ insert v (Y.erase x) ↔ w = v ∨ w = a ∨ w = b ∨ w = c := fun w => by
    rw [Finset.mem_insert, Finset.mem_erase, T.memY]
    constructor
    · tauto
    · rintro (h | rfl | rfl | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨T.xa.symm, by simp⟩
      · exact Or.inr ⟨T.xb.symm, by simp⟩
      · exact Or.inr ⟨T.xc.symm, by simp⟩
  refine happ V G W x v Y T.setup T.elig T.deg T.cut T.comp T.hx hvx ?_
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact order_path_four h1 hab hbc hac h2 h3 (T.ne T.bB) (T.ne T.cB) T.ac hW
  · exact order_star_four h2 hab hbc hac h1 h3 (T.ne T.aB) (T.ne T.cB) T.ac hW

/-- `cutsb:P3`, the case `A = J`, where `vx` is an edge and `c ∈ U`. -/
theorem path_sweep (hglue : CutGlueStatement.{u}) (hsweep : SweepStatement.{u})
    (T : Three G W Y B x v a b c) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : ¬ G.Adj a c)
    (hvx : G.Adj v x) (h1 : G.Adj x a) (h3 : G.Adj x c) (k3 : G.Adj v c)
    (k : G.Adj v a ∨ G.Adj v b) : HasFlexibleOrderFrom G W x := by
  have hW : ∀ w, w ∈ insert v Y ↔ ∃ i, (![v, a, b, c, x] : Fin 5 → V) i = w := fun w => by
    rw [T.mem_insert_v]
    simp only [Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.exists_iff, or_false, eq_comm (b := w)]
    tauto
  obtain ⟨r, hr, hr'⟩ := exists_rank_of_fin (injective_of_card hW (by
    rw [Finset.card_insert_of_notMem T.comp.2.1, T.cardY])) hW
  have r0 : r v = 0 := hr' 0
  have r1 : r a = 1 := hr' 1
  have r2 : r b = 2 := hr' 2
  have r3 : r c = 3 := hr' 3
  have r4 : r x = 4 := hr' 4
  have hmem := T.mem_insert_v
  have mv : v ∈ insert v Y := (hmem v).2 (by simp)
  have mx : x ∈ insert v Y := (hmem x).2 (by simp)
  have ma : a ∈ insert v Y := (hmem a).2 (by simp)
  have mb : b ∈ insert v Y := (hmem b).2 (by simp)
  have mc : c ∈ insert v Y := (hmem c).2 (by simp)
  have hJ : ({a, b, c} : Finset V) ⊆ insert v Y := by
    intro w hw
    rw [hmem]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    tauto
  refine glue_double hglue T.setup T.hv T.comp T.out (by rw [T.cardY]; omega) T.hx
    ⟨r, hr, fun d hd => ?_, ?_⟩
  · rcases (T.memY d).1 hd with rfl | rfl | rfl | rfl <;> omega
  have hf : IsFlexible ((OGraph.induce G (insert v Y) r hr).sub {a, b, c} hJ) := by
    refine isFlexible_of_embedding (φ := (![a, b, c] : Fin 3 → V)) (D := pathThree)
      (injective_three T.ab T.ac T.bc) ?_ (fun i _ j _ => ?_) (fun i _ j _ => ?_)
      isFlexible_pathThree
    · ext w
      change w ∈ ({a, b, c} : Finset V) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, Finset.mem_univ _, rfl⟩
        · exact ⟨1, Finset.mem_univ _, rfl⟩
        · exact ⟨2, Finset.mem_univ _, rfl⟩
      · rintro ⟨i, -, rfl⟩
        fin_cases i <;> simp
    · have e : ∀ s t, s ∈ ({a, b, c} : Finset V) → t ∈ ({a, b, c} : Finset V) →
          (((OGraph.induce G (insert v Y) r hr).sub {a, b, c} hJ).graph.Adj s t ↔ G.Adj s t) :=
        fun s t hs ht => ⟨fun h => h.1.1, fun h => ⟨⟨h, hJ hs, hJ ht⟩, hs, ht⟩⟩
      rw [e _ _ (by fin_cases i <;> simp) (by fin_cases j <;> simp)]
      change _ ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      fin_cases i <;> fin_cases j <;> simp [hab, hbc, hac, hab.symm, hbc.symm, nadj hac]
    · change r _ < r _ ↔ (i.1 : ℤ) < (j.1 : ℤ)
      fin_cases i <;> fin_cases j <;> simp [r1, r2, r3]
  obtain ⟨𝔖, h𝔖, -⟩ := hsweep V (OGraph.induce G (insert v Y) r hr) v x c {a, b, c} hJ
    (fun w => by
      change w ∈ insert v Y ↔ _
      rw [hmem]; simp)
    (by simp [T.ne T.aB, T.ne T.bB, T.ne T.cB]) (by simp [T.xa, T.xb, T.xc]) (T.ne T.xB)
    (fun w hw => by
      change r v < r w ∧ r w < r x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> omega)
    (by simp) (fun w hw => by
      change r w ≤ r c
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> omega)
    ⟨hvx, mv, mx⟩ ⟨k3, mv, mc⟩ ⟨h3, mx, mc⟩
    (k.elim (fun h => ⟨a, by simp, T.ac, h, mv, ma⟩) fun h => ⟨b, by simp, T.bc, h, mv, mb⟩)
    ⟨a, by simp, T.ac, h1, mx, ma⟩
    (Or.inl hf)
  exact ⟨𝔖, h𝔖⟩

/-- `cutsb:P3`, the case `A = J` and `U = {a, c}`, where `vx` is not an edge. -/
theorem path_prefix (hpre : CutPrefixStatement.{u}) (T : Three G W Y B x v a b c)
    (hbc : G.Adj b c) (hvx : ¬ G.Adj v x) (h1 : G.Adj x a)
    (k1 : G.Adj v a) (k2 : ¬ G.Adj v b) (k3 : G.Adj v c) : HasFlexibleOrderFrom G W x := by
  obtain ⟨r, hr, hf, hxa, hB⟩ := hpre V G W x v a Y T.setup T.elig T.deg T.cut T.comp T.hx hvx
    ((T.memY a).2 (by simp)) T.xa.symm h1.symm k1.symm
  have e : W = insert x (insert a (W \ Y)) ∪ {c, b} := by
    ext w
    rw [← T.eqB, T.memW]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [← T.eqB] at hB
  have hvD : v ∈ insert x (insert a (W \ Y)) := by rw [← T.eqB]; simp [T.vB]
  have hav := hB v T.vB
  obtain ⟨p1, p2, p3, -⟩ := path_three k3 hbc.symm k2 (T.ne T.bB)
  have H : OrderTo G (insert x (insert a (W \ Y))) x v {c, b} := by
    refine ⟨r, hr, fun w hw => ?_, fun w hw q hq hwq => ?_, hf⟩
    · rw [← T.eqB] at hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact le_rfl
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hxa.le
      · exact (hxa.trans (hB w hw)).le
    · rw [← T.eqB] at hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact (hxa.trans hav).le
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hav.le
      by_cases hwv : w = v
      · rw [hwv]
      · obtain ⟨-, -, f1, f2⟩ := T.far w hw hwv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact absurd hwq.symm f2
        · exact absurd hwq.symm f1
  have hd : Disjoint (insert x (insert a (W \ Y))) {c, b} := by
    rw [← T.eqB, Finset.disjoint_right]
    simp [T.xb.symm, T.xc.symm, T.ab.symm, T.ac.symm, T.bB, T.cB]
  have := H.append hd (Finset.mem_insert_self _ _) hvD
    (hasFlexibleOrderFrom_small p1 (Or.inl p2) (by simp) (by simp) (T.ne T.bB) p3
      (path_three k3 hbc.symm k2 (T.ne T.bB)).2.2.2)
  rwa [← e] at this

/-- `cutsb:P3`, the case `A = {a, b}` and `a, c ∈ U`. -/
theorem path_ac (T : Three G W Y B x v a b c) (hbc : G.Adj b c) (h2 : G.Adj x b)
    (h3 : ¬ G.Adj x c) (k1 : G.Adj v a) (k3 : G.Adj v c) : HasFlexibleOrderFrom G W x := by
  obtain ⟨w, hw, hwv⟩ := T.exists_far
  have e1 := T.cardB
  have e2 := T.h7
  have h := order_insert_two T.setup.ih T.conn (by omega) (by omega) T.aB T.cB T.ac
    ⟨v, T.vB, k1.symm⟩ ⟨v, Finset.mem_insert_of_mem T.vB, k3.symm⟩
    ⟨w, hw, (T.far w hw hwv).2.2.2⟩
  refine append_pair (a := b) (b := x) h (fun u => ?_) ?_ ?_ h2.symm
    ⟨c, Finset.mem_insert_self _ _, hbc.symm, nadj h3⟩ (Finset.mem_insert_self _ _)
    (Or.inl ⟨hbc.symm, nadj h3⟩)
  · rw [T.memW, Finset.mem_insert, Finset.mem_insert]; tauto
  · simp [T.bB, T.bc, T.ab.symm]
  · simp [T.xB, T.xa, T.xc]

/-- `cutsb:P3`, the case `A = {a, b}` and `U = {b, c}`, where `vx` is not an edge: the cut vertex
`b` is used. -/
theorem path_edge (hedge : CutEdgeStatement.{u}) (T : Three G W Y B x v a b c)
    (hac : ¬ G.Adj a c) (hvx : ¬ G.Adj v x) (h1 : G.Adj x a)
    (h3 : ¬ G.Adj x c) (k1 : ¬ G.Adj v a) : HasFlexibleOrderFrom G W x := by
  have hbW : b ∈ W := (T.memW b).2 (by simp)
  have hcl : ∀ d ∈ ({x, a} : Finset V), ∀ w ∈ W, w ≠ b → G.Adj d w → w ∈ ({x, a} : Finset V) := by
    intro d hd w hw hwb hdw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
    rcases (T.memW w).1 hw with h | h | h | h | rfl
    · by_cases e : w = v
      · subst e
        rcases hd with rfl | rfl
        · exact absurd hdw.symm hvx
        · exact absurd hdw.symm k1
      · obtain ⟨f1, f2, -, -⟩ := T.far w h e
        rcases hd with rfl | rfl
        · exact absurd hdw f1
        · exact absurd hdw f2
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hwb
    · rcases hd with rfl | rfl
      · exact absurd hdw h3
      · exact absurd hdw hac
  have hvn : v ∉ ({x, a} : Finset V) := by simp [T.ne T.xB, T.ne T.aB]
  refine hedge V G W x b {x, a} T.setup T.h7 T.elig T.deg ⟨hbW, fun hcon => ?_⟩
    ⟨fun w hw => ?_, by simp [T.xb.symm, T.ab.symm], ?_, hcl⟩ (by simp) (Finset.card_pair T.xa)
  · have hcon' : Conn G (W.erase b) := conn_of_connected hcon (by ext w; simp [and_comm])
    exact hvn (hcon'.2 (· ∈ ({x, a} : Finset V))
      ⟨x, Finset.mem_erase.2 ⟨T.xb, T.elig.1⟩, by simp⟩
      (fun d _ hd w hw hdw => hcl d hd w (Finset.mem_of_mem_erase hw) (Finset.mem_erase.1 hw).1 hdw)
      v (Finset.mem_erase.2 ⟨T.ne T.bB, T.hv⟩))
  · rw [T.memW]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    tauto
  · exact conn_iff.1 ((conn_singleton a).insert (Finset.mem_singleton_self a) h1)

/-- `cutsb:P3`, the case `A = {a, b}` and `U = {b, c}`, where `vx` is an edge. -/
theorem path_bc (T : Three G W Y B x v a b c) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : ¬ G.Adj a c) (hvx : G.Adj v x) (k1 : ¬ G.Adj v a) (k2 : G.Adj v b) (k3 : G.Adj v c) :
    HasFlexibleOrderFrom G W x := by
  obtain ⟨w, hw, hwv⟩ := T.exists_far
  have e1 := T.cardB
  have e2 := T.h7
  obtain ⟨r, hr, hmin, hf⟩ := order_insert_two T.setup.ih T.conn (by omega) (by omega) T.cB T.xB
    T.xc.symm ⟨v, T.vB, k3.symm⟩ ⟨v, Finset.mem_insert_of_mem T.vB, hvx.symm⟩
    ⟨w, hw, (T.far w hw hwv).1⟩
  have hvD : v ∈ insert x (insert c B) := by simp [T.vB]
  have hcD : c ∈ insert x (insert c B) := by simp
  -- the last contact is `v` or `c`
  obtain ⟨i, hi, hiv, hic, hie⟩ : ∃ i ∈ insert x (insert c B), r v ≤ r i ∧ r c ≤ r i ∧
      G.Adj i b ∧ ¬ G.Adj i a := by
    rcases le_total (r v) (r c) with h | h
    · exact ⟨c, hcD, h, le_rfl, hbc.symm, nadj hac⟩
    · exact ⟨v, hvD, le_rfl, h, k2, k1⟩
  obtain ⟨r', hr', f1, f2, f3, f4⟩ := append_pair_ranked (W := W) (a := b) (b := a) hf (fun u => by
      rw [T.memW, Finset.mem_insert, Finset.mem_insert]; tauto)
    (by simp [T.bB, T.bc, T.xb.symm]) (by simp [T.aB, T.xa.symm, T.ac]) hab.symm ⟨i, hi, hie⟩ hi
    (Or.inl hie) (fun u hu hu' => by
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hmin i hi
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hic
      by_cases e : u = v
      · rw [e]; exact hiv
      · obtain ⟨-, g1, g2, -⟩ := T.far u hu e
        exact (hu'.elim (nadj g2) (nadj g1)).elim)
  have hxD : x ∈ insert x (insert c B) := Finset.mem_insert_self _ _
  refine ⟨r', hr', fun u hu => ?_, f4⟩
  by_cases h : u ∈ insert x (insert c B)
  · rw [f1 u h, f1 x hxD]; exact hmin u h
  · have : u = a ∨ u = b := by
      rw [T.memW] at hu
      simp only [Finset.mem_insert] at h
      tauto
    rcases this with rfl | rfl
    · exact ((f2 x hxD).trans f3).le
    · exact (f2 x hxD).le

/-- `cutsb:P3`, the case `A = U = {a, b}`: the cut vertex `b` is used. -/
theorem path_ab (hglue : CutGlueStatement.{u}) (T : Three G W Y B x v a b c)
    (hac : ¬ G.Adj a c) (h1 : G.Adj x a) (h3 : ¬ G.Adj x c) (k1 : G.Adj v a)
    (k3 : ¬ G.Adj v c) : HasFlexibleOrderFrom G W x := by
  obtain ⟨w, hw, hwv⟩ := T.exists_far
  have e1 := T.cardB
  have e2 := T.h7
  have hD := order_insert_two T.setup.ih T.conn (by omega) (by omega) T.aB T.xB T.xa.symm
    ⟨v, T.vB, k1.symm⟩ ⟨a, Finset.mem_insert_self _ _, h1⟩ ⟨w, hw, (T.far w hw hwv).1⟩
  have hxB' : x ∉ insert a B := by simp [T.xB, T.xa]
  refine glue_flexible hglue T.setup (c := b) ((T.memW b).2 (by simp)) (D := insert x (insert a B))
    ⟨fun u hu => ?_, by simp [T.xb.symm, T.ab.symm, T.bB],
      conn_iff.1 ((T.conn.insert T.vB k1.symm).insert (Finset.mem_insert_self _ _) h1),
      fun d hd u hu hub hdu => ?_⟩
    ⟨c, (T.memW c).2 (by simp), T.bc.symm, by simp [T.xc.symm, T.ac.symm, T.cB]⟩ ?_
    (Finset.mem_insert_self _ _) hD
  · rw [T.memW]
    simp only [Finset.mem_insert] at hu
    tauto
  · have hn : ¬ G.Adj d c := by
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact h3
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact hac
      by_cases e : d = v
      · subst e; exact k3
      · exact nadj (T.far d hd e).2.2.2
    simp only [Finset.mem_insert]
    rcases (T.memW u).1 hu with h | h | h | h | rfl
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h hub
    · exact absurd hdu hn
  · rw [Finset.card_insert_of_notMem hxB', Finset.card_insert_of_notMem T.aB]; omega

/-- **Proposition `cutsb:P3`** for `n ≥ 7`. -/
theorem path (hedge : CutEdgeStatement.{u}) (happ : CutAppendStatement.{u})
    (hpre : CutPrefixStatement.{u}) (hglue : CutGlueStatement.{u}) (hsweep : SweepStatement.{u})
    (T : Three G W Y B x v a b c) (hab : G.Adj a b)
    (hbc : G.Adj b c) (hac : ¬ G.Adj a c) : HasFlexibleOrderFrom G W x := by
  -- the set `U` has at least two elements
  by_cases hU : (G.Adj v a ∧ G.Adj v b) ∨ (G.Adj v a ∧ G.Adj v c) ∨ (G.Adj v b ∧ G.Adj v c)
  swap
  · have h := T.contacts_v.1
    by_cases k3 : G.Adj v c
    · exact T.flip.path_append happ hbc.symm hab.symm (nadj hac) (by tauto)
    · exact T.path_append happ hab hbc hac (by tauto)
  -- the case `A = {a, b}`
  have two : ∀ {a c : V}, Three G W Y B x v a b c → G.Adj a b → G.Adj b c → ¬ G.Adj a c →
      ((G.Adj v a ∧ G.Adj v b) ∨ (G.Adj v a ∧ G.Adj v c) ∨ (G.Adj v b ∧ G.Adj v c)) →
      G.Adj x a → G.Adj x b → ¬ G.Adj x c → HasFlexibleOrderFrom G W x := by
    intro a c T hab hbc hac hU h1 h2 h3
    by_cases k1 : G.Adj v a
    · by_cases k3 : G.Adj v c
      · exact T.path_ac hbc h2 h3 k1 k3
      · exact T.path_ab hglue hac h1 h3 k1 k3
    · by_cases hvx : G.Adj v x
      · exact T.path_bc hab hbc hac hvx k1 (by tauto) (by tauto)
      · exact T.path_edge hedge hac hvx h1 h3 k1
  -- the case `A = {a, c}`
  have ends : ∀ {a c : V}, Three G W Y B x v a b c → G.Adj a b → G.Adj b c → G.Adj x a →
      ¬ G.Adj x b → G.Adj v c → HasFlexibleOrderFrom G W x := by
    intro a c T hab hbc h1 h2 k3
    exact T.swap'.pairTest h1.symm k3.symm hbc.symm (Or.inl ⟨hab.symm, nadj h2⟩)
      ⟨b, by simp, hab.symm, nadj h2⟩
  -- the case `A = J`, where `vx` is not an edge and `a, b ∈ U`
  have full : ∀ {a c : V}, Three G W Y B x v a b c → G.Adj b c → ¬ G.Adj a c → ¬ G.Adj v x →
      G.Adj x a → G.Adj x c → G.Adj v a → G.Adj v b → HasFlexibleOrderFrom G W x := by
    intro a c T hbc hac hvx h1 h3 k1 k2
    exact T.pairTest h1.symm k2.symm hbc (Or.inr ⟨h3.symm, nadj hac⟩) ⟨v, by simp, k1, hvx⟩
  by_cases h1 : G.Adj x a <;> by_cases h2 : G.Adj x b <;> by_cases h3 : G.Adj x c
  · by_cases hvx : G.Adj v x
    · by_cases k3 : G.Adj v c
      · exact T.path_sweep hglue hsweep hab hbc hac hvx h1 h3 k3 (by tauto)
      · exact T.flip.path_sweep hglue hsweep hbc.symm hab.symm (nadj hac) hvx h3 h1 (by tauto)
          (by tauto)
    · by_cases k2 : G.Adj v b
      · by_cases k1 : G.Adj v a
        · exact full T hbc hac hvx h1 h3 k1 k2
        · exact full T.flip hab.symm (nadj hac) hvx h3 h1 (by tauto) k2
      · exact T.path_prefix hpre hbc hvx h1 (by tauto) k2 (by tauto)
  · exact two T hab hbc hac hU h1 h2 h3
  · by_cases k3 : G.Adj v c
    · exact ends T hab hbc h1 h2 k3
    · exact ends T.flip hbc.symm hab.symm h3 h2 (by tauto)
  · exact T.path_one hglue hab hbc hac (by tauto)
  · exact two T.flip hbc.symm hab.symm (nadj hac) (by tauto) h3 h2 h1
  · exact T.path_one hglue hab hbc hac (by tauto)
  · exact T.flip.path_one hglue hbc.symm hab.symm (nadj hac) (by tauto)
  · have := T.contacts_x.1; tauto

end Three

end Eppdc.SmallCut
