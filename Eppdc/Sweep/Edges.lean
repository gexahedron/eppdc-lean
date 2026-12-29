module

public import Eppdc.Sweep.Family

/-!
# Edges and terminal vertices of the family `Φ`

* `Setup.uses_*`: which first parts use a given edge at `x` or at `v`.
* `Setup.edge`: every edge lies on exactly two of the first parts and arms of `Σ`.
* `Setup.term`: exactly two of the words end at every vertex.
* `Setup.isRelaxedSystem`: `Φ` is a relaxed system in which only the path at `G` is free.
-/

@[expose] public section

namespace Eppdc.Sweep

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

theorem exTwo_inl {I C : Type*} {p : I ⊕ C → Prop} {i i' : I} (h : i ≠ i')
    (h1 : ∀ k, p (Sum.inl k) ↔ k = i ∨ k = i') (h2 : ∀ c, ¬ p (Sum.inr c)) : ExTwo p := by
  refine ⟨Sum.inl i, Sum.inl i', fun e => h (Sum.inl_injective e), ?_⟩
  rintro (k | k)
  · rw [h1]; simp
  · simp [h2]

theorem exTwo_inr {I C : Type*} {p : I ⊕ C → Prop} (h1 : ∀ i, ¬ p (Sum.inl i))
    (h : ExTwo fun c => p (Sum.inr c)) : ExTwo p :=
  h.of_map Sum.inr (fun _ h => h) (by
    rintro (i | c) h
    · exact absurd h (h1 i)
    · exact ⟨c, h, rfl⟩) fun _ _ _ _ e => Sum.inr_injective e

variable {V : Type u} {E : OGraph V} {v x j : V} {J N U : Finset V} {opt : Bool}

namespace Setup

section Uses

variable (S : Setup E v x j J N U opt) (c : Choice E N U) {y : V}
include S

/-! ### Edges of the first parts -/

theorem uses_J {a b : V} (ha : a ∈ J) (hb : b ∈ J) (i : Idx J N U j) :
    ¬ UsesEdge (first v x opt c i) a b := by
  have h1 := S.ne_v ha
  have h2 := S.ne_v hb
  have h3 := S.ne_x ha
  have h4 := S.ne_x hb
  rcases i with (_ | t) | (u | _ | _) | _ | _ | k
  · simp [first, h3, h4]
  · simp [first, h3, h4]
  · rcases h : c.ρ (Sum.inl u) with m | m <;> simp [first, Q, h, h1, h2]
  · rcases h : c.ρ (Sum.inr false) with m | m <;> simp [first, Q, h, h1, h2]
  · rcases h : c.ρ (Sum.inr true) with m | m <;> cases opt <;> simp [first, Q, h, h1, h2, h3, h4]
  · cases opt <;> simp [first, h1, h2, h3, h4]
  · simp [first]
  · simp [first]

theorem uses_x_chain (hy : y ∈ J) (a : Option {t // t ∈ N}) :
    UsesEdge (first v x opt c (.chain a : Idx J N U j)) x y ↔
      hd v (c.p a) = y ∨ ∃ t, a = some t ∧ t.1 = y := by
  have h4 := S.ne_x hy
  rcases a with _ | t
  · simp [first, h4, eq_comm]
  · simp [first, h4, eq_comm]

theorem uses_x_row (hy : y ∈ J) (b : {u // u ∈ U} ⊕ Bool) :
    UsesEdge (first v x opt c (.row b : Idx J N U j)) x y ↔
      opt = false ∧ b = Sum.inr true ∧ y = j := by
  have h2 := S.ne_v hy
  have h4 := S.ne_x hy
  have h5 := S.v_ne_x.symm
  have h6 := (S.ne_x S.j_mem).symm
  rcases b with u | _ | _
  · have h7 := (S.ne_x (S.U_sub u.2)).symm
    rcases h : c.ρ (Sum.inl u) with m | m <;> simp [first, Q, h, h2, h5, h7]
  · rcases h : c.ρ (Sum.inr false) with m | m <;> simp [first, Q, h, h2, h5, h6]
  · rcases h : c.ρ (Sum.inr true) with m | m <;> cases opt <;> simp [first, Q, h, h2, h4, h5, h6]

theorem uses_x_g (hy : y ∈ J) :
    UsesEdge (first v x opt c (.g : Idx J N U j)) x y ↔ opt = false ∧ y = j := by
  have h2 := S.ne_v hy
  have h4 := S.ne_x hy
  have h5 := S.v_ne_x.symm
  have h6 := (S.ne_x S.j_mem).symm
  cases opt <;> simp [first, h2, h4, h5, h6]

theorem uses_v_chain (hy : y ∈ J) (a : Option {t // t ∈ N}) :
    ¬ UsesEdge (first v x opt c (.chain a : Idx J N U j)) v y := by
  have h4 := S.ne_x hy
  have h5 := S.v_ne_x
  rcases a with _ | t <;> simp [first, h4, h5]

theorem uses_v_row (hy : y ∈ J) (b : {u // u ∈ U} ⊕ Bool) :
    UsesEdge (first v x opt c (.row b : Idx J N U j)) v y ↔
      (∃ u, b = Sum.inl u ∧ u.1 = y) ∨ (∃ u, c.ρ b = Sum.inl u ∧ u.1 = y) ∨
      (b = Sum.inr false ∧ y = j) ∨ (opt = false ∧ b = Sum.inr true ∧ y = j) := by
  have h2 := S.ne_v hy
  have h4 := S.ne_x hy
  have h5 := S.v_ne_x
  have h6 := (S.ne_v S.j_mem).symm
  rcases b with u | _ | _
  · rcases h : c.ρ (Sum.inl u) with m | m <;> simp [first, Q, h, h2, eq_comm]
  · rcases h : c.ρ (Sum.inr false) with m | m <;> simp [first, Q, h, h2, h6, eq_comm, or_comm]
  · rcases h : c.ρ (Sum.inr true) with m | m <;> cases opt <;>
      simp [first, Q, h, h2, h4, h5, h6, eq_comm, or_comm]

theorem uses_v_g (hy : y ∈ J) :
    UsesEdge (first v x opt c (.g : Idx J N U j)) v y ↔ opt = true ∧ y = j := by
  have h2 := S.ne_v hy
  have h4 := S.ne_x hy
  have h5 := S.v_ne_x
  have h6 := (S.ne_v S.j_mem).symm
  cases opt <;> simp [first, h2, h4, h5, h6]

theorem uses_vx_chain (a : Option {t // t ∈ N}) :
    UsesEdge (first v x opt c (.chain a : Idx J N U j)) v x ↔ c.p a = none := by
  have h5 := S.v_ne_x
  have h7 : hd v (c.p a) = v ↔ c.p a = none := by
    rcases c.p a with _ | t
    · simp
    · simpa using S.ne_v (S.N_sub t.2)
  rw [← h7]
  rcases a with _ | t
  · simp [first, h5, eq_comm]
  · have h8 := (S.ne_v (S.N_sub t.2)).symm
    simp [first, h5, h8, eq_comm]

theorem uses_vx_row (b : {u // u ∈ U} ⊕ Bool) :
    UsesEdge (first v x opt c (.row b : Idx J N U j)) v x ↔ opt = true ∧ b = Sum.inr true := by
  have h5 := S.v_ne_x
  have h6 := (S.ne_x S.j_mem).symm
  have h7 := (S.ne_v S.j_mem).symm
  have h8 : ∀ u : {u // u ∈ U}, x ≠ u.1 := fun u => (S.ne_x (S.U_sub u.2)).symm
  rcases b with u | _ | _
  · rcases h : c.ρ (Sum.inl u) with m | m <;> simp [first, Q, h, h5.symm, h8]
  · rcases h : c.ρ (Sum.inr false) with m | m <;> simp [first, Q, h, h5.symm, h6, h7, h8]
  · rcases h : c.ρ (Sum.inr true) with m | m <;> cases opt <;>
      simp [first, Q, h, h5, h5.symm, h6, h7, h8]

theorem uses_vx_g : UsesEdge (first v x opt c (.g : Idx J N U j)) v x ↔ opt = false := by
  have h5 := S.v_ne_x
  have h6 := (S.ne_x S.j_mem).symm
  have h7 := (S.ne_v S.j_mem).symm
  cases opt <;> simp [first, h5, h6, h7]

omit S in
theorem uses_xp {a b : V} : ¬ UsesEdge (first v x opt c (.xp : Idx J N U j)) a b := by simp [first]

omit S in
theorem uses_kept {a b : V} (k : Kept J N U j) :
    ¬ UsesEdge (first v x opt c (.kept k)) a b := by simp [first]

end Uses

section System

variable [DecidableEq V] (S : Setup E v x j J N U opt) (c : Choice E N U) (hJ : J ⊆ E.verts)
  {σ : Start V → List V} (hσ : IsSystem (E.sub J hJ) σ)
include S hσ

theorem arm (k : JIdx J N U j) : IsArm (E.sub J hJ) (jstart k) (σ (jstart k)) :=
  hσ.arm _ ((mem_starts_sub hJ).2 (S.jstart_mem k))

theorem arm_mem (k : JIdx J N U j) : ∀ y ∈ σ (jstart k), y ∈ J :=
  (S.arm hJ hσ k).mem_verts (S.jstart_mem k)

/-- **Edges.**  Every edge lies on exactly two of the first parts and the arms of `Σ`. -/
theorem edge (a b : V) (hab : E.graph.Adj a b) : ExTwo fun t : Idx J N U j ⊕ JIdx J N U j =>
    UsesEdge (Sum.elim (first v x opt c) (fun k => σ (jstart k)) t) a b := by
  have hcomm : ∀ a b, (ExTwo fun t : Idx J N U j ⊕ JIdx J N U j =>
      UsesEdge (Sum.elim (first v x opt c) (fun k => σ (jstart k)) t) a b) →
      ExTwo fun t : Idx J N U j ⊕ JIdx J N U j =>
        UsesEdge (Sum.elim (first v x opt c) (fun k => σ (jstart k)) t) b a :=
    fun a b h => h.congr fun t => usesEdge_comm
  have hno : ∀ {a b : V}, a ∉ J → ∀ k : JIdx J N U j, ¬ UsesEdge (σ (jstart k)) a b :=
    fun ha k h => ha (S.arm_mem hJ hσ k _ h.mem.1)
  have hvx : ExTwo fun t : Idx J N U j ⊕ JIdx J N U j =>
      UsesEdge (Sum.elim (first v x opt c) (fun k => σ (jstart k)) t) v x := by
    refine exTwo_inl (i := .chain (c.p.symm none))
      (i' := if opt then .row (Sum.inr true) else .g) (by cases opt <;> simp) (fun k => ?_)
      (hno S.v_notMem)
    simp only [Sum.elim_inl]
    rcases k with a | b | _ | _ | k
    · rw [S.uses_vx_chain]
      cases opt <;> simp [Equiv.eq_symm_apply]
    · rw [S.uses_vx_row]
      cases opt <;> simp
    · rw [S.uses_vx_g]
      cases opt <;> simp
    · cases opt <;> simp [uses_xp]
    · cases opt <;> simp [uses_kept]
  have hvy : ∀ y ∈ J, E.graph.Adj v y → ExTwo fun t : Idx J N U j ⊕ JIdx J N U j =>
      UsesEdge (Sum.elim (first v x opt c) (fun k => σ (jstart k)) t) v y := by
    intro y hy hvy
    by_cases hyj : y = j
    · subst hyj
      have h1 : ∀ u : {u // u ∈ U}, u.1 ≠ y := fun u => S.U_ne u.2
      refine exTwo_inl (i := .row (Sum.inr false))
        (i' := if opt then .g else .row (Sum.inr true)) (by cases opt <;> simp) (fun k => ?_)
        (hno S.v_notMem)
      simp only [Sum.elim_inl]
      rcases k with a | b | _ | _ | k
      · have := S.uses_v_chain c hy a
        cases opt <;> simp [this]
      · rw [S.uses_v_row c hy]
        cases opt <;> simp [h1]
      · rw [S.uses_v_g c hy]
        cases opt <;> simp
      · cases opt <;> simp [uses_xp]
      · cases opt <;> simp [uses_kept]
    · have hU : y ∈ U := (S.mem_U y).2 ⟨hy, hyj, hvy⟩
      have h1 : ∀ u : {u // u ∈ U}, u.1 = y ↔ u = ⟨y, hU⟩ := fun u =>
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      refine exTwo_inl (i := .row (Sum.inl ⟨y, hU⟩))
        (i' := .row (c.ρ.symm (Sum.inl ⟨y, hU⟩))) (fun e => ?_) (fun k => ?_) (hno S.v_notMem)
      · have e := (Equiv.eq_symm_apply _).1 (Idx.row.inj e)
        exact lt_irrefl _ (c.ρ_lt _ _ e)
      simp only [Sum.elim_inl]
      rcases k with a | b | _ | _ | k
      · simp [S.uses_v_chain c hy a]
      · rw [S.uses_v_row c hy]
        simp [hyj, h1, Equiv.eq_symm_apply]
      · rw [S.uses_v_g c hy]
        simp [hyj]
      · simp [uses_xp]
      · simp [uses_kept]
  have hxy : ∀ y ∈ J, E.graph.Adj x y → ExTwo fun t : Idx J N U j ⊕ JIdx J N U j =>
      UsesEdge (Sum.elim (first v x opt c) (fun k => σ (jstart k)) t) x y := by
    intro y hy hxy
    by_cases hyN : y ∈ N
    · have h0 := ((S.mem_N y).1 hyN).2.2
      have h1 : ∀ t : {t // t ∈ N}, t.1 = y ↔ t = ⟨y, hyN⟩ := fun u =>
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      have h2 : ¬ (opt = false ∧ y = j) := fun h => by
        rcases h0 with h0 | h0
        · rw [h.1] at h0; cases h0
        · exact h0 h.2
      have h3 : ∀ a : Option {t // t ∈ N}, hd v a = y ↔ a = some ⟨y, hyN⟩ := by
        rintro (_ | t)
        · simpa using (S.ne_v hy).symm
        · simpa using h1 t
      refine exTwo_inl (i := .chain (some ⟨y, hyN⟩)) (i' := .chain (c.p.symm (some ⟨y, hyN⟩)))
        (fun e => ?_) (fun k => ?_) (hno S.x_notMem)
      · have e := (Equiv.eq_symm_apply _).1 (Idx.chain.inj e)
        exact lt_irrefl _ (c.p_lt _ _ e)
      simp only [Sum.elim_inl]
      rcases k with a | b | _ | _ | k
      · rw [S.uses_x_chain c hy, h3]
        simp [h1, Equiv.eq_symm_apply, or_comm]
      · rw [S.uses_x_row c hy]
        simpa using fun h h' h'' => h2 ⟨h, h''⟩
      · rw [S.uses_x_g c hy]
        simpa using fun h h' => h2 ⟨h, h'⟩
      · simp [uses_xp]
      · simp [uses_kept]
    · have h0 : opt = false ∧ y = j := by
        by_contra h
        refine hyN ((S.mem_N y).2 ⟨hy, hxy, ?_⟩)
        cases opt
        · exact Or.inr fun e => h ⟨rfl, e⟩
        · exact Or.inl rfl
      have h1 : ∀ t : {t // t ∈ N}, t.1 ≠ y := fun t e => hyN (e ▸ t.2)
      have h3 : ∀ a : Option {t // t ∈ N}, hd v a ≠ y := by
        rintro (_ | t)
        · exact (S.ne_v hy).symm
        · exact h1 t
      refine exTwo_inl (i := .g) (i' := .row (Sum.inr true)) (by simp) (fun k => ?_)
        (hno S.x_notMem)
      simp only [Sum.elim_inl]
      rcases k with a | b | _ | _ | k
      · rw [S.uses_x_chain c hy]
        simp [h1, h3]
      · rw [S.uses_x_row c hy]
        simp [h0]
      · rw [S.uses_x_g c hy]
        simp [h0]
      · simp [uses_xp]
      · simp [uses_kept]
  obtain ⟨ha, hb⟩ := E.adj_mem hab
  rcases (S.verts a).1 ha with rfl | rfl | ha <;> rcases (S.verts b).1 hb with rfl | rfl | hb
  · exact absurd rfl hab.ne
  · exact hvx
  · exact hvy b hb hab
  · exact hcomm _ _ hvx
  · exact absurd rfl hab.ne
  · exact hxy b hb hab
  · exact hcomm _ _ (hvy a ha hab.symm)
  · exact hcomm _ _ (hxy a ha hab.symm)
  · refine exTwo_inr (S.uses_J c ha hb) ?_
    have h := hσ.edge_twice a b ((sub_adj hJ).2 ⟨hab, ha, hb⟩)
    rw [← exTwo_port_iff] at h
    exact h.of_map (S.jports hJ).symm
      (fun t ht => by
        change UsesEdge (σ (S.jports hJ _).1) a b
        rwa [Equiv.apply_symm_apply])
      (fun k hk => ⟨S.jports hJ k, hk, Equiv.symm_apply_apply _ _⟩)
      fun _ _ _ _ e => (S.jports hJ).symm.injective e

/-- **Terminal vertices.**  Exactly two words end at every vertex. -/
theorem term (z : V) (hz : z ∈ E.verts) : ExTwo fun t : Idx J N U j ⊕ JIdx J N U j =>
    (Sum.elim (first v x opt c) (fun k => σ (jstart k)) t).getLast? = some z ∧
      ∀ k, t ≠ Sum.inl (own c k) := by
  have l1 : (first v x opt c (.chain none : Idx J N U j)).getLast? = some x := by simp [first]
  have l2 : (first v x opt c (.xp : Idx J N U j)).getLast? = some x := by simp [first]
  have l3 : ∀ b, (first v x opt c
      (.row (c.ρ.symm (Sum.inr ((), b))) : Idx J N U j)).getLast? = some v := fun b => by
    simp only [first, Equiv.apply_symm_apply]
    rcases c.ρ.symm (Sum.inr ((), b)) with u | _ | _
    · simp [Q]
    · simp [Q]
    · cases opt <;> simp [Q]
  have n1 : ∀ k, (.chain none : Idx J N U j) ≠ own c k := by
    rintro (_ | _ | _ | _) h <;> cases h
  have n2 : ∀ k, (.xp : Idx J N U j) ≠ own c k := by
    rintro (_ | _ | _ | _) h <;> cases h
  have n3 : ∀ b k, (.row (c.ρ.symm (Sum.inr ((), b))) : Idx J N U j) ≠ own c k := by
    rintro b (_ | u | _ | _) h
    · cases h
    · have := c.ρ.symm.injective (Idx.row.inj h); cases this
    · cases h
    · cases h
  have hcont : ∀ k : JIdx J N U j, ∀ z, (σ (jstart k)).getLast? = some z → z ∈ J := fun k z h =>
    S.arm_mem hJ hσ k z (List.mem_of_getLast? h)
  rcases (S.verts z).1 hz with rfl | rfl | hz
  · refine exTwo_inl (i := .row (c.ρ.symm (Sum.inr ((), true))))
      (i' := .row (c.ρ.symm (Sum.inr ((), false)))) (by simp) (fun i => ⟨?_, ?_⟩)
      fun k h => S.v_notMem (hcont k _ h.1)
    · rintro ⟨h1, h2⟩
      rcases own_cases c i with ⟨k, rfl⟩ | rfl | rfl | ⟨b, rfl⟩
      · exact absurd rfl (h2 k)
      · exact absurd (Option.some.inj (l1.symm.trans h1)).symm S.v_ne_x
      · exact absurd (Option.some.inj (l2.symm.trans h1)).symm S.v_ne_x
      · cases b
        · exact Or.inr rfl
        · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨l3 _, fun k e => n3 _ k (Sum.inl_injective e)⟩
      · exact ⟨l3 _, fun k e => n3 _ k (Sum.inl_injective e)⟩
  · refine exTwo_inl (i := .chain none) (i' := .xp) (by simp) (fun i => ⟨?_, ?_⟩)
      fun k h => S.x_notMem (hcont k _ h.1)
    · rintro ⟨h1, h2⟩
      rcases own_cases c i with ⟨k, rfl⟩ | rfl | rfl | ⟨b, rfl⟩
      · exact absurd rfl (h2 k)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (Option.some.inj ((l3 b).symm.trans h1)) S.v_ne_x
    · rintro (rfl | rfl)
      · exact ⟨l1, fun k e => n1 k (Sum.inl_injective e)⟩
      · exact ⟨l2, fun k e => n2 k (Sum.inl_injective e)⟩
  · refine exTwo_inr (fun i h => ?_) ?_
    · obtain ⟨h1, h2⟩ := h
      rcases own_cases c i with ⟨k, rfl⟩ | rfl | rfl | ⟨b, rfl⟩
      · exact absurd rfl (h2 k)
      · exact S.ne_x hz (Option.some.inj (h1.symm.trans l1))
      · exact S.ne_x hz (Option.some.inj (h1.symm.trans l2))
      · exact S.ne_v hz (Option.some.inj (h1.symm.trans (l3 b)))
    · have h := hσ.term_twice z hz
      rw [← exTwo_port_iff] at h
      exact h.of_map (S.jports hJ).symm
        (fun t ht => ⟨by
          change (σ (S.jports hJ _).1).getLast? = _
          rwa [Equiv.apply_symm_apply], by simp⟩)
        (fun k hk => ⟨S.jports hJ k, hk.1, Equiv.symm_apply_apply _ _⟩)
        fun _ _ _ _ e => (S.jports hJ).symm.injective e

/-- **The construction of Lemma `cuts:sweep`.**  The words `Φ` form a relaxed system on `v, J, x`
in which only the path at `G` is free. -/
theorem isRelAssembly : IsRelAssembly E {(v, false)} (S.ports c) (first v x opt c)
    (fun k => σ (jstart k)) (own c) (word v x opt c σ) where
  own_inj := own_injective c
  first_path := S.first_path c
  first_sign := S.first_sign c
  join k := ⟨_, first_last c k, isPathFrom_of_isArm (S.arm hJ hσ k).of_sub⟩
  disj k y hy := (S.cont_ok c k (S.arm_mem hJ hσ k y (List.mem_of_mem_tail hy))
    ((S.arm hJ hσ k).sign y hy)).1
  sign k hk y hy := (S.cont_ok c k (S.arm_mem hJ hσ k y (List.mem_of_mem_tail hy))
    ((S.arm hJ hσ k).sign y hy)).2 hk
  edge := S.edge c hJ hσ
  term := S.term c hJ hσ
  eq_cont k := by
    have h := (S.arm hJ hσ k).eq_cons
    rcases k with t | u | _ | k
    · simpa [word, first, own, jstart] using h
    · simpa [word, first, own, jstart] using h
    · cases opt <;> simpa [word, first, own, jstart] using h
    · simpa [word, first, own, jstart] using h
  eq_first i hi := by
    rcases own_cases c i with ⟨k, rfl⟩ | rfl | rfl | ⟨b, rfl⟩
    · exact absurd rfl (hi k)
    · rfl
    · rfl
    · simp [word, first]

theorem isRelaxedSystem :
    IsRelaxedSystem E {(v, false)} (family (S.ports c) (word v x opt c σ)) :=
  (S.isRelAssembly c hJ hσ).isRelaxedSystem

end System

end Setup

end Eppdc.Sweep
