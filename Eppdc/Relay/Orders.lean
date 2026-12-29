module

public import Eppdc.Relay.Singleton
public import Eppdc.CutsStatements
public import Eppdc.TwoConn.HTwo
public import Eppdc.Double.Transport

/-!
# Relays and strongly double orders without a given order

* `HasRelay`, `HasDbl`, `HasOne`, `HasTwo`: some order of `K` is relayed, respectively some order of
  `Q` with greatest vertex `x` is strongly double after `v`, without marks or with one or two marks.
* The lemmas `cuts:compose`, `cuts:stack`, `cuts:twomarks` and `cuts:singleton` in this form.
* `HasDbl.glue`: Lemma `cuts:glue` (iii) for a strongly double order with greatest vertex `x`.
-/

@[expose] public section

namespace Eppdc.Relay

open Eppdc SimpleGraph PerfMatching Joining Branch TwoConn

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {v x j : V} {K K₁ K₂ Q P W Y : Finset V}

/-- Some order of `K` is relayed with respect to `v` and `x`. -/
def HasRelay (G : SimpleGraph V) (v x : V) (K : Finset V) : Prop :=
  ∃ r : V → ℤ, Set.InjOn r K ∧ Relayed G r v x K

/-- There is a strongly double order `v, Q` with greatest vertex `x`. -/
def HasDbl (G : SimpleGraph V) (v x : V) (Q : Finset V) : Prop :=
  ∃ r : V → ℤ, Set.InjOn r Q ∧ (∀ u ∈ Q, r u ≤ r x) ∧ Dbl G r v Q

/-- There is a strongly double order `v, Q` with greatest vertex `x` and one mark at `x`. -/
def HasOne (G : SimpleGraph V) (v x : V) (Q : Finset V) : Prop :=
  ∃ r : V → ℤ, Set.InjOn r Q ∧ (∀ u ∈ Q, r u ≤ r x) ∧ DblOne G r v x Q

/-- There is a strongly double order `v, Q` with greatest vertex `x` and two marks at `x`. -/
def HasTwo (G : SimpleGraph V) (v x : V) (Q : Finset V) : Prop :=
  ∃ r : V → ℤ, Set.InjOn r Q ∧ (∀ u ∈ Q, r u ≤ r x) ∧ DblTwo G r v x Q

theorem HasOne.dbl (h : HasOne G v x Q) : HasDbl G v x Q :=
  let ⟨r, h1, h2, h3⟩ := h; ⟨r, h1, h2, h3.dbl⟩

theorem HasTwo.one (h : HasTwo G v x Q) : HasOne G v x Q :=
  let ⟨r, h1, h2, h3⟩ := h; ⟨r, h1, h2, h3.one⟩

/-- Two orders are put one after the other. -/
theorem exists_rank_union {A B : Finset V} {r₁ r₂ : V → ℤ} (h1 : Set.InjOn r₁ A) (h2 : Set.InjOn r₂ B)
    (hd : ∀ u ∈ A, u ∉ B) : ∃ r : V → ℤ, Set.InjOn r (A ∪ B : Finset V) ∧
      (∀ a ∈ A, ∀ b ∈ A, r₁ a < r₁ b ↔ r a < r b) ∧ (∀ a ∈ B, ∀ b ∈ B, r₂ a < r₂ b ↔ r a < r b) ∧
      ∀ a ∈ A, ∀ b ∈ B, r a < r b := by
  have bound : ∀ (r : V → ℤ) (D : Finset V), ∃ m : ℤ, ∀ u ∈ D, |r u| ≤ m := fun r D =>
    ⟨∑ u ∈ D, |r u|, fun u hu =>
      Finset.single_le_sum (f := fun u => |r u|) (fun u _ => abs_nonneg _) hu⟩
  obtain ⟨m, hm⟩ := bound r₁ A
  obtain ⟨n, hn⟩ := bound r₂ B
  obtain ⟨r, e1, e2⟩ : ∃ r : V → ℤ, (∀ u ∈ A, r u = r₁ u) ∧ ∀ u ∈ B, r u = r₂ u + (m + n + 1) :=
    ⟨fun u => if u ∈ A then r₁ u else r₂ u + (m + n + 1), fun u hu => ite_eq_left hu,
      fun u hu => ite_eq_right fun h => hd u h hu⟩
  have hlt : ∀ a ∈ A, ∀ b ∈ B, r a < r b := fun a ha b hb => by
    rw [e1 a ha, e2 b hb]
    have h3 := (abs_le.1 (hm a ha)).2
    have h4 := (abs_le.1 (hn b hb)).1
    omega
  refine ⟨r, fun a ha b hb e => ?_, fun a ha b hb => by rw [e1 a ha, e1 b hb],
    fun a ha b hb => by rw [e2 a ha, e2 b hb]; omega, hlt⟩
  rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with ha | ha <;>
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hb) with hb | hb
  · exact h1 ha hb (by rw [← e1 a ha, ← e1 b hb, e])
  · exact absurd e (hlt a ha b hb).ne
  · exact absurd e (hlt b hb a ha).ne'
  · refine h2 ha hb ?_
    rw [e2 a ha, e2 b hb] at e; omega

/-- **Lemma `cuts:compose`** for some orders. -/
theorem HasRelay.union (h₁ : HasRelay G v x K₁) (h₂ : HasRelay G v x K₂) (hd : ∀ u ∈ K₁, u ∉ K₂)
    (hno : ∀ a ∈ K₁, ∀ b ∈ K₂, ¬ G.Adj a b) (hv : v ∉ K₁ ∪ K₂) (hx : x ∉ insert v (K₁ ∪ K₂)) :
    HasRelay G v x (K₁ ∪ K₂) := by
  obtain ⟨r₁, i₁, h₁⟩ := h₁
  obtain ⟨r₂, i₂, h₂⟩ := h₂
  obtain ⟨r, hr, e1, e2, hlt⟩ := exists_rank_union i₁ i₂ hd
  exact ⟨r, hr, (h₁.congr e1).union (h₂.congr e2) hlt hno hv hx⟩

/-- **Lemma `cuts:stack`** for some orders. -/
theorem HasOne.stack (h : HasOne G v x Q) (hxQ : x ∈ Q) (hK : HasRelay G v x K) (hd : ∀ u ∈ K, u ∉ Q)
    (hno : ∀ a ∈ K, ∀ b ∈ Q, G.Adj a b → b = x) (hvK : v ∉ K) (hvQ : v ∉ Q) :
    HasOne G v x (K ∪ Q) := by
  obtain ⟨r₁, i₁, h₁⟩ := hK
  obtain ⟨r₂, i₂, m₂, h₂⟩ := h
  obtain ⟨r, hr, e1, e2, hlt⟩ := exists_rank_union i₁ i₂ hd
  refine ⟨r, hr, fun u hu => ?_, DblOne.stack (TwoFlex.congr h₂ fun a ha b hb => (e2 a ha b hb).1) hxQ
    (h₁.congr e1) hlt hno hvK hvQ⟩
  rcases Finset.mem_union.1 hu with hu | hu
  · exact (hlt u hu x hxQ).le
  · exact not_lt.1 fun h3 => absurd (m₂ u hu) (not_le.2 ((e2 x hxQ u hu).2 h3))

/-- **Lemma `cuts:twomarks`** for some orders. -/
theorem HasTwo.insert_edge (h : HasTwo G v x Q) {a b : V} (hxQ : x ∈ Q) (hvQ : v ∉ Q) (haQ : a ∉ Q)
    (hbQ : b ∉ Q) (hab : G.Adj a b) (hva : G.Adj v a) (hvb : G.Adj v b) (hxa : G.Adj x a)
    (hxb : G.Adj x b) (hno : ∀ y ∈ Q, y ≠ x → ¬ G.Adj y a ∧ ¬ G.Adj y b) :
    HasTwo G v x (insert a (insert b Q)) := by
  obtain ⟨r, hr, m, h⟩ := h
  obtain ⟨r₁, i₁, e₁, l₁⟩ := exists_rank_first hr hbQ
  have haQ' : a ∉ insert b Q := by rw [Finset.mem_insert]; exact fun h => h.elim hab.ne haQ
  obtain ⟨r₂, i₂, e₂, l₂⟩ := exists_rank_first i₁ haQ'
  have e : ∀ u ∈ Q, r₂ u = r u := fun u hu => by rw [e₂ u (Finset.mem_insert_of_mem hu), e₁ u hu]
  have hb : ∀ u ∈ Q, r₂ b < r₂ u := fun u hu => by
    rw [e₂ b (Finset.mem_insert_self _ _), e₂ u (Finset.mem_insert_of_mem hu)]; exact l₁ u hu
  have hab' := l₂ b (Finset.mem_insert_self _ _)
  refine ⟨r₂, i₂, fun u hu => ?_, DblTwo.insert_edge (TwoFlex.congr h fun c hc d hd h3 => by
    rwa [e c hc, e d hd]) hxQ hvQ haQ hbQ hab hva hvb hxa hxb hno hab' hb⟩
  rcases Finset.mem_insert.1 hu with e' | hu
  · rw [e']; exact (hab'.trans (hb x hxQ)).le
  rcases Finset.mem_insert.1 hu with e' | hu
  · rw [e']; exact (hb x hxQ).le
  · rw [e u hu, e x hxQ]; exact m u hu

/-- **Lemma `cuts:singleton`** for some orders. -/
theorem HasRelay.dbl_top (h : HasRelay G v x K) (hvj : G.Adj v j) (hvx : G.Adj v x) (hjx : G.Adj j x)
    (hvK : v ∉ K) (hjK : j ∉ K) (hxK : x ∉ K) (hno : ∀ y ∈ K, ¬ G.Adj j y) :
    HasDbl G v x (insert j (insert x K)) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r₁, i₁, e₁, l₁⟩ := exists_rank_insert hr hjK
  have hx' : x ∉ insert j K := by rw [Finset.mem_insert]; exact fun h => h.elim hjx.ne' hxK
  obtain ⟨r₂, i₂, e₂, l₂⟩ := exists_rank_insert i₁ hx'
  have e : ∀ u ∈ K, r₂ u = r u := fun u hu => by rw [e₂ u (Finset.mem_insert_of_mem hu), e₁ u hu]
  rw [Finset.insert_comm] at i₂
  refine ⟨r₂, i₂, fun u hu => ?_, (h.congr fun a ha b hb => by rw [e a ha, e b hb]).dbl_top hvj hvx hjx
    hvK hjK hxK hno (fun y hy => ?_) (l₂ j (Finset.mem_insert_self _ _))⟩
  · rcases Finset.mem_insert.1 hu with e' | hu
    · rw [e']; exact (l₂ j (Finset.mem_insert_self _ _)).le
    rcases Finset.mem_insert.1 hu with e' | hu
    · rw [e']
    · exact (l₂ u (Finset.mem_insert_of_mem hu)).le
  · rw [e₂ y (Finset.mem_insert_of_mem hy), e₂ j (Finset.mem_insert_self _ _)]; exact l₁ y hy

/-- **Lemma `cuts:glue` (iii)**, after reversal: if `v, Y` has a strongly double order with greatest
vertex `x`, then the graph on `W` has a flexible order with smallest vertex `x`. -/
theorem HasDbl.glue (hglue : CutGlueStatement.{u}) (hS : CutSetup G W) (hvW : v ∈ W)
    (hY : IsComponentAt G W v Y) (hne : ∃ w ∈ W, w ≠ v ∧ w ∉ Y) (h2 : 2 ≤ Y.card) (hx : x ∈ Y)
    (h : HasDbl G v x Y) : HasFlexibleOrderFrom G W x := by
  obtain ⟨r, hr, m, h⟩ := h
  obtain ⟨r₁, i₁, e₁, l₁⟩ := exists_rank_first hr hY.2.1
  have h' : Dbl G r₁ v Y := TwoFlex.congr h fun a ha b hb h3 => by rwa [e₁ a ha, e₁ b hb]
  obtain ⟨r₂, i₂, hf, hlt, he⟩ := (hglue V G W v Y hS hvW hY hne h2).2.2 r₁ i₁
    (h'.exists_strongDouble l₁)
  refine hasFlexibleOrderFrom_of_greatest (hr := i₂) (fun u hu => ?_) hf
  by_cases huY : u ∈ Y
  · refine not_lt.1 fun h3 => absurd (m u huY) (not_le.2 ?_)
    rw [← e₁ u huY, ← e₁ x hx]
    exact (he x hx u huY).1 h3
  · exact (hlt u hu huY x hx).le

/-! ### Relayed pieces and pieces below `x` -/

/-- A graph with one vertex is flexible. -/
theorem isFlexible_single {r : V → ℤ} {hr : Set.InjOn r ({j} : Finset V)} :
    IsFlexible (OGraph.induce G {j} r hr) := by
  have hs : ∀ s : (OGraph.induce G {j} r hr).Port, s.1.1 = j := fun s => Finset.mem_singleton.1 s.2
  refine fun M => ⟨fun s => [s.1], ⟨fun s hs => ⟨rfl, List.isChain_singleton _, List.nodup_singleton _,
    fun u hu => absurd hu List.not_mem_nil⟩, fun a b hab => ?_, fun y hy => ?_⟩, fun a b => ?_⟩
  · have h1 := Finset.mem_singleton.1 hab.2.1
    have h2 := Finset.mem_singleton.1 hab.2.2
    exact absurd (h1.trans h2.symm) hab.1.ne
  · obtain rfl := Finset.mem_singleton.1 hy
    rw [Finset.filter_true_of_mem fun s hs => by
      have := Finset.mem_singleton.1 (Finset.mem_product.1 hs).1
      rw [this]; rfl]
    exact Finset.card_product _ _
  · exact Relation.ReflTransGen.single (Or.inl (by change [a.1.1].getLast? = [b.1.1].getLast?; rw [hs a, hs b]))

theorem hasRelay_single (hvj : G.Adj v j) (hxj : G.Adj x j) (hvx : v ≠ x) : HasRelay G v x {j} := by
  have hr : Set.InjOn (fun _ => 0 : V → ℤ) ({j} : Finset V) := by
    intro a ha b hb _
    rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
  exact ⟨_, hr, relayed_a hr (by simpa using hvj.ne) (by simp [hvx.symm, hxj.ne])
    ⟨j, by simp, hxj⟩ ⟨j, by simp, hvj⟩ isFlexible_single⟩

/-- `cuts:single` (a) for some order. -/
theorem hasRelay_of_flexible {r : V → ℤ} {hr : Set.InjOn r P} (h : IsFlexible (OGraph.induce G P r hr))
    (hv : v ∉ P) (hx : x ∉ insert v P) (hc : ∃ y ∈ P, G.Adj v y) (hc' : ∃ y ∈ P, G.Adj x y) :
    HasRelay G v x P := ⟨r, hr, relayed_a hr hv hx hc' hc h⟩

/-- `cuts:single` (b) for some order. -/
theorem hasRelay_of_from (h : HasFlexibleOrderFrom G (insert v P) v) (hv : v ∉ P)
    (hx : x ∉ insert v P) (hc : ∃ y ∈ P, G.Adj x y) : HasRelay G v x P := by
  obtain ⟨r, hr, h1, h⟩ := h
  have hr' : Set.InjOn r P := hr.mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
  exact ⟨r, hr', relayed_b hv hx hc (fun u hu => lt_of_le_of_ne (h1 u (Finset.mem_insert_of_mem hu))
    fun e => hv (hr (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hu) e ▸ hu)) h⟩

/-- The vertices of `P` form the square, the diamond or the paw of `lem:four`, in the order `r`. -/
def FourPattern (G : SimpleGraph V) (r : V → ℤ) (P : Finset V) : Prop :=
  ∃ (H : SimpleGraph (Fin 4)) (e : Fin 4 → V), (H = squareFour ∨ H = pawFour ∨ H = diamondFour) ∧
    (∀ a b, a < b → r (e a) < r (e b)) ∧ (∀ y, y ∈ P ↔ ∃ a, e a = y) ∧
    ∀ a b, (G.Adj (e a) (e b) ↔ H.Adj a b)

/-- **Lemma `cuts:sweep`**, used for a piece `P` to which `x` is complete. -/
theorem hasOne_of_sweep (hsweep : SweepStatement.{u}) {r : V → ℤ} {hr : Set.InjOn r P} {j : V}
    (hj : j ∈ P) (hmax : ∀ y ∈ P, r y ≤ r j) (hvP : v ∉ P) (hxP : x ∉ P) (hvx : G.Adj v x)
    (hvj : G.Adj v j) (hc : ∃ y ∈ P, y ≠ j ∧ G.Adj v y) (hxall : ∀ y ∈ P, G.Adj x y)
    (h : IsFlexible (OGraph.induce G P r hr) ∨ (FourPattern G r P ∧ ∀ y ∈ P, G.Adj v y)) :
    HasOne G v x (insert x P) := by
  obtain ⟨r₁, i₁, e₁, l₁⟩ := exists_rank_insert hr hxP
  have hv' : v ∉ insert x P := by rw [Finset.mem_insert]; exact fun h => h.elim hvx.ne hvP
  obtain ⟨r₂, i₂, e₂, l₂⟩ := exists_rank_first i₁ hv'
  have e : ∀ u ∈ P, r₂ u = r u := fun u hu => by rw [e₂ u (Finset.mem_insert_of_mem hu), e₁ u hu]
  have hxm : x ∈ insert v (insert x P) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hPm : ∀ {u}, u ∈ P → u ∈ insert v (insert x P) := fun h =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hvm : v ∈ insert v (insert x P) := Finset.mem_insert_self _ _
  have lx : ∀ u ∈ P, r₂ u < r₂ x := fun u hu => by
    rw [e₂ u (Finset.mem_insert_of_mem hu), e₂ x (Finset.mem_insert_self _ _)]; exact l₁ u hu
  have hP : P ⊆ (OGraph.induce G (insert v (insert x P)) r₂ i₂).verts := fun u hu => hPm hu
  obtain ⟨y, hy, hyj, hvy⟩ := hc
  obtain ⟨𝔖, h𝔖, hm⟩ := hsweep V (OGraph.induce G (insert v (insert x P)) r₂ i₂) v x j P hP
    (fun y => by change y ∈ insert v (insert x P) ↔ _; simp only [Finset.mem_insert]) hvP hxP hvx.ne
    (fun y hy => ⟨l₂ y (Finset.mem_insert_of_mem hy), lx y hy⟩) hj
    (fun y hy => by change r₂ y ≤ r₂ j; rw [e y hy, e j hj]; exact hmax y hy)
    ⟨hvx, hvm, hxm⟩ ⟨hvj, hvm, hPm hj⟩ ⟨hxall j hj, hxm, hPm hj⟩ ⟨y, hy, hyj, hvy, hvm, hPm hy⟩
    ⟨y, hy, hyj, hxall y hy, hxm, hPm hy⟩ (h.imp (fun h => isFlexible_sub_of_agree h e rfl _) (by
      rintro ⟨⟨H, f, h1, h2, h3, h4⟩, h5⟩
      have hf : ∀ a, f a ∈ P := fun a => (h3 _).2 ⟨a, rfl⟩
      refine ⟨⟨H, f, h1, fun a b hab => ?_, h3, fun a b => ?_⟩, fun y hy =>
        ⟨⟨h5 y hy, hvm, hPm hy⟩, hxall y hy, hxm, hPm hy⟩⟩
      · change r₂ (f a) < r₂ (f b)
        rw [e _ (hf a), e _ (hf b)]; exact h2 a b hab
      · exact (and_iff_left ⟨hPm (hf a), hPm (hf b)⟩).trans (h4 a b)))
  refine ⟨r₂, i₂.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)), fun u hu => ?_,
    twoFlex_of_strongDouble hv' h𝔖 fun σ hσ => ?_⟩
  · rcases Finset.mem_insert.1 hu with e' | hu
    · rw [e']
    · exact (lx u hu).le
  · exact List.mem_of_mem_take (i := 2) (by rw [hm σ hσ]; simp)

/-- **Proposition `prop:dense` (iii)** for a complete graph `K` with two contacts of `v`, one of them
the prescribed greatest vertex `z`. -/
theorem dense_dbl (hdense : DenseThreeStatement.{u}) {z : V} (hv : v ∉ K) (h3 : 3 ≤ K.card)
    (hK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) (hz : z ∈ K) (hvz : G.Adj v z)
    (hc : ∃ a ∈ K, a ≠ z ∧ G.Adj v a) :
    HasDbl G v z K ∧ (((∀ a ∈ K, G.Adj v a) ∨ K.card = 4) → HasOne G v z K) ∧
      ((K.card = 3 ∧ ∀ a ∈ K, G.Adj v a) → HasTwo G v z K) := by
  obtain ⟨rk, hrk, 𝔖, -, h2, h𝔖, m1, m2⟩ := hdense V G K v z hv h3 hK hz hvz hc
  have hr := hrk.mono (Finset.coe_subset.2 (Finset.subset_insert v K))
  refine ⟨⟨rk, hr, h2, (twoFlex_of_strongDouble (mark := fun _ => True) hv h𝔖
    fun _ _ => trivial).mono fun _ h => h.1⟩, fun h => ⟨rk, hr, h2, twoFlex_of_strongDouble hv h𝔖
      (m1 h)⟩, fun h => ⟨rk, hr, h2, twoFlex_of_strongDouble hv h𝔖 fun σ hσ b => ?_⟩⟩
  cases b
  · exact (m2 h σ hσ).2
  · exact (m2 h σ hσ).1

/-- `cuts:single` (d) for some order. -/
theorem HasDbl.relay {z : V} (h : HasDbl G v z P) (hv : v ∉ P) (hx : x ∉ insert v P)
    (hc : ∃ y ∈ P, G.Adj x y) : HasRelay G v x P :=
  let ⟨r, hr, _, h⟩ := h; ⟨r, hr, relayed_d hr hv hx hc h⟩

/-- `cuts:single` (c) for some order. -/
theorem hasRelay_triangle (htl : TriangleLeafStatement) {a b c : V} (hca : G.Adj c a) (hcb : G.Adj c b)
    (hab : G.Adj a b) (hvc : G.Adj v c) (hva : ¬ G.Adj v a) (hvb : ¬ G.Adj v b) (nva : v ≠ a)
    (nvb : v ≠ b) (hx : x ∉ insert v ({c, a, b} : Finset V))
    (hc : ∃ y ∈ ({c, a, b} : Finset V), G.Adj x y) : HasRelay G v x {c, a, b} := by
  obtain ⟨r, h1, h2, h3⟩ : ∃ r : V → ℤ, r c = 0 ∧ r a = 1 ∧ r b = 2 :=
    ⟨fun y => if y = c then 0 else if y = a then 1 else 2, by simp, by simp [hca.ne'],
      by simp [hcb.ne', hab.ne']⟩
  refine ⟨r, ?_, relayed_c htl hca hcb hab (by omega) (by omega) hvc hva hvb nva nvb hx hc⟩
  intro y hy z hz e
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hz
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> first | rfl | omega

end Eppdc.Relay
