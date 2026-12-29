module

public import Eppdc.Relay.Linked
public import Eppdc.Relay.Words
public import Eppdc.DenseStatements

/-!
# Two-fold families and relays

The definitions of Section `s:stack`, for a graph `G`, a vertex set, and an integer rank `r` of which
only the order on this set matters.  The vertex `v` is regarded as smaller than all vertices of the
set, and in a relay `x` is regarded as greater.

* `IsTwo G r v Q σ`: a two-fold family on `v, Q`, in which the paths at `F = (v, true)` and
  `G = (v, false)` may be trivial.  With nontrivial paths at `F` and `G` this is a double system
  (Definition `cuts:def-double`); see `strongDouble_of_twoFlex`, `twoFlex_of_strongDouble`.
* `TwoFlex G r v Q mark`: the two-fold families with the property `mark` close every perfect matching.
* `IsRelay G r v x K t Λ`: a relay (Definition `cuts:def-relay`).  The ports `α`, `β`, `φ` are
  `(v, true)`, `(v, false)`, `(x, false)`, and `τ = (t, true)`, where `t` is the greatest contact of
  `x` in `K`.
* `Relayed G r v x K`: `K` is relayed.
-/

@[expose] public section

namespace Eppdc.Relay

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

variable {V : Type u} [DecidableEq V]

/-! ### Families on a finite set of starts -/

/-- The family `σ` on the set `S` of starts closes the perfect matching `M` of `S`. -/
def Clo (S : Finset (Start V)) (σ : Start V → List V) (M : PerfMatching S) : Prop :=
  FamCloses (fun s : S => (σ s.1).getLast?) M

theorem paired_of_sum {S : Finset (Start V)} {σ : Start V → List V} {Y : Finset V}
    (h1 : ∀ s ∈ S, ∃ y, (σ s).getLast? = some y)
    (h2 : ∀ y, ∑ s ∈ S, lc (σ s) y = if y ∈ Y then 2 else 0) :
    Paired fun s : S => (σ s.1).getLast? := by
  rw [paired_iff_card]
  intro u
  have h3 : (Finset.univ.filter fun s : S => (σ s.1).getLast? = u).card =
      ∑ s ∈ S, if (σ s).getLast? = u then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_coe_sort S fun s => if (σ s).getLast? = u then 1 else 0]
  rw [h3]
  cases u with
  | none =>
    left
    refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨y, hy⟩ := h1 s hs
    simp [hy]
  | some y =>
    have := h2 y
    simp only [lc] at this
    rw [this]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem st_insert (v : V) (K : Finset V) :
    st (insert v K) = insert (v, true) (insert (v, false) (st K)) := by
  ext ⟨a, b⟩
  cases b <;> simp

theorem sum_st_insert {v : V} {K : Finset V} (hv : v ∉ K) (F : Start V → ℕ) :
    ∑ s ∈ st (insert v K), F s = F (v, true) + F (v, false) + ∑ s ∈ st K, F s := by
  rw [st_insert, Finset.sum_insert (by simp [hv]), Finset.sum_insert (by simp [hv])]
  omega

/-- The number of the edges `t z`, for `t ∈ T`, that are equal to `ab`. -/
theorem sum_star {T : Finset V} {z : V} (hz : z ∉ T) (a b : V) :
    ∑ t ∈ T, ec [t, z] a b = if (a ∈ T ∧ b = z) ∨ (b ∈ T ∧ a = z) then 1 else 0 := by
  have h1 : ∀ t ∈ T, ec [t, z] a b = (if t = a then (if b = z then 1 else 0) else 0) +
      (if t = b then (if a = z then 1 else 0) else 0) := by
    intro t ht
    have htz : t ≠ z := fun e => hz (e ▸ ht)
    rw [ec_pair]
    by_cases h1 : t = a <;> by_cases h2 : t = b <;> by_cases h3 : b = z <;> by_cases h4 : a = z <;>
      simp_all [eq_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  by_cases h1 : a ∈ T <;> by_cases h2 : b ∈ T <;> by_cases h3 : b = z <;> by_cases h4 : a = z <;>
    simp_all

/-! ### Two-fold families -/

open Classical in
/-- A two-fold family on `v, Q`: arms at the starts of `Q`, two paths that start at `v`, every edge of
the graph on `v + Q` on exactly two of them, and every vertex, including `v`, the terminal vertex of
exactly two of them.  The two conditions with sums also say that nothing else is used. -/
structure IsTwo (G : SimpleGraph V) (r : V → ℤ) (v : V) (Q : Finset V) (σ : Start V → List V) :
    Prop where
  pos : ∀ u ∈ Q, Arm G (fun y => y ∈ Q ∧ r u < r y) u (σ (u, true))
  neg : ∀ u ∈ Q, Arm G (fun y => y = v ∨ (y ∈ Q ∧ r y < r u)) u (σ (u, false))
  dep : ∀ b, Arm G (fun y => y ∈ Q) v (σ (v, b))
  edge : ∀ a b, ∑ s ∈ st (insert v Q), ec (σ s) a b =
    if G.Adj a b ∧ a ∈ insert v Q ∧ b ∈ insert v Q then 2 else 0
  term : ∀ y, ∑ s ∈ st (insert v Q), lc (σ s) y = if y ∈ insert v Q then 2 else 0

/-- The two-fold families on `v, Q` with the property `mark` close every perfect matching of the
ports. -/
def TwoFlex (G : SimpleGraph V) (r : V → ℤ) (v : V) (Q : Finset V)
    (mark : (Start V → List V) → Prop) : Prop :=
  ∀ M : PerfMatching (st (insert v Q)), ∃ σ, IsTwo G r v Q σ ∧ mark σ ∧ Clo _ σ M

/-- The two paths at `v` are nontrivial. -/
def Nontriv (v : V) (σ : Start V → List V) : Prop := ∀ b, (σ (v, b)).getLast? ≠ some v

/-- The order `v, Q` is strongly double (Definition `cuts:def-double`). -/
def Dbl (G : SimpleGraph V) (r : V → ℤ) (v : V) (Q : Finset V) : Prop := TwoFlex G r v Q (Nontriv v)

/-- The order `v, Q` is strongly double with one mark: the path at `F` visits `x`. -/
def DblOne (G : SimpleGraph V) (r : V → ℤ) (v x : V) (Q : Finset V) : Prop :=
  TwoFlex G r v Q fun σ => Nontriv v σ ∧ x ∈ σ (v, true)

/-- The order `v, Q` is strongly double with two marks: both paths at `v` begin with `v, x`. -/
def DblTwo (G : SimpleGraph V) (r : V → ℤ) (v x : V) (Q : Finset V) : Prop :=
  TwoFlex G r v Q fun σ => Nontriv v σ ∧ ∀ b, (σ (v, b)).take 2 = [v, x]

variable {G : SimpleGraph V} {r r' : V → ℤ} {v x t : V} {Q K : Finset V} {σ : Start V → List V}
  {mark mark' : (Start V → List V) → Prop}

theorem TwoFlex.mono (h : TwoFlex G r v Q mark) (hm : ∀ σ, mark σ → mark' σ) :
    TwoFlex G r v Q mark' := fun M => let ⟨σ, h1, h2, h3⟩ := h M; ⟨σ, h1, hm σ h2, h3⟩

theorem DblOne.dbl (h : DblOne G r v x Q) : Dbl G r v Q := h.mono fun _ h => h.1

theorem DblTwo.one (h : DblTwo G r v x Q) : DblOne G r v x Q := h.mono fun σ h => ⟨h.1, by
  have := h.2 true
  exact List.mem_of_mem_take (i := 2) (by rw [this]; simp)⟩

theorem IsTwo.congr (h : IsTwo G r v Q σ) (hr : ∀ a ∈ Q, ∀ b ∈ Q, r a < r b → r' a < r' b) :
    IsTwo G r' v Q σ where
  pos u hu := (h.pos u hu).imp fun y hy => ⟨hy.1, hr u hu y hy.1 hy.2⟩
  neg u hu := (h.neg u hu).imp fun y hy => hy.imp id fun hy => ⟨hy.1, hr y hy.1 u hu hy.2⟩
  dep := h.dep
  edge := h.edge
  term := h.term

/-- Only the order on `Q` matters. -/
theorem TwoFlex.congr (h : TwoFlex G r v Q mark)
    (hr : ∀ a ∈ Q, ∀ b ∈ Q, r a < r b → r' a < r' b) : TwoFlex G r' v Q mark :=
  fun M => let ⟨σ, h1, h2, h3⟩ := h M; ⟨σ, h1.congr hr, h2, h3⟩

theorem IsTwo.ex_last (h : IsTwo G r v Q σ) : ∀ s ∈ st (insert v Q),
    ∃ y ∈ insert v Q, (σ s).getLast? = some y := by
  rintro ⟨u, b⟩ hu
  rcases Finset.mem_insert.1 (mem_st.1 hu) with rfl | hu
  · obtain ⟨c, h1, h2⟩ := (h.dep b).ex_last
    exact ⟨c, by rw [Finset.mem_insert]; exact h2, h1⟩
  · cases b
    · obtain ⟨c, h1, h2⟩ := (h.neg u hu).ex_last
      exact ⟨c, by rw [Finset.mem_insert]; rcases h2 with rfl | h2 | h2 <;> tauto, h1⟩
    · obtain ⟨c, h1, h2⟩ := (h.pos u hu).ex_last
      exact ⟨c, by rw [Finset.mem_insert]; rcases h2 with rfl | h2 <;> tauto, h1⟩

theorem IsTwo.paired (h : IsTwo G r v Q σ) :
    Paired fun s : (st (insert v Q) : Finset (Start V)) => (σ s.1).getLast? :=
  paired_of_sum (fun s hs => let ⟨y, _, hy⟩ := h.ex_last s hs; ⟨y, hy⟩) h.term

/-! ### Relays -/

/-- `t` is the greatest contact of `x` in `K`. -/
structure IsTop (G : SimpleGraph V) (r : V → ℤ) (x : V) (K : Finset V) (t : V) : Prop where
  mem : t ∈ K
  adj : G.Adj x t
  le : ∀ y ∈ K, G.Adj x y → r y ≤ r t

/-- The indices of a relay on `K`: the starts of `K` and `α = (v, true)`, `β = (v, false)`,
`φ = (x, false)`. -/
def relayIndex (v x : V) (K : Finset V) : Finset (Start V) := insert (x, false) (st (insert v K))

/-- The ports of a relay on `K`: the indices other than `τ = (t, true)`. -/
def relayPort (v x : V) (K : Finset V) (t : V) : Finset (Start V) :=
  (relayIndex v x K).erase (t, true)

open Classical in
/-- **Definition `cuts:def-relay` (Relays).**  The conditions (iii) and (iv) are stated with sums, which
also say that no other edges are used and that no path other than `Λ τ` ends outside `v + K`.  In
particular the path at `φ` is nontrivial, see `IsRelay.phi_ne`. -/
structure IsRelay (G : SimpleGraph V) (r : V → ℤ) (v x : V) (K : Finset V) (t : V)
    (Λ : Start V → List V) : Prop where
  pos : ∀ u ∈ K, Arm G (fun y => y = x ∨ (y ∈ K ∧ r u < r y)) u (Λ (u, true))
  neg : ∀ u ∈ K, Arm G (fun y => y = v ∨ (y ∈ K ∧ r y < r u)) u (Λ (u, false))
  dep : ∀ b, Arm G (fun y => y ∈ K) v (Λ (v, b))
  phi : Arm G (fun y => y ∈ K) x (Λ (x, false))
  tau : (Λ (t, true)).getLast? = some x
  edge : ∀ a b, ∑ s ∈ relayIndex v x K, ec (Λ s) a b =
    if G.Adj a b ∧ a ∈ insert x (insert v K) ∧ b ∈ insert x (insert v K) ∧
      ¬ ((a = v ∧ b = x) ∨ (a = x ∧ b = v)) then 2 else 0
  term : ∀ y, ∑ s ∈ relayPort v x K t, lc (Λ s) y = if y ∈ insert v K then 2 else 0

/-- **Definition `cuts:def-relay`**: the ordered graph `K` is relayed with respect to `v` and `x`. -/
def Relayed (G : SimpleGraph V) (r : V → ℤ) (v x : V) (K : Finset V) : Prop :=
  ∃ t, IsTop G r x K t ∧ ∀ M : PerfMatching (relayPort v x K t), ∃ Λ, IsRelay G r v x K t Λ ∧
    Clo _ Λ M

theorem IsRelay.congr {Λ : Start V → List V} (h : IsRelay G r v x K t Λ)
    (hr : ∀ a ∈ K, ∀ b ∈ K, r a < r b → r' a < r' b) : IsRelay G r' v x K t Λ where
  pos u hu := (h.pos u hu).imp fun y hy => hy.imp id fun hy => ⟨hy.1, hr u hu y hy.1 hy.2⟩
  neg u hu := (h.neg u hu).imp fun y hy => hy.imp id fun hy => ⟨hy.1, hr y hy.1 u hu hy.2⟩
  dep := h.dep
  phi := h.phi
  tau := h.tau
  edge := h.edge
  term := h.term

/-- Only the order on `K` matters. -/
theorem Relayed.congr (h : Relayed G r v x K)
    (hr : ∀ a ∈ K, ∀ b ∈ K, (r a < r b ↔ r' a < r' b)) : Relayed G r' v x K := by
  obtain ⟨t, h1, h2⟩ := h
  refine ⟨t, ⟨h1.mem, h1.adj, fun y hy hxy => ?_⟩, fun M => ?_⟩
  · have := h1.le y hy hxy
    rw [← not_lt] at this ⊢
    rwa [← hr t h1.mem y hy]
  · obtain ⟨Λ, h3, h4⟩ := h2 M
    exact ⟨Λ, h3.congr fun a ha b hb => (hr a ha b hb).1, h4⟩

/-- The path at `φ` of a relay is nontrivial. -/
theorem IsRelay.phi_ne {Λ : Start V → List V} (h : IsRelay G r v x K t Λ) (hx : x ∉ insert v K)
    (ht : t ∈ K) : (Λ (x, false)).getLast? ≠ some x := by
  intro e
  have h1 := h.term x
  rw [ite_eq_right hx, Finset.sum_eq_zero_iff] at h1
  have h2 := h1 (x, false) (by
    rw [relayPort, Finset.mem_erase]
    exact ⟨fun e => hx (by rw [show x = t from congrArg Prod.fst e]; exact Finset.mem_insert_of_mem ht),
      Finset.mem_insert_self _ _⟩)
  rw [lc, ite_eq_left e] at h2
  exact one_ne_zero h2

theorem IsRelay.ex_last {Λ : Start V → List V} (h : IsRelay G r v x K t Λ) :
    ∀ s ∈ relayIndex v x K, ∃ y, (Λ s).getLast? = some y := by
  rintro ⟨u, b⟩ hu
  rcases Finset.mem_insert.1 hu with hu | hu
  · obtain ⟨c, h1, -⟩ := h.phi.ex_last
    exact ⟨c, by rw [hu]; exact h1⟩
  rcases Finset.mem_insert.1 (mem_st.1 hu) with rfl | hu
  · obtain ⟨c, h1, -⟩ := (h.dep b).ex_last
    exact ⟨c, h1⟩
  · cases b
    · obtain ⟨c, h1, -⟩ := (h.neg u hu).ex_last
      exact ⟨c, h1⟩
    · obtain ⟨c, h1, -⟩ := (h.pos u hu).ex_last
      exact ⟨c, h1⟩

theorem IsRelay.paired {Λ : Start V → List V} (h : IsRelay G r v x K t Λ) :
    Paired fun s : relayPort v x K t => (Λ s.1).getLast? :=
  paired_of_sum (fun s hs => h.ex_last s (Finset.mem_of_mem_erase hs)) h.term

/-! ### Systems and double systems of ordered graphs -/

section Systems

variable {g : V → ℤ} {W : Finset V} {hg : Set.InjOn g W}

omit [DecidableEq V] in
theorem arm_of_isPathFrom {w : List V} {o : V} (ho : o ∈ W)
    (h : IsPathFrom (OGraph.induce G W g hg) o w) : Arm G (fun y => y ∈ W ∧ y ≠ o) o w :=
  ⟨h.1, h.2.1.imp fun _ _ h => h.1, h.2.2, fun u hu =>
    ⟨h.mem_verts ho u (List.mem_of_mem_tail hu), fun e => h.notMem_tail (e ▸ hu)⟩⟩

omit [DecidableEq V] in
theorem arm_of_isArm {w : List V} {s : Start V} (hs : s.1 ∈ W)
    (h : IsArm (OGraph.induce G W g hg) s w) :
    Arm G (fun y => y ∈ W ∧ SignOK (OGraph.induce G W g hg) s y) s.1 w :=
  ⟨h.1, h.2.1.imp fun _ _ h => h.1, h.2.2.1, fun u hu =>
    ⟨h.mem_verts hs u (List.mem_of_mem_tail hu), h.2.2.2 u hu⟩⟩


end Systems

end Eppdc.Relay
