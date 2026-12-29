module

public import Eppdc.Branch.Single

/-!
# Joining two sides of a bridge (Lemma `lem:bridge`)

* `OrderUpTo D p q`: the order of `D` is flexible up to the pair `{p, q}` (Definition `branch:upto`).
* `LeafFlexible K r`: the order of `K` is flexible, or it is flexible up to a pair that contains
  exactly one of the two starts of the leaf `r`.
* `isFlexible_bridge`: Lemma `lem:bridge` for an ordered graph on `D ∪ B` in which `D` is an interval
  with respect to `B`.  The leaf `z` of `D_z` is called `v`, and the leaf `w` of `B_w` is called `u`.
* `exists_order_bridge`: Lemma `lem:bridge` for given orders of `D_z` and `B_w`.
-/

@[expose] public section

namespace Eppdc.Branch

open Eppdc SimpleGraph PerfMatching Joining

universe u

variable {V : Type u} [DecidableEq V] {E K : OGraph V} {u v w r : V} {B D : Finset V}

/-! ### Orders that are flexible up to a pair -/

/-- **Definition `branch:upto`, for orders.**  The order of `D` is flexible up to the pair
`{p, q}`. -/
def OrderUpTo (D : OGraph V) (p q : D.Port) : Prop :=
  ∀ M : PerfMatching D.Port, M.mate p ≠ q → ∃ σ, IsSystem D σ ∧ SysCloses D σ M

theorem orderUpTo_iff {D : OGraph V} {p q : D.Port} : OrderUpTo D p q ↔
    FlexibleUpTo p q {A : PerfMatching D.Port | ∃ σ, ∃ h : IsSystem D σ, A = h.terminalMatching} := by
  have key : ∀ {σ} (h : IsSystem D σ) (M : PerfMatching D.Port),
      h.terminalMatching.Closes M ↔ SysCloses D σ M := fun h M => by
    rw [← paired_matching_eq h]
    exact (paired_of_isSystem h).closes_iff
  constructor
  · intro h M hM
    obtain ⟨σ, hσ, hc⟩ := h M hM
    exact ⟨_, ⟨σ, hσ, rfl⟩, (key hσ M).2 hc⟩
  · intro h M hM
    obtain ⟨_, ⟨σ, hσ, rfl⟩, hc⟩ := h M hM
    exact ⟨σ, hσ, (key hσ M).1 hc⟩

theorem OrderUpTo.symm {D : OGraph V} {p q : D.Port} (h : OrderUpTo D p q) : OrderUpTo D q p :=
  fun M hM => h M fun e => hM (M.mate_eq_comm.1 e)

theorem _root_.Eppdc.IsFlexible.upTo {D : OGraph V} (h : IsFlexible D) (p q : D.Port) :
    OrderUpTo D p q := fun M _ => h M

theorem OrderUpTo.reverse {D : OGraph V} {p q : D.Port} (h : OrderUpTo D p q) :
    OrderUpTo D.reverse (D.flipPort p) (D.flipPort q) := fun M hM => by
  obtain ⟨σ, hσ, hc⟩ := h (M.map D.flipPort.symm) fun e => hM (by
    rw [map_mate, Equiv.symm_symm, Equiv.symm_apply_eq] at e
    exact e)
  refine ⟨σ ∘ flipStart, isSystem_reverse.2 hσ, ?_⟩
  have := (sysCloses_reverse (M.map D.flipPort.symm)).2 hc
  have h2 : (M.map D.flipPort.symm).map D.flipPort = M := map_eq_of_comm _ fun x => by
    rw [map_mate, Equiv.symm_symm, Equiv.apply_symm_apply]
  rwa [h2] at this

theorem OrderUpTo.sameOrder {D D' : OGraph V} (hD : D.SameOrder D') {p q : D.Port}
    (h : OrderUpTo D p q) : OrderUpTo D' (hD.portEquiv p) (hD.portEquiv q) := fun M hM => by
  obtain ⟨σ, hσ, hc⟩ := h (M.map hD.portEquiv.symm) fun e => hM (by
    rw [map_mate, Equiv.symm_symm, Equiv.symm_apply_eq] at e
    exact e)
  refine ⟨σ, hD.isSystem_mp hσ, ?_⟩
  have := (hD.sysCloses_iff (M.map hD.portEquiv.symm)).2 hc
  have h2 : (M.map hD.portEquiv.symm).map hD.portEquiv = M := map_eq_of_comm _ fun x => by
    rw [map_mate, Equiv.symm_symm, Equiv.apply_symm_apply]
  rwa [h2] at this

/-- The hypothesis of `lem:bridge` on an ordered graph `K` with the artificial leaf `r`: the order is
flexible, or it is flexible up to a pair that contains exactly one of the two starts of `r`. -/
def LeafFlexible (K : OGraph V) (r : V) : Prop :=
  IsFlexible K ∨ ∃ i d : K.Port, i.1.1 ≠ r ∧ d.1.1 = r ∧ OrderUpTo K i d

theorem LeafFlexible.exists_pair (h : LeafFlexible K r) (hl : IsLeafAt K w r) :
    ∃ i d : K.Port, i.1.1 ≠ r ∧ d.1.1 = r ∧ OrderUpTo K i d :=
  h.elim (fun h => ⟨⟨(w, true), hl.mem_nbr⟩, ⟨(r, true), hl.mem⟩, hl.ne, rfl, h.upTo _ _⟩) id

theorem LeafFlexible.reverse (h : LeafFlexible K r) : LeafFlexible K.reverse r :=
  h.imp isFlexible_reverse.2 fun ⟨i, d, h1, h2, h3⟩ => ⟨K.flipPort i, K.flipPort d, h1, h2, h3.reverse⟩

theorem LeafFlexible.sameOrder (h : LeafFlexible K r) (hE : K.SameOrder E) : LeafFlexible E r :=
  h.imp hE.isFlexible_iff.1 fun ⟨i, d, h1, h2, h3⟩ => 
    ⟨hE.portEquiv i, hE.portEquiv d, h1, h2, h3.sameOrder hE⟩

/-! ### The reversal -/

omit [DecidableEq V] in
theorem IsUnion.reverse (G : IsUnion E v B D) : IsUnion E.reverse v B D :=
  ⟨G.verts, G.disj, G.mem, G.adj⟩

omit [DecidableEq V] in
theorem IsLeafExt.reverse (L : IsLeafExt E K v w B D) (G : IsUnion E v B D) :
    IsLeafExt E.reverse K.reverse v w B D where
  verts := L.verts
  notMem := L.notMem
  adj := L.adj
  leaf := L.leaf
  rank a ha b hb := by
    simp only [OGraph.reverse_rank, neg_lt_neg_iff]; exact L.rank b hb a ha
  interval b hb d hd := by
    simp only [OGraph.reverse_rank, neg_lt_neg_iff]; exact L.interval' G hb hd

/-! ### The bridge -/

omit [DecidableEq V] in
theorem four_le_card_port {K : OGraph V} {a b : V} (ha : a ∈ K.verts) (hb : b ∈ K.verts)
    (h : a ≠ b) : 4 ≤ Nat.card K.Port := by
  let f : Bool × Bool → K.Port := fun x => ⟨(if x.1 then a else b, x.2), by
    change (if x.1 then a else b) ∈ K.verts
    split_ifs <;> assumption⟩
  have hf : Function.Injective f := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ e
    have e1 : (if x then a else b) = if x' then a else b := congrArg (fun z : K.Port => z.1.1) e
    have e2 : y = y' := congrArg (fun z : K.Port => z.1.2) e
    subst e2
    cases x <;> cases x' <;> simp_all
  have := Nat.card_le_card_of_injective f hf
  simpa using this

omit [DecidableEq V] in
theorem flexibleUpTo_image {S T : Type*} (e : S ≃ T) {i d : S} {𝒜 : Set (PerfMatching S)}
    (h : FlexibleUpTo i d 𝒜) : FlexibleUpTo (e i) (e d) (PerfMatching.map e '' 𝒜) := fun M hM => by
  obtain ⟨A, hA, hc⟩ := h (M.map e.symm) fun h' => hM (by
    rw [map_mate, Equiv.symm_symm, Equiv.symm_apply_eq] at h'
    exact h')
  refine ⟨_, ⟨A, hA, rfl⟩, ?_⟩
  have h2 : (M.map e.symm).map e = M := map_eq_of_comm _ fun x => by
    rw [map_mate, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [← h2]
  exact (closes_map e).2 hc

/-- `lem:bridge` for `v < w`, where the interval `D` lies on the right of `v`. -/
theorem isFlexible_bridge_right (G : IsUnion E v B D) (hu : IsLeafAt G.part u v)
    (L : IsLeafExt E K v w B D) (hvw : K.rank v < K.rank w)
    (h : (IsFlexible K ∧ LeafFlexible G.part v) ∨ (LeafFlexible K w ∧ IsFlexible G.part)) :
    IsFlexible E := by
  intro M
  have hf : IsFirst G.part v := ⟨hu.mem, fun d hd => by
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact le_rfl
    · exact ((L.interval v G.mem d hd).2 hvw).le⟩
  have := finite_fport G.part v 1
  let e := (singlePort (E := G.part) hf.1).symm
  let 𝒜 : Set (PerfMatching G.part.Port) :=
    {A | ∃ σ, ∃ h : IsSystem G.part σ, A = h.terminalMatching}
  -- it suffices to choose the two systems
  suffices hs : ∃ σ, ∃ hσ : IsSystem K σ, ∃ A ∈ PerfMatching.map e '' 𝒜,
      (hσ.terminalMatching.sum A).Closes (singleMatching G L M) by
    obtain ⟨σ, hσ, _, ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩, hc⟩ := hs
    have hne : ρ (v, true) ≠ [v] := by
      obtain ⟨q, x, y, H⟩ := exists_leafCut hρ hu
      have h1 : inward G.part u v = (v, true) :=
        Prod.ext rfl (decide_eq_true (hf.lt hu.mem_nbr hu.ne))
      have h2 := H.inn
      rw [h1] at h2
      rw [h2]
      intro h3
      have h4 := H.head
      rw [(List.cons.inj h3).2] at h4
      cases h4
    obtain ⟨arr, ha, hm⟩ := isUnitMatching_systemUnit hf hρ hne
    obtain ⟨σ', k1, k2, -⟩ :=
      G.sysCloses_single L hσ (isUnitSystem_systemUnit hf hρ hne) ha hm hc
    exact ⟨σ', k1, k2⟩
  have hO := singleMatching_O G L M
  have hI := singleMatching_I G L M
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the order of `v, D` may have an excluded pair
    obtain ⟨i, d, hi, hd, h3⟩ := h2.exists_pair hu
    have h4 := flexibleUpTo_image e (orderUpTo_iff.1 h3)
    let N := (singleMatching G L M).map (Equiv.sumComm _ _)
    have hN : ∀ x y, (singleMatching G L M).mate (Sum.inl x) = Sum.inr y →
        N.mate (Sum.inl y) = Sum.inr x := fun x y hxy => by
      have := map_mate_apply (Equiv.sumComm _ _) (singleMatching G L M) (Sum.inr y)
      rw [(mate_eq_comm _).1 hxy] at this
      exact this
    -- both starts at `v` are linked to `B_w`
    have hv : ∀ d : G.part.Port, d.1.1 = v → ∃ x, N.mate (Sum.inl (e d)) = Sum.inr x := by
      rintro ⟨⟨x, b⟩, hd'⟩ hd
      obtain rfl : x = v := hd
      cases b
      · have : e ⟨(x, false), hd'⟩ = Sum.inr 0 := (Equiv.symm_apply_eq _).2 rfl
        rw [this]; exact ⟨_, hN _ _ hI⟩
      · have : e ⟨(x, true), hd'⟩ = Sum.inl (Sum.inr 0) := (Equiv.symm_apply_eq _).2 rfl
        rw [this]; exact ⟨_, hN _ _ hO⟩
    let j : G.part.Port := ⟨(v, !d.1.2), hu.mem⟩
    have hjd : j ≠ d := fun e => by
      have := congrArg (fun z : G.part.Port => z.1.2) e
      simp [j] at this
    have hcard : 4 ≤ Nat.card (FPort G.part v 1) := by
      rw [← Nat.card_congr e]
      exact four_le_card_port hu.mem_nbr hu.mem hu.ne
    obtain ⟨A₂, hA₂, _, ⟨σ, hσ, rfl⟩, hc⟩ := exists_sum_closes_of_upTo hcard
      (i := e i) (d := e d) (j := e j)
      (fun h => hi (by rw [e.injective h]; exact hd))
      (fun h => hi (by rw [← e.injective h])) (fun h => hjd (e.injective h)) h4
      (isFlexible_iff.1 h1) (hv d hd) (hv j rfl)
    refine ⟨σ, hσ, A₂, hA₂, ?_⟩
    rw [← closes_map (Equiv.sumComm _ _), sum_map_sumComm]
    exact hc
  · -- the order of `B_w` may have an excluded pair
    obtain ⟨i, d, hi, hd, h3⟩ := h1.exists_pair L.leaf
    have hw : ∀ d : K.Port, d.1.1 = w →
        ∃ x, (singleMatching G L M).mate (Sum.inl d) = Sum.inr x := by
      rintro ⟨⟨d, b⟩, hd'⟩ hd
      obtain rfl : d = w := hd
      rcases Bool.eq_or_eq_not b (decide (K.rank d < K.rank v)) with h | h
      · subst h; exact ⟨_, hI⟩
      · subst h; exact ⟨_, hO⟩
    let j : K.Port := ⟨(w, !d.1.2), L.leaf.mem⟩
    have hjd : j ≠ d := fun e => by
      have := congrArg (fun z : K.Port => z.1.2) e
      simp [j] at this
    have : Nonempty (PerfMatching (FPort G.part v 1)) := ⟨G.part.flipMatching.map e⟩
    obtain ⟨_, ⟨σ, hσ, rfl⟩, A₂, hA₂, hc⟩ := exists_sum_closes_of_upTo
      (four_le_card_port L.leaf.mem_nbr L.leaf.mem L.leaf.ne) (i := i) (d := d) (j := j)
      (fun h => hi (by rw [h]; exact hd)) (fun h => hi (by rw [← h])) hjd (orderUpTo_iff.1 h3)
      ((flexible_image_map e).2 (isFlexible_iff.1 h2)) (hw d hd) (hw j rfl)
    exact ⟨σ, hσ, A₂, hA₂, hc⟩

/-- **Lemma `lem:bridge`**, where `D_z` is the part `v + D` of `E` (the leaf `z` is `v`), and `B_w` is
an arbitrary ordered graph `K` that is related to `E` by `IsLeafExt`. -/
theorem isFlexible_bridge_of_leafExt (G : IsUnion E v B D) (hu : IsLeafAt G.part u v)
    (L : IsLeafExt E K v w B D)
    (h : (IsFlexible K ∧ LeafFlexible G.part v) ∨ (LeafFlexible K w ∧ IsFlexible G.part)) :
    IsFlexible E := by
  rcases lt_or_gt_of_ne (rank_ne L.leaf.mem_nbr L.leaf.mem L.leaf.ne) with hvw | hvw
  · exact isFlexible_bridge_right G hu L hvw h
  · rw [← isFlexible_reverse]
    refine isFlexible_bridge_right G.reverse (u := u) hu (L.reverse G)
      (by simpa using hvw) (h.imp ?_ ?_)
    · exact fun h => ⟨isFlexible_reverse.2 h.1, h.2.reverse⟩
    · exact fun h => ⟨h.1.reverse, isFlexible_reverse.2 h.2⟩

/-- The graph of `E` consists of two disjoint graphs on `D` and `B` and the edge `uv` with `u ∈ D`
and `v ∈ B`, and in the order of `E` no vertex of `B` lies between two vertices of `D`. -/
structure IsBridgeOrder (E : OGraph V) (u v : V) (D B : Finset V) : Prop where
  verts : ∀ x, x ∈ E.verts ↔ x ∈ B ∨ x ∈ D
  disj : ∀ x ∈ B, x ∉ D
  mem_u : u ∈ D
  mem_v : v ∈ B
  adj : ∀ b ∈ B, ∀ d ∈ D, (E.graph.Adj b d ↔ b = v ∧ d = u)
  interval : ∀ b ∈ B, ∀ d ∈ D, ∀ d' ∈ D, E.rank b < E.rank d → E.rank b < E.rank d'

namespace IsBridgeOrder

variable (H : IsBridgeOrder E u v D B)
include H

omit [DecidableEq V] in
theorem isUnion : IsUnion E v B D :=
  ⟨H.verts, H.disj, H.mem_v, fun a ha d hd h => ((H.adj a ha d hd).1 h).1⟩

theorem subset_B : insert u B ⊆ E.verts := fun x hx => (H.verts x).2 (by
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact Or.inr H.mem_u
  · exact Or.inl hx)

theorem leaf_v : IsLeafAt H.isUnion.part u v := fun x => by
  rw [sub_adj]
  constructor
  · rintro ⟨h1, -, h2⟩
    exact ((H.adj v H.mem_v x ((Finset.mem_insert.1 h2).resolve_left h1.ne')).1 h1).2
  · rintro rfl
    exact ⟨(H.adj v H.mem_v x H.mem_u).2 ⟨rfl, rfl⟩, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem H.mem_u⟩

theorem leafExt : IsLeafExt E (E.sub (insert u B) H.subset_B) v u B D where
  verts x := by rw [sub_verts, Finset.mem_insert, or_comm]
  notMem h := H.disj u h H.mem_u
  adj a ha b hb := by
    rw [sub_adj]
    exact and_iff_left ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩
  leaf x := by
    rw [sub_adj]
    constructor
    · rintro ⟨h1, -, h2⟩
      exact ((H.adj x ((Finset.mem_insert.1 h2).resolve_left h1.ne') u H.mem_u).1 h1.symm).1
    · rintro rfl
      exact ⟨((H.adj x H.mem_v u H.mem_u).2 ⟨rfl, rfl⟩).symm, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem H.mem_v⟩
  rank _ _ _ _ := Iff.rfl
  interval b hb d hd := ⟨H.interval b hb d hd u H.mem_u, H.interval b hb u H.mem_u d hd⟩

end IsBridgeOrder

/-- **Lemma `lem:bridge` (Joining a bridge).**  Let `E` consist of `D`, `B` and the bridge `uv`, where
`D` is an interval of the order.  The graph `D_z` is `E` restricted to `D ∪ {v}`, with the leaf
`z = v`, and `B_w` is `E` restricted to `B ∪ {u}`, with the leaf `w = u`.  Suppose that one of the two
orders is flexible and that the other one is flexible or is flexible up to a pair that contains
exactly one of the two starts of its artificial leaf.  Then the order of `E` is flexible. -/
theorem isFlexible_bridge (H : IsBridgeOrder E u v D B)
    (h : (IsFlexible (E.sub (insert u B) H.subset_B) ∧
        LeafFlexible (E.sub (insert v D) H.isUnion.subset) v) ∨
      (LeafFlexible (E.sub (insert u B) H.subset_B) u ∧
        IsFlexible (E.sub (insert v D) H.isUnion.subset))) : IsFlexible E :=
  isFlexible_bridge_of_leafExt H.isUnion H.leaf_v H.leafExt h

/-! ### Replacing a vertex of an order by an interval -/

omit [DecidableEq V] in
/-- In the order of `B ∪ {w}` given by `f`, the vertex `w` can be replaced by the set `D` in the order
given by `g`. -/
theorem exists_replace_rank {f g : V → ℤ} (hf : ∀ a ∈ B, ∀ b ∈ B, f a = f b → a = b)
    (hw : ∀ a ∈ B, f a ≠ f w) (hg : Set.InjOn g D) (hBD : ∀ x ∈ B, x ∉ D) :
    ∃ r : V → ℤ, (∀ a, (a ∈ B ∨ a ∈ D) → ∀ b, (b ∈ B ∨ b ∈ D) → r a = r b → a = b) ∧
      (∀ a ∈ B, ∀ b ∈ B, (r a < r b ↔ f a < f b)) ∧
      (∀ a ∈ D, ∀ b ∈ D, (r a < r b ↔ g a < g b)) ∧
      ∀ b ∈ B, ∀ d ∈ D, (r b < r d ↔ f b < f w) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ d ∈ D, |g d| < N := by
    refine ⟨∑ d ∈ D, |g d| + 1, fun d hd => Int.lt_add_one_of_le ?_⟩
    exact Finset.single_le_sum (f := fun d => |g d|) (fun _ _ => abs_nonneg _) hd
  let r : V → ℤ := fun x => if x ∈ B then N * f x else N * f w + g x
  have rB : ∀ {x}, x ∈ B → r x = N * f x := fun h => ite_eq_left h
  have rD : ∀ {x}, x ∈ D → r x = N * f w + g x := fun h => ite_eq_right fun h' => hBD _ h' h
  have hBB : ∀ a ∈ B, ∀ b ∈ B, ∀ d ∈ D, (r a < r b ↔ f a < f b) := fun a ha b hb d hd => by
    have hN0 : 0 < N := (abs_nonneg _).trans_lt (hN d hd)
    rw [rB ha, rB hb]; exact mul_lt_mul_iff_right₀ hN0
  have h4 : ∀ b ∈ B, ∀ d ∈ D, (f b < f w → r b < r d) ∧ (f w < f b → r d < r b) := by
    intro b hb d hd
    have h1 := abs_lt.1 (hN d hd)
    rw [rB hb, rD hd]
    have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN d hd).le
    constructor <;> intro h
    · have h2 := mul_le_mul_of_nonneg_left (show f b ≤ f w - 1 by omega) hN0
      rw [mul_sub, mul_one] at h2; omega
    · have h2 := mul_le_mul_of_nonneg_left (show f w ≤ f b - 1 by omega) hN0
      rw [mul_sub, mul_one] at h2; omega
  rcases D.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
  · exact ⟨f, fun a ha b hb h => hf a (by simpa using ha) b (by simpa using hb) h,
      fun _ _ _ _ => Iff.rfl, by simp, by simp⟩
  refine ⟨r, ?_, fun a ha b hb => hBB a ha b hb d₀ hd₀, fun a ha b hb => by
    rw [rD ha, rD hb]; exact add_lt_add_iff_left _, fun b hb d hd => ⟨fun h => ?_, (h4 b hb d hd).1⟩⟩
  · rintro a (ha | ha) b (hb | hb) h
    · refine hf a ha b hb ?_
      have h1 := hBB a ha b hb d₀ hd₀
      have h2 := hBB b hb a ha d₀ hd₀
      omega
    · have h1 := h4 a ha b hb
      rcases lt_or_gt_of_ne (hw a ha) with h2 | h2
      · exact absurd h (h1.1 h2).ne
      · exact absurd h (h1.2 h2).ne'
    · have h1 := h4 b hb a ha
      rcases lt_or_gt_of_ne (hw b hb) with h2 | h2
      · exact absurd h (h1.1 h2).ne'
      · exact absurd h (h1.2 h2).ne
    · rw [rD ha, rD hb] at h
      exact hg ha hb (by omega)
  · by_contra h2
    exact absurd h (not_lt.2 ((h4 b hb d hd).2 (lt_of_le_of_ne (not_lt.1 h2) (hw b hb).symm)).le)

/-- **Lemma `lem:bridge` (Joining a bridge), for given orders of the two sides.**  Let the graph `Γ`
on `B ∪ D` consist of `D`, `B` and the bridge `uv`.  Let `f` and `g` give orders of `B_w`, that is,
of `B ∪ {u}`, and of `D_z`, that is, of `D ∪ {v}`, where `v` is extreme in the order `g`.  Under the
hypothesis of `lem:bridge` there is a flexible order `r` of `Γ` that arises from the order of `B_w` by
replacing `u` by `D`, in the order given by `g` or in the reverse order; the order `g` is not
reversed if `v` is the greatest vertex of `D_z` and `u < v` in `B_w`, or if `v` is the smallest vertex
of `D_z` and `v < u` in `B_w`. -/
theorem exists_order_bridge {Γ : SimpleGraph V} (hBD : ∀ x ∈ B, x ∉ D) (hu : u ∈ D) (hv : v ∈ B)
    (hΓ : ∀ b ∈ B, ∀ d ∈ D, (Γ.Adj b d ↔ b = v ∧ d = u))
    {f g : V → ℤ} (hf : Set.InjOn f (insert u B : Finset V)) (hg : Set.InjOn g (insert v D : Finset V))
    (hext : (∀ d ∈ D, g d < g v) ∨ ∀ d ∈ D, g v < g d)
    (h : (IsFlexible (OGraph.induce Γ (insert u B) f hf) ∧
        LeafFlexible (OGraph.induce Γ (insert v D) g hg) v) ∨
      (LeafFlexible (OGraph.induce Γ (insert u B) f hf) u ∧
        IsFlexible (OGraph.induce Γ (insert v D) g hg))) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r (B ∪ D : Finset V)), IsFlexible (OGraph.induce Γ (B ∪ D) r hr) ∧
      (∀ a ∈ B, ∀ b ∈ B, (r a < r b ↔ f a < f b)) ∧
      (∀ b ∈ B, ∀ d ∈ D, (r b < r d ↔ f b < f u)) ∧
      ((∀ a ∈ D, ∀ b ∈ D, (r a < r b ↔ g a < g b)) ∨
        ∀ a ∈ D, ∀ b ∈ D, (r a < r b ↔ g b < g a)) ∧
      ((f u < f v ∧ ∀ d ∈ D, g d < g v) ∨ (f v < f u ∧ ∀ d ∈ D, g v < g d) →
        ∀ a ∈ D, ∀ b ∈ D, (r a < r b ↔ g a < g b)) := by
  have hub : ∀ a ∈ B, f a ≠ f u := fun a ha e => hBD a ha (by
    rw [hf (by simp [ha]) (by simp) e]; exact hu)
  -- the case in which the order of `D` need not be reversed
  have key : ∀ (g : V → ℤ) (hg : Set.InjOn g (insert v D : Finset V)),
      ((f u < f v ∧ ∀ d ∈ D, g d < g v) ∨ (f v < f u ∧ ∀ d ∈ D, g v < g d)) →
      ((IsFlexible (OGraph.induce Γ (insert u B) f hf) ∧
          LeafFlexible (OGraph.induce Γ (insert v D) g hg) v) ∨
        (LeafFlexible (OGraph.induce Γ (insert u B) f hf) u ∧
          IsFlexible (OGraph.induce Γ (insert v D) g hg))) →
      ∃ (r : V → ℤ) (hr : Set.InjOn r (B ∪ D : Finset V)),
        IsFlexible (OGraph.induce Γ (B ∪ D) r hr) ∧
        (∀ a ∈ B, ∀ b ∈ B, (r a < r b ↔ f a < f b)) ∧
        (∀ b ∈ B, ∀ d ∈ D, (r b < r d ↔ f b < f u)) ∧
        ∀ a ∈ D, ∀ b ∈ D, (r a < r b ↔ g a < g b) := by
    intro g hg hor h
    obtain ⟨r, r1, r2, r3, r4⟩ := exists_replace_rank (w := u) (f := f) (g := g)
      (fun a ha b hb e => hf (by simp [ha]) (by simp [hb]) e) hub
      (hg.mono (by simp)) hBD
    have hr : Set.InjOn r (B ∪ D : Finset V) := fun a ha b hb e =>
      r1 a (Finset.mem_union.1 ha) b (Finset.mem_union.1 hb) e
    have r4' : ∀ b ∈ B, ∀ d ∈ D, (r d < r b ↔ f u < f b) := fun b hb d hd => by
      have h1 := r4 b hb d hd
      have h2 := hub b hb
      have h3 : r b ≠ r d := fun e => hBD b hb (by
        rw [r1 b (Or.inl hb) d (Or.inr hd) e]; exact hd)
      omega
    have H : IsBridgeOrder (OGraph.induce Γ (B ∪ D) r hr) u v D B :=
      { verts := fun x => Finset.mem_union
        disj := hBD
        mem_u := hu
        mem_v := hv
        adj := fun b hb d hd => by
          rw [← hΓ b hb d hd]
          exact and_iff_left ⟨Finset.mem_union_left _ hb, Finset.mem_union_right _ hd⟩
        interval := fun b hb d hd d' hd' e => (r4 b hb d' hd').2 ((r4 b hb d hd).1 e) }
    refine ⟨r, hr, isFlexible_bridge H ?_, r2, r4, r3⟩
    have e1 : (OGraph.induce Γ (insert u B) f hf).SameOrder
        ((OGraph.induce Γ (B ∪ D) r hr).sub (insert u B) H.subset_B) := by
      have e := sub_induce (G := Γ) (r := r) (hr := hr) H.subset_B
      rw [e]
      refine sameOrder_induce fun a ha b hb => ?_
      rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · simp
      · exact (r4' b hb' a hu).symm
      · exact (r4 a ha' b hu).symm
      · exact (r2 a ha' b hb').symm
    have e2 : (OGraph.induce Γ (insert v D) g hg).SameOrder
        ((OGraph.induce Γ (B ∪ D) r hr).sub (insert v D) H.isUnion.subset) := by
      have e := sub_induce (G := Γ) (r := r) (hr := hr) H.isUnion.subset
      rw [e]
      refine sameOrder_induce fun a ha b hb => ?_
      rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · simp
      · rw [r4 a hv b hb']
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := h2 b hb'; omega
        · have := h2 b hb'; omega
      · rw [r4' b hv a ha']
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := h2 a ha'; omega
        · have := h2 a ha'; omega
      · exact (r3 a ha' b hb').symm
    exact h.imp (fun h => ⟨e1.isFlexible_iff.1 h.1, h.2.sameOrder e2⟩)
      fun h => ⟨h.1.sameOrder e1, e2.isFlexible_iff.1 h.2⟩
  by_cases hor : (f u < f v ∧ ∀ d ∈ D, g d < g v) ∨ (f v < f u ∧ ∀ d ∈ D, g v < g d)
  · obtain ⟨r, hr, h1, h2, h3, h4⟩ := key g hg hor h
    exact ⟨r, hr, h1, h2, h3, Or.inl h4, fun _ => h4⟩
  · have hor' : (f u < f v ∧ ∀ d ∈ D, -g d < -g v) ∨ (f v < f u ∧ ∀ d ∈ D, -g v < -g d) := by
      simp only [neg_lt_neg_iff]
      rcases lt_or_gt_of_ne (hub v hv) with h1 | h1 <;> tauto
    have hg' : Set.InjOn (fun x => -g x) (insert v D : Finset V) := fun a ha b hb e =>
      hg ha hb (neg_injective e)
    obtain ⟨r, hr, h1, h2, h3, h4⟩ := key (fun x => -g x) hg' hor'
      (h.imp (fun h => ⟨h.1, h.2.reverse⟩) fun h => ⟨h.1,
        (isFlexible_reverse (D := OGraph.induce Γ (insert v D) g hg)).2 h.2⟩)
    simp only [neg_lt_neg_iff] at h4
    exact ⟨r, hr, h1, h2, h3, Or.inr h4, fun h => absurd h hor⟩

/-- **The last assertions of `lem:bridge`.**  The order `z < c < a < b` of a triangle `a, b, c` with a
leaf `z` at `c` is flexible up to `{c⁺, z⁺}` by `branch:triangle-leaf`, and this pair contains exactly
one start of `z`.  So this order and its reverse satisfy the hypothesis `LeafFlexible` of
`lem:bridge` at the leaf. -/
theorem leafFlexible_of_triangleLeaf {z c : V} (hz : z ∈ K.verts) (hc : c ∈ K.verts) (hne : c ≠ z)
    (h : OrderUpTo K ⟨(c, true), hc⟩ ⟨(z, true), hz⟩) :
    LeafFlexible K z ∧ LeafFlexible K.reverse z :=
  have h1 : LeafFlexible K z := Or.inr ⟨_, _, hne, rfl, h⟩
  ⟨h1, h1.reverse⟩

end Eppdc.Branch
