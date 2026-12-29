module

public import Eppdc.Relay.Orders
public import Eppdc.TwoConn.HCut

/-!
# The setting of `cuts:disconnected`

In the paper `H = G - x`, `Y` is the component of `G - v` that contains `x`, and `J = Y - x`.
Here `Z` is the set `W` of the paper: all vertices outside `Y` other than `v`.  The pieces are the
components of `J`.

* `Setting`: the situation of Proposition `cuts:disconnected`.
* `Setting.conn_*`: the remark before the proof on the connectedness of subgraphs of `H`.
* `leaf_order`: a flexible order of a connected graph with a leaf from this leaf, for graphs that are not
  triangles.
* `append_pair_low`: appending a pair `y, x` to an order whose greatest vertex is adjacent to `y` only.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Eppdc.Relay

open Eppdc SimpleGraph PerfMatching Joining Branch TwoConn Pair

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {v x y z : V} {W J Z C C' D K S : Finset V}

/-- The situation of Proposition `cuts:disconnected`. -/
structure Setting (G : SimpleGraph V) (W J Z : Finset V) (x v : V) : Prop where
  setup : CutSetup G W
  h7 : 7 ≤ W.card
  mem : ∀ u, u ∈ W ↔ u = x ∨ u = v ∨ u ∈ J ∨ u ∈ Z
  xv : x ≠ v
  xJ : x ∉ J
  xZ : x ∉ Z
  vJ : v ∉ J
  vZ : v ∉ Z
  JZ : ∀ u ∈ J, u ∉ Z
  nJZ : ∀ u ∈ J, ∀ w ∈ Z, ¬ G.Adj u w
  nxZ : ∀ w ∈ Z, ¬ G.Adj x w
  hH : Conn G (W.erase x)
  hZ : Z.Nonempty
  hY : Conn G (insert x J)
  hJ : ¬ Conn G J
  hJne : J.Nonempty

theorem card_lt {A B : Finset V} (h : A ⊆ B) {u : V} (hu : u ∈ B) (hu' : u ∉ A) : A.card < B.card :=
  Finset.card_lt_card ⟨h, fun h' => hu' (h' hu)⟩

/-- If a connected set `S` contains `v` and the neighbours in `S` of a part `D` belong to `D + v`, then
`D + v` is connected. -/
theorem conn_part (hS : Conn G S) (hv : v ∈ S) (hD : D ⊆ S)
    (h : ∀ u ∈ D, ∀ w ∈ S, G.Adj u w → w = v ∨ w ∈ D) : Conn G (insert v D) := by
  refine conn_of_comps (Finset.mem_insert_self _ _) fun C hC => ?_
  by_contra hvC
  obtain ⟨a, ha⟩ := hC.conn.1
  have hsub : ∀ u ∈ C, u ∈ D := fun u hu =>
    (Finset.mem_insert.1 (hC.sub hu)).resolve_left fun e => hvC (e ▸ hu)
  obtain ⟨u, hu, w, hw, h1, h2, h3⟩ := hS.exists_adj (· ∈ C) (hD (hsub a ha)) ha hv hvC
  exact h2 (hC.closed u h1 w (Finset.mem_insert.2 (h u (hsub u h1) w hw h3)) h3)

namespace Setting

variable (H : Setting G W J Z x v)
include H

theorem hx : x ∈ W := (H.mem x).2 (Or.inl rfl)
theorem hv : v ∈ W := (H.mem v).2 (Or.inr (Or.inl rfl))
theorem memH {u : V} : u ∈ W.erase x ↔ u = v ∨ u ∈ J ∨ u ∈ Z := by
  rw [Finset.mem_erase, H.mem]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact absurd h2 h1
    · exact h2
  · intro h
    refine ⟨?_, Or.inr h⟩
    rintro rfl
    rcases h with h | h | h
    · exact H.xv h
    · exact H.xJ h
    · exact H.xZ h

theorem vH : v ∈ W.erase x := H.memH.2 (Or.inl rfl)
theorem JH {u : V} (h : u ∈ J) : u ∈ W.erase x := H.memH.2 (Or.inr (Or.inl h))
theorem ZH {u : V} (h : u ∈ Z) : u ∈ W.erase x := H.memH.2 (Or.inr (Or.inr h))
theorem ih : RootBelow.{u} W.card := H.setup.ih

theorem closedH (hC : IsComp G J C) {u w : V} (hu : u ∈ C) (hw : w ∈ W.erase x) (h : G.Adj u w) :
    w = v ∨ w ∈ C := by
  rcases H.memH.1 hw with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (hC.closed u hu w h1 h)
  · exact absurd h (H.nJZ u (hC.sub hu) w h1)

theorem closed (hC : IsComp G J C) {u w : V} (hu : u ∈ C) (hw : w ∈ W) (h : G.Adj u w) :
    w = v ∨ w = x ∨ w ∈ C := by
  by_cases e : w = x
  · exact Or.inr (Or.inl e)
  · exact (H.closedH hC hu (Finset.mem_erase.2 ⟨e, hw⟩) h).imp id Or.inr

theorem vC (hC : IsComp G J C) : v ∉ C := fun h => H.vJ (hC.sub h)
theorem xC (hC : IsComp G J C) : x ∉ C := fun h => H.xJ (hC.sub h)

theorem contact_v (hC : IsComp G J C) : ∃ c ∈ C, G.Adj v c := by
  obtain ⟨a, ha⟩ := hC.conn.1
  obtain ⟨u, hu, w, hw, h1, h2, h3⟩ := H.hH.exists_adj (· ∈ C) (H.JH (hC.sub ha)) ha H.vH (H.vC hC)
  rcases H.closedH hC h1 hw h3 with e | e
  · exact ⟨u, h1, e ▸ h3.symm⟩
  · exact absurd e h2

theorem contact_x (hC : IsComp G J C) : ∃ c ∈ C, G.Adj x c := by
  refine IsComp.exists_adj H.hY (Finset.mem_insert_self _ _) ?_
  rwa [Finset.erase_insert H.xJ]

theorem contact_Z : ∃ w ∈ Z, G.Adj v w := by
  obtain ⟨a, ha⟩ := H.hZ
  obtain ⟨u, hu, w, hw, h1, h2, h3⟩ := H.hH.exists_adj (· ∈ Z) (H.ZH ha) ha H.vH H.vZ
  rcases H.memH.1 hw with e | e | e
  · exact ⟨u, h1, e ▸ h3.symm⟩
  · exact absurd h3.symm (H.nJZ w e u h1)
  · exact absurd e h2

theorem other (hC : IsComp G J C) : ∃ C', IsComp G J C' ∧ ∀ u ∈ C', u ∉ C :=
  exists_comp_disjoint hC.sub hC.conn H.hJ

theorem disj (hC : IsComp G J C) (hC' : IsComp G J C') (h : ∀ u ∈ C', u ∉ C) {u w : V} (hu : u ∈ C)
    (hw : w ∈ C') : ¬ G.Adj u w := fun h' => h w hw (hC.closed u hu w (hC'.sub hw) h')

theorem conn_piece (hC : IsComp G J C) : Conn G (insert v C) :=
  conn_part H.hH H.vH (fun _ hu => H.JH (hC.sub hu)) fun _ hu _ hw h => H.closedH hC hu hw h

theorem conn_Z : Conn G (insert v Z) :=
  conn_part H.hH H.vH (fun _ hu => H.ZH hu) fun u hu w hw h => by
    rcases H.memH.1 hw with e | e | e
    · exact Or.inl e
    · exact absurd h.symm (H.nJZ w e u hu)
    · exact Or.inr e

/-- If `y` is no cut vertex of `H`, then every component of its piece without `y` contains a contact of
`v`. -/
theorem conn_erase (hC : IsComp G J C) (hy : Conn G ((W.erase x).erase y)) (hyC : y ∈ C) :
    Conn G (insert v (C.erase y)) := by
  have hvy : v ≠ y := fun e => H.vC hC (e ▸ hyC)
  refine conn_part hy (Finset.mem_erase.2 ⟨hvy, H.vH⟩) (Finset.erase_subset_erase _ fun u hu =>
    H.JH (hC.sub hu)) fun u hu w hw h => ?_
  obtain ⟨hw1, hw2⟩ := Finset.mem_erase.1 hw
  exact (H.closedH hC (Finset.mem_of_mem_erase hu) hw2 h).imp id fun h => Finset.mem_erase.2 ⟨hw1, h⟩

/-- The remark before the proof of `cuts:disconnected`. -/
theorem conn_of_pieces (hS : S ⊆ W.erase x) (hvS : v ∈ S) (hZS : Z ⊆ S)
    (h : ∀ C, IsComp G J C → ∀ u ∈ C, u ∈ S → ∃ T ⊆ S, Conn G T ∧ u ∈ T ∧ v ∈ T) : Conn G S := by
  refine conn_of_parts hvS fun u hu => ?_
  rcases H.memH.1 (hS hu) with e | e | e
  · exact ⟨{v}, Finset.singleton_subset_iff.2 hvS, conn_singleton v, by simp [e], by simp⟩
  · obtain ⟨C, hC, huC⟩ := exists_comp_mem (G := G) e
    exact h C hC u huC hu
  · exact ⟨insert v Z, Finset.insert_subset hvS hZS, H.conn_Z, Finset.mem_insert_of_mem e,
      Finset.mem_insert_self _ _⟩

/-- `H - C` is connected for every piece `C`. -/
theorem conn_sdiff (hC : IsComp G J C) : Conn G (W.erase x \ C) := by
  refine H.conn_of_pieces Finset.sdiff_subset (Finset.mem_sdiff.2 ⟨H.vH, H.vC hC⟩)
    (fun u hu => Finset.mem_sdiff.2 ⟨H.ZH hu, fun h => H.JZ u (hC.sub h) hu⟩) fun C' hC' u hu hu' => ?_
  have hd : ∀ w ∈ C', w ∉ C := fun w hw hw' => (Finset.mem_sdiff.1 hu').2 (hC.eq_of_mem hC' hw' hw ▸ hu)
  exact ⟨insert v C', Finset.insert_subset (Finset.mem_sdiff.2 ⟨H.vH, H.vC hC⟩) fun w hw =>
    Finset.mem_sdiff.2 ⟨H.JH (hC'.sub hw), hd w hw⟩, H.conn_piece hC', Finset.mem_insert_of_mem hu,
    Finset.mem_insert_self _ _⟩

/-- `H - C - z` is connected if `z` belongs to another piece and is no cut vertex of `H`. -/
theorem conn_sdiff_erase (hC : IsComp G J C) (hC' : IsComp G J C') (_hd : ∀ u ∈ C', u ∉ C) (hz : z ∈ C')
    (hzc : Conn G ((W.erase x).erase z)) : Conn G ((W.erase x \ C).erase z) := by
  have m : ∀ {u}, u ∈ W.erase x → u ∉ C → u ≠ z → u ∈ (W.erase x \ C).erase z := fun h1 h2 h3 =>
    Finset.mem_erase.2 ⟨h3, Finset.mem_sdiff.2 ⟨h1, h2⟩⟩
  have mv := m H.vH (H.vC hC) fun e => H.vC hC' (e ▸ hz)
  refine H.conn_of_pieces ((Finset.erase_subset _ _).trans Finset.sdiff_subset) mv
    (fun u hu => m (H.ZH hu) (fun h => H.JZ u (hC.sub h) hu) fun e => H.JZ z (hC'.sub hz) (e ▸ hu))
    fun B hB u hu hu' => ?_
  obtain ⟨huz, hu'⟩ := Finset.mem_erase.1 hu'
  have huC := (Finset.mem_sdiff.1 hu').2
  have hBC : ∀ w ∈ B, w ∉ C := fun w hw hw' => huC (hC.eq_of_mem hB hw' hw ▸ hu)
  by_cases hzB : z ∈ B
  · exact ⟨insert v (B.erase z), Finset.insert_subset mv fun w hw => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hw
      exact m (H.JH (hB.sub h2)) (hBC w h2) h1, H.conn_erase hB hzc hzB,
      Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨huz, hu⟩), Finset.mem_insert_self _ _⟩
  · exact ⟨insert v B, Finset.insert_subset mv fun w hw => m (H.JH (hB.sub hw)) (hBC w hw)
      fun e => hzB (e ▸ hw), H.conn_piece hB, Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _⟩

/-- If `y` and `z` belong to different pieces and are no cut vertices of `H`, then `H - y - z` is
connected. -/
theorem conn_erase_erase (hC : IsComp G J C) (hC' : IsComp G J C') (hd : ∀ u ∈ C', u ∉ C) (hy : y ∈ C)
    (hz : z ∈ C') (hyc : Conn G ((W.erase x).erase y)) (hzc : Conn G ((W.erase x).erase z)) :
    Conn G (((W.erase x).erase y).erase z) := by
  have m : ∀ {u}, u ∈ W.erase x → u ≠ y → u ≠ z → u ∈ ((W.erase x).erase y).erase z := fun h1 h2 h3 =>
    Finset.mem_erase.2 ⟨h3, Finset.mem_erase.2 ⟨h2, h1⟩⟩
  have mv := m H.vH (fun e => H.vC hC (e ▸ hy)) fun e => H.vC hC' (e ▸ hz)
  refine H.conn_of_pieces ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) mv
    (fun u hu => m (H.ZH hu) (fun e => H.JZ y (hC.sub hy) (e ▸ hu)) fun e =>
      H.JZ z (hC'.sub hz) (e ▸ hu)) fun B hB u hu hu' => ?_
  obtain ⟨huz, hu'⟩ := Finset.mem_erase.1 hu'
  have huy := (Finset.mem_erase.1 hu').1
  by_cases hzB : z ∈ B
  · have hyB : ∀ w ∈ B, w ≠ y := fun w hw e => hd w (hC'.eq_of_mem hB hz hzB ▸ hw) (e ▸ hy)
    exact ⟨insert v (B.erase z), Finset.insert_subset mv fun w hw => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hw
      exact m (H.JH (hB.sub h2)) (hyB w h2) h1, H.conn_erase hB hzc hzB,
      Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨huz, hu⟩), Finset.mem_insert_self _ _⟩
  by_cases hyB : y ∈ B
  · exact ⟨insert v (B.erase y), Finset.insert_subset mv fun w hw => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hw
      exact m (H.JH (hB.sub h2)) h1 fun e => hzB (e ▸ h2), H.conn_erase hB hyc hyB,
      Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨huy, hu⟩), Finset.mem_insert_self _ _⟩
  · exact ⟨insert v B, Finset.insert_subset mv fun w hw => m (H.JH (hB.sub hw))
      (fun e => hyB (e ▸ hw)) fun e => hzB (e ▸ hw), H.conn_piece hB, Finset.mem_insert_of_mem hu,
      Finset.mem_insert_self _ _⟩

/-- No vertex of a piece to which `v` is complete is a cut vertex of `H`. -/
theorem noncut_of_complete (hC : IsComp G J C) (hvC : ∀ u ∈ C, G.Adj v u) (hy : y ∈ C) :
    Conn G ((W.erase x).erase y) := by
  have m : ∀ {u}, u ∈ W.erase x → u ≠ y → u ∈ (W.erase x).erase y := fun h1 h2 =>
    Finset.mem_erase.2 ⟨h2, h1⟩
  have mv := m H.vH fun e => H.vC hC (e ▸ hy)
  refine H.conn_of_pieces (Finset.erase_subset _ _) mv
    (fun u hu => m (H.ZH hu) fun e => H.JZ y (hC.sub hy) (e ▸ hu)) fun B hB u hu hu' => ?_
  obtain ⟨huy, -⟩ := Finset.mem_erase.1 hu'
  by_cases hyB : y ∈ B
  · obtain rfl := hC.eq_of_mem hB hy hyB
    exact ⟨insert v (C.erase y), Finset.insert_subset mv fun w hw => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hw
      exact m (H.JH (hC.sub h2)) h1, conn_of_hub (c := v) (Finset.mem_insert_self _ _) fun w hw hwv =>
        hvC w (Finset.mem_of_mem_erase ((Finset.mem_insert.1 hw).resolve_left hwv)),
      Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨huy, hu⟩), Finset.mem_insert_self _ _⟩
  · exact ⟨insert v B, Finset.insert_subset mv fun w hw => m (H.JH (hB.sub hw)) fun e => hyB (e ▸ hw),
      H.conn_piece hB, Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _⟩

/-- If a vertex `a` of a piece is no cut vertex of `H`, then every other vertex of the piece that has
no neighbour in the piece except `a` is adjacent to `v`, and `v` has a contact other than `a`. -/
theorem contact_ne (hC : IsComp G J C) {a u : V} (ha : Conn G ((W.erase x).erase a)) (haC : a ∈ C)
    (X : V → Prop) (hu : u ∈ C) (hua : u ≠ a) (hXu : X u)
    (hX : ∀ w ∈ C, X w → ∀ w' ∈ C, w' ≠ a → G.Adj w w' → X w') :
    ∃ c ∈ C, c ≠ a ∧ X c ∧ G.Adj v c := by
  have hva : v ≠ a := fun e => H.vC hC (e ▸ haC)
  obtain ⟨p, hp, q, hq, ⟨h1, h1'⟩, h2, h3⟩ := ha.exists_adj (fun w => w ∈ C ∧ X w)
    (Finset.mem_erase.2 ⟨hua, H.JH (hC.sub hu)⟩) ⟨hu, hXu⟩ (Finset.mem_erase.2 ⟨hva, H.vH⟩)
    fun h => H.vC hC h.1
  obtain ⟨hqa, hq⟩ := Finset.mem_erase.1 hq
  rcases H.closedH hC h1 hq h3 with e | e
  · exact ⟨p, h1, (Finset.mem_erase.1 hp).1, h1', e ▸ h3.symm⟩
  · exact absurd ⟨e, hX p h1 h1' q e hqa h3⟩ h2

/-- The last step: a strongly double order `v, J, x`. -/
theorem glue (hglue : CutGlueStatement.{u}) (h : HasDbl G v x (insert x J)) :
    HasFlexibleOrderFrom G W x := by
  obtain ⟨z, hz⟩ := H.hZ
  obtain ⟨j, hj⟩ := H.hJne
  refine h.glue hglue H.setup H.hv ⟨?_, ?_, conn_iff.1 H.hY, ?_⟩ ⟨z, (H.mem z).2 (by tauto),
    fun e => H.vZ (e ▸ hz), ?_⟩ ?_ (Finset.mem_insert_self _ _)
  · intro u hu
    rcases Finset.mem_insert.1 hu with e | hu
    · exact (H.mem u).2 (Or.inl e)
    · exact (H.mem u).2 (by tauto)
  · rw [Finset.mem_insert]; exact fun h => h.elim H.xv.symm H.vJ
  · intro d hd w hw hwv h
    rw [Finset.mem_insert]
    rcases (H.mem w).1 hw with e | e | e | e
    · exact Or.inl e
    · exact absurd e hwv
    · exact Or.inr e
    · rcases Finset.mem_insert.1 hd with e' | hd
      · exact absurd (e' ▸ h) (H.nxZ w e)
      · exact absurd h (H.nJZ d hd w e)
  · rw [Finset.mem_insert]
    exact fun h => h.elim (fun e => H.xZ (e ▸ hz)) fun h => H.JZ z h hz
  · rw [Finset.card_insert_of_notMem H.xJ]
    have := Finset.card_pos.2 ⟨j, hj⟩
    omega

end Setting

/-! ### Tools for orders -/

/-- A connected graph `K` with a leaf `w` at `c`, where `K` is no triangle, has a flexible order with
smallest vertex `w`. -/
theorem leaf_order {n : ℕ} (ih : RootBelow.{u} n) {w c : V} (hK : Conn G K) (h2 : 2 ≤ K.card)
    (hn : K.card + 2 ≤ n) (hnt : ¬ ∃ a b, IsTri G K c a b) (hwK : w ∉ K) (hc : c ∈ K) (hwc : G.Adj w c)
    (hleaf : ∀ a ∈ K, G.Adj w a → a = c) : HasFlexibleOrderFrom G (insert w K) w := by
  by_cases h3 : K.card ≤ 3
  · exact hasFlexibleOrderFrom_pendant hK hc hwK hwc hleaf h2 h3 hnt
  · have hcK : (insert w K).card = K.card + 1 := Finset.card_insert_of_notMem hwK
    obtain ⟨y, hy, hyc⟩ := Finset.exists_mem_ne (by omega : 1 < K.card) c
    exact hasOrder_of_rootBelow ih (hK.insert hc hwc) (by omega) (by omega)
      (Finset.mem_insert_self _ _) (by rwa [Finset.erase_insert hwK])
      ⟨y, Finset.mem_insert_of_mem hy, fun e => hwK (e ▸ hy), fun h' => hyc (hleaf y hy h')⟩

theorem not_isTri {p q c : V} (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q) (hn : ¬ G.Adj p q) :
    ¬ ∃ a b, IsTri G K c a b := by
  rintro ⟨a, b, h⟩
  rw [h.eq] at hp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  have h1 := h.ya
  have h2 := h.yb
  have h3 := h.ab
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> first
    | exact hpq rfl | exact hn (by assumption) | exact hn (SimpleGraph.Adj.symm (by assumption))

/-- Only the order matters for flexibility. -/
theorem isFlexible_sub_of_lt {r r' : V → ℤ} {hr : Set.InjOn r D} {hr' : Set.InjOn r' W}
    (h : IsFlexible (OGraph.induce G D r hr)) (he : ∀ a ∈ D, ∀ b ∈ D, r a < r b ↔ r' a < r' b)
    (hD : D ⊆ (OGraph.induce G W r' hr').verts) : IsFlexible ((OGraph.induce G W r' hr').sub D hD) := by
  rw [sub_induce (W := W) hD]
  exact (sameOrder_induce he).isFlexible_iff.1 h

/-- A pair `y, x` is appended to an order of `W - {x, y}` with greatest vertex `z`, where `z` is adjacent
to `y` and not to `x` (Lemma `lem:pair` (i)). -/
theorem append_pair_low (ih : RootBelow.{u} W.card) (h7 : 7 ≤ W.card) (hx : x ∈ W) (hy : y ∈ W)
    (hz : z ∈ W) (hzx : z ≠ x) (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : ¬ G.Adj x z)
    (hHy : Conn G ((W.erase x).erase y)) (hHyz : Conn G (((W.erase x).erase y).erase z))
    (hz' : ∃ v ∈ W.erase x, v ≠ y ∧ v ≠ z ∧ ¬ G.Adj z v) : HasFlexibleOrderFrom G W x := by
  obtain ⟨D, hD⟩ : ∃ D, D = (W.erase x).erase y := ⟨_, rfl⟩
  have hyH : y ∈ W.erase x := Finset.mem_erase.2 ⟨hxy.ne', hy⟩
  have hcard : D.card = W.card - 2 := by
    rw [hD, Finset.card_erase_of_mem hyH, Finset.card_erase_of_mem hx]; omega
  have hmem : ∀ v, v ∈ D ↔ v ≠ y ∧ v ≠ x ∧ v ∈ W := fun v => by simp [hD]
  have hzD : z ∈ D := (hmem z).2 ⟨hyz.ne', hzx, hz⟩
  rw [← hD] at hHy hHyz
  obtain ⟨v, hv, hvy, hvz, hzv⟩ := hz'
  obtain ⟨r, hr, h1, h2⟩ := HasFlexibleOrderFrom.exists_greatest
    (hasOrder_of_rootBelow ih hHy (by omega) (by omega) hzD hHyz
      ⟨v, (hmem v).2 ⟨hvy, Finset.mem_erase.1 hv⟩, hvz, hzv⟩)
  have hyD : y ∉ D := fun h => ((hmem y).1 h).1 rfl
  obtain ⟨r₁, hr₁, e1, l1⟩ := exists_rank_insert hr hyD
  have hxD : x ∉ insert y D := fun h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact hxy.ne h
    · exact ((hmem x).1 h).2.1 rfl
  obtain ⟨r₂, hr₂, e2, l2⟩ := exists_rank_insert hr₁ hxD
  have hW : insert x (insert y D) = W := by
    ext v; simp only [Finset.mem_insert, hmem]
    constructor
    · rintro (rfl | rfl | h) <;> tauto
    · tauto
  rw [hW] at hr₂
  have e3 : ∀ u ∈ D, r₂ u = r u := fun u hu => by
    rw [e2 u (Finset.mem_insert_of_mem hu), e1 u hu]
  have l3 : r₂ y < r₂ x := l2 y (Finset.mem_insert_self _ _)
  have l4 : ∀ u ∈ D, r₂ u < r₂ y := fun u hu => by
    rw [e3 u hu, e2 y (Finset.mem_insert_self _ _), ← e1 u hu]; exact l1 u hu
  have hT : W \ {y, x} = D := by ext v; simp only [Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton, hmem]; tauto
  have hzT : z ∈ W \ {y, x} := by rw [hT]; exact hzD
  refine hasFlexibleOrderFrom_of_greatest (r := r₂) (hr := hr₂) (fun v hv => ?_) ?_
  · rcases eq_or_ne v x with rfl | hvx
    · exact le_rfl
    · refine (l2 v ?_).le
      rw [← hW] at hv
      exact (Finset.mem_insert.1 hv).resolve_left hvx
  · refine isFlexible_upper_pair_one (E := OGraph.induce G W r₂ hr₂) (a := y) (b := x) (i := z)
      hy hx ⟨hxy.symm, hy, hx⟩ l3 (fun v hv h1 h2 => l4 v ((hmem v).2 ⟨h1, h2, hv⟩))
      (isFlexible_sub_of_agree h2 e3 hT _) ⟨z, hzT, ⟨hyz.symm, hz, hy⟩, fun h => hxz h.1.symm⟩
      ⟨⟨hzT, Or.inl ⟨hyz.symm, hz, hy⟩⟩, ?_⟩ (Or.inl ⟨hzT, ⟨hyz.symm, hz, hy⟩, fun h => hxz h.1.symm⟩)
    rintro c ⟨hc, -⟩ hcz
    change c ∈ W \ {y, x} at hc
    rw [hT] at hc
    change r₂ c < r₂ z
    rw [e3 c hc, e3 z hzD]
    exact lt_of_le_of_ne (h1 c hc) fun e => hcz (hr hc hzD e)

/-- In a connected graph with three vertices two non-adjacent vertices are leaves. -/
theorem conn_three (hK : Conn G K) (h3 : K.card = 3) {p q : V} (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q)
    (hn : ¬ G.Adj p q) : ∃ m ∈ K, m ≠ p ∧ m ≠ q ∧ (∀ u ∈ K, u = p ∨ u = q ∨ u = m) ∧
      G.Adj p m ∧ G.Adj q m ∧ IsLeafIn G K p ∧ IsLeafIn G K q := by
  obtain ⟨m, hm, hm'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {p, q}) (t := K)
    (by rw [Finset.card_pair hpq]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
  have hKe : ∀ u ∈ K, u = p ∨ u = q ∨ u = m := by
    have : ({p, q, m} : Finset V) = K := Finset.eq_of_subset_of_card_le (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption)
      (by rw [h3, Finset.card_eq_three.2 ⟨p, q, m, hpq, Ne.symm hm'.1, Ne.symm hm'.2, rfl⟩])
    intro u hu
    rw [← this] at hu
    simpa using hu
  have key : ∀ {p q : V}, p ∈ K → q ∈ K → p ≠ q → ¬ G.Adj p q → (∀ u ∈ K, u = p ∨ u = q ∨ u = m) →
      G.Adj p m ∧ IsLeafIn G K p := by
    intro p q hp hq hpq hn hKe
    obtain ⟨a, ha, b, hb, k1, k2, k3⟩ := hK.exists_adj (· = p) hp rfl hq hpq.symm
    have hpm : G.Adj p m := by
      rcases hKe b hb with e | e | e
      · exact absurd e k2
      · exact absurd (k1 ▸ e ▸ k3) hn
      · exact k1 ▸ e ▸ k3
    refine ⟨hpm, m, hm, fun u hu => ⟨fun h => ?_, fun h => h ▸ hpm⟩⟩
    rcases hKe u hu with e | e | e
    · exact absurd e h.ne'
    · exact absurd (e ▸ h) hn
    · exact e
  obtain ⟨k1, k2⟩ := key hp hq hpq hn hKe
  obtain ⟨k3, k4⟩ := key hq hp hpq.symm (fun h => hn h.symm) fun u hu => by have := hKe u hu; tauto
  exact ⟨m, hm, hm'.1, hm'.2, hKe, k1, k3, k2, k4⟩

end Eppdc.Relay
