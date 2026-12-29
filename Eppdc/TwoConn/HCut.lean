module

public import Eppdc.TwoConn.Eight

/-!
# Deletion creating a cut vertex (Lemma `ind:Hcut`)

Blocks are not used.  An end block `B` with cut vertex `c` is given as `insert c B'`, where `B'` is a
component of `H - c` such that `insert c B'` has no cut vertex (`exists_endBlock`).

* `hasFlexibleOrderFrom_of_noncut`: a non-cut vertex of `H` in `Y` has a neighbour in `Z`.
* `split_facts`: the sets `K_y = H \ D_y`.
* `attach_or_triangle`: some `K_y` is not a triangle and `|D_y| ≥ 4`.
* `triangle_adj`: `a, b ∈ Y` for a triangle `K_y = {y, a, b}`.
* `hasFlexibleOrderFrom_Hcut`: Lemma `ind:Hcut`.
-/

@[expose] public section

namespace Eppdc.TwoConn

open SimpleGraph Joining

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W H D : Finset V} {x y : V}

/-- An end block that avoids a non-cut vertex `y`: there are a cut vertex `c ≠ y` of `H` and a
component `B` of `H - c` with `y ∉ B` such that the graph induced on `B ∪ {c}` has no cut vertex. -/
theorem exists_endBlock {c₀ : V} (hc₀ : c₀ ∈ H) (hcut : ¬ Conn G (H.erase c₀)) (hy : y ∈ H)
    (hyc : Conn G (H.erase y)) :
    ∃ c ∈ H, c ≠ y ∧ ∃ B, IsComp G (H.erase c) B ∧ y ∉ B ∧
      ∀ z ∈ insert c B, Conn G ((insert c B).erase z) := by
  have main : ∀ n, ∀ c ∈ H, ¬ Conn G (H.erase c) → ∀ B, IsComp G (H.erase c) B → y ∉ B →
      B.card = n → ∃ c ∈ H, c ≠ y ∧ ∃ B, IsComp G (H.erase c) B ∧ y ∉ B ∧
        ∀ z ∈ insert c B, Conn G ((insert c B).erase z) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro c hc hcc B hB hyB hn
    have hcy : c ≠ y := by rintro rfl; exact hcc hyc
    have hcB : c ∉ B := fun h => Finset.notMem_erase c H (hB.sub h)
    by_cases hall : ∀ z ∈ insert c B, Conn G ((insert c B).erase z)
    · exact ⟨c, hc, hcy, B, hB, hyB, hall⟩
    push Not at hall
    obtain ⟨z, hz, hzn⟩ := hall
    have hzc : z ≠ c := by
      rintro rfl
      rw [Finset.erase_insert hcB] at hzn
      exact hzn hB.conn
    have hzB : z ∈ B := (Finset.mem_insert.1 hz).resolve_left hzc
    have hcm : c ∈ (insert c B).erase z := Finset.mem_erase.2 ⟨hzc.symm, Finset.mem_insert_self _ _⟩
    obtain ⟨C, hC, hdis⟩ := exists_comp_disjoint (Finset.singleton_subset_iff.2 hcm)
      (conn_singleton (G := G) c) hzn
    have hcC : c ∉ C := fun h => hdis c h (Finset.mem_singleton_self c)
    have hCB : C ⊆ B.erase z := fun v hv => by
      have h1 := Finset.mem_erase.1 (hC.sub hv)
      exact Finset.mem_erase.2 ⟨h1.1, (Finset.mem_insert.1 h1.2).resolve_left
        fun e => hcC (e ▸ hv)⟩
    have hC' : IsComp G (H.erase z) C := by
      refine ⟨fun v hv => ?_, hC.conn, fun u hu v hv huv => ?_⟩
      · have h1 := Finset.mem_erase.1 (hCB hv)
        exact Finset.mem_erase.2 ⟨h1.1, Finset.mem_of_mem_erase (hB.sub h1.2)⟩
      · have h1 := Finset.mem_erase.1 hv
        refine hC.closed u hu v (Finset.mem_erase.2 ⟨h1.1, ?_⟩) huv
        by_cases e : v = c
        · exact e ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hB.closed u (Finset.mem_of_mem_erase (hCB hu)) v
            (Finset.mem_erase.2 ⟨e, h1.2⟩) huv)
    have hcard := Finset.card_le_card hCB
    rw [Finset.card_erase_of_mem hzB] at hcard
    have := Finset.card_pos.2 ⟨z, hzB⟩
    refine ih C.card (by omega) z (Finset.mem_of_mem_erase (hB.sub hzB)) (fun h => ?_) C hC'
      (fun h => hyB (Finset.mem_of_mem_erase (hCB h))) rfl
    have := hC'.eq_of_conn h
    exact hcC (this ▸ Finset.mem_erase.2 ⟨hzc.symm, hc⟩)
  obtain ⟨B, hB, hdis⟩ := exists_comp_disjoint (S := H.erase c₀) (T := {y})
    (Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨by rintro rfl; exact hcut hyc, hy⟩))
    (conn_singleton (G := G) y) hcut
  exact main _ c₀ hc₀ hcut B hB (fun h => hdis y h (Finset.mem_singleton_self y)) rfl

/-- The first case of the proof of `ind:Hcut`: a non-cut vertex `y ∈ Y` of `H` has a neighbour in
`Z`. -/
theorem hasFlexibleOrderFrom_of_noncut (ih : RootBelow.{u} W.card) (h7 : 7 ≤ W.card) (hx : x ∈ W)
    (h2 : ∀ v ∈ W, Conn G (W.erase v)) {c₀ : V} (hc₀ : c₀ ∈ W.erase x)
    (hcut : ¬ Conn G ((W.erase x).erase c₀)) (hy : y ∈ W.erase x) (hxy : G.Adj x y)
    (hyc : Conn G ((W.erase x).erase y)) (hyZ : ∃ v ∈ W.erase x, ¬ G.Adj x v ∧ G.Adj y v) :
    HasFlexibleOrderFrom G W x := by
  obtain ⟨c, hc, hcy, B, hB, hyB, hB2⟩ := exists_endBlock hc₀ hcut hy hyc
  have hH := h2 x hx
  obtain ⟨H, hHdef⟩ : ∃ H, H = W.erase x := ⟨_, rfl⟩
  have hcard : H.card = W.card - 1 := by rw [hHdef, Finset.card_erase_of_mem hx]
  have hHW : ∀ v ∈ H, v ∈ W := fun v hv => Finset.mem_of_mem_erase (hHdef ▸ hv)
  have hxH : x ∉ H := hHdef ▸ Finset.notMem_erase x W
  have append := fun {y z : V} => hasFlexibleOrderFrom_append_pair (G := G) (y := y) (z := z) ih h7
    hx
  rw [← hHdef] at hc hy hyc hyZ hB hH append
  have hBH : ∀ v ∈ B, v ≠ c ∧ v ∈ H := fun v hv => Finset.mem_erase.1 (hB.sub hv)
  have hcB : c ∉ B := fun h => (hBH c h).1 rfl
  -- the neighbours of inner vertices lie in the block
  have hin : ∀ v ∈ B, ∀ u ∈ H, G.Adj v u → u ∈ insert c B := fun v hv u hu huv => by
    by_cases e : u = c
    · exact e ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hB.closed v hv u (Finset.mem_erase.2 ⟨e, hu⟩) huv)
  have hyB' : y ∉ insert c B := fun h => (Finset.mem_insert.1 h).elim (fun e => hcy e.symm) hyB
  -- an inner vertex in `Y`
  obtain ⟨z, hz, hxz⟩ : ∃ z ∈ B, G.Adj x z := by
    obtain ⟨b, hb⟩ := hB.conn.1
    obtain ⟨u, hu, v, hv, k1, k2, k3⟩ := (h2 c (hHW c hc)).exists_adj (· ∈ B)
      (Finset.mem_erase.2 ⟨(hBH b hb).1, hHW b (hBH b hb).2⟩) hb
      (Finset.mem_erase.2 ⟨(ne_of_mem_of_not_mem hc hxH).symm, hx⟩) fun h => hxH (hBH x h).2
    obtain ⟨k4, k5⟩ := Finset.mem_erase.1 hv
    by_cases e : v = x
    · exact ⟨u, k1, e ▸ k3.symm⟩
    · refine absurd (hB.closed u k1 v (Finset.mem_erase.2 ⟨k4, ?_⟩) k3) k2
      rw [hHdef]; exact Finset.mem_erase.2 ⟨e, k5⟩
  have hzH := (hBH z hz).2
  have hzc := (hBH z hz).1
  have hyz : y ≠ z := fun e => hyB (e ▸ hz)
  have hnzy : ¬ G.Adj z y := fun h => hyB' (hin z hz y hy h)
  have hBz := hB2 z (Finset.mem_insert_of_mem hz)
  have hR : Conn G ((H.erase y).erase z) := by
    have hcT : c ∈ (H.erase y).erase z :=
      Finset.mem_erase.2 ⟨hzc.symm, Finset.mem_erase.2 ⟨hcy, hc⟩⟩
    refine conn_of_comps hcT fun C hC => ?_
    by_cases hm : ∃ v ∈ C, v ∈ insert c B
    · obtain ⟨v, hv, hvB⟩ := hm
      have hvz := (Finset.mem_erase.1 (hC.sub hv)).1
      refine hC.subset (fun u hu => ?_) hBz (Finset.mem_erase.2 ⟨hvz, hvB⟩) hv
        (Finset.mem_erase.2 ⟨hzc.symm, Finset.mem_insert_self _ _⟩)
      obtain ⟨k1, k2⟩ := Finset.mem_erase.1 hu
      refine Finset.mem_erase.2 ⟨k1, Finset.mem_erase.2 ⟨fun e => hyB' (e ▸ k2), ?_⟩⟩
      rcases Finset.mem_insert.1 k2 with e | k2
      · exact e ▸ hc
      · exact (hBH u k2).2
    · push Not at hm
      have hC' : IsComp G (H.erase y) C := by
        refine ⟨hC.sub.trans (Finset.erase_subset _ _), hC.conn, fun u hu v hv huv => ?_⟩
        refine hC.closed u hu v (Finset.mem_erase.2 ⟨?_, hv⟩) huv
        rintro rfl
        have := Finset.mem_erase.1 (hC.sub hu)
        exact hm u hu (hin v hz u (Finset.mem_of_mem_erase this.2) huv.symm)
      rw [hC'.eq_of_conn hyc]
      exact Finset.mem_erase.2 ⟨hcy, hc⟩
  by_cases hzn : ∃ v ∈ H, v ≠ y ∧ v ≠ z ∧ ¬ G.Adj z v
  · exact append (hHW y hy) (hHW z hzH) hxy hxz hyz (fun h => hnzy h.symm) hyc hR hzn hyZ
  push Not at hzn
  -- now `H = B ∪ {c, y}`, and `y` is a leaf at `c`
  have hHB : ∀ v ∈ H, v ≠ y → v ∈ insert c B := fun v hv hvy => by
    by_cases e : v = z
    · exact Finset.mem_insert_of_mem (e ▸ hz)
    · exact hin z hz v hv (hzn v hv hvy e)
  have hleaf : ∀ v ∈ H, G.Adj y v → v = c := fun v hv hyv =>
    (Finset.mem_insert.1 (hHB v hv hyv.ne')).resolve_right fun h => hyB' (hin v h y hy hyv.symm)
  obtain ⟨c', hc', hxc, hyc'⟩ := hyZ
  obtain rfl := hleaf c' hc' hyc'
  have hBc : Conn G (insert c' B) := by
    obtain ⟨v, hv, hcv⟩ := IsComp.exists_adj hH hc hB
    exact hB.conn.insert hv hcv
  obtain ⟨y', hy', z', hz', k1, k2, k3⟩ := hBc.exists_adj (G.Adj x) (Finset.mem_insert_of_mem hz)
    hxz (Finset.mem_insert_self _ _) hxc
  have hsub : ∀ v ∈ insert c' B, v ∈ H := fun v hv => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hc
    · exact (hBH v hv).2
  have hy'c : y' ≠ c' := by rintro rfl; exact hxc k1
  have hy'y : y' ≠ y := fun e => hyB' (e ▸ hy')
  have e1 : (H.erase y').erase y = (insert c' B).erase y' := by
    ext v
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, hHB v h3 h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun e => hyB' (e ▸ h2), h1, hsub v h2⟩
  have hBy' := hB2 y' hy'
  have e2 : insert y ((insert c' B).erase y') = H.erase y' := by
    rw [← e1, Finset.insert_erase (Finset.mem_erase.2 ⟨hy'y.symm, hy⟩)]
  refine append (y := y') (z := y) (hHW y' (hsub y' hy')) (hHW y hy) k1 hxy hy'y
    (fun h => hy'c (hleaf y' (hsub y' hy') h.symm)) ?_ (by rwa [e1]) ?_ ⟨z', hsub z' hz', k2, k3⟩
  · rw [← e2]
    exact hBy'.insert (Finset.mem_erase.2 ⟨hy'c.symm, Finset.mem_insert_self _ _⟩) hyc'
  · obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {y', y, c'}) (t := H)
      (by have := Finset.card_le_three (a := y') (b := y) (c := c'); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    exact ⟨v, hv, hv'.1, hv'.2.1, fun h => hv'.2.2 (hleaf v hv h)⟩

/-! ### The sets `K_y` -/

/-- Let `y` be a cut vertex of the connected graph `H`, let `D` be a component of `H - y`, and let
`K_y = H - D`.  Then `K_y` is connected, contains `y` and a further vertex, and all edges between
`K_y` and `D` are incident with `y`. -/
theorem split_facts (hH : Conn G H) (hy : y ∈ H) (hcut : ¬ Conn G (H.erase y))
    (hD : IsComp G (H.erase y) D) :
    y ∈ H \ D ∧ Conn G (H \ D) ∧ 2 ≤ (H \ D).card ∧ (H \ D).card + D.card = H.card ∧
      ∀ k ∈ H \ D, ∀ d ∈ D, G.Adj k d → k = y := by
  have hDH : D ⊆ H := hD.sub.trans (Finset.erase_subset _ _)
  have hyD : y ∉ D := fun h => Finset.notMem_erase y H (hD.sub h)
  have hyK : y ∈ H \ D := Finset.mem_sdiff.2 ⟨hy, hyD⟩
  refine ⟨hyK, conn_of_parts hyK fun v hv => ?_, ?_, Finset.card_sdiff_add_card_eq_card hDH,
    fun k hk d hd hkd => ?_⟩
  · obtain ⟨hvH, hvD⟩ := Finset.mem_sdiff.1 hv
    by_cases e : v = y
    · exact ⟨{y}, by simpa using hyK, conn_singleton y, by simp [e], by simp⟩
    obtain ⟨C, hC, hvC⟩ := exists_comp_mem (G := G) (Finset.mem_erase.2 ⟨e, hvH⟩)
    obtain ⟨u, hu, hyu⟩ := hC.exists_adj hH hy
    refine ⟨insert y C, Finset.insert_subset hyK fun w hw => ?_, hC.conn.insert hu hyu,
      Finset.mem_insert_of_mem hvC, Finset.mem_insert_self _ _⟩
    exact Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase (hC.sub hw), fun h =>
      hvD (hC.eq_of_mem hD hw h ▸ hvC)⟩
  · by_contra hlt
    have h1 : (H \ D) = {y} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.2 hyK) (by rw [Finset.card_singleton]; omega)).symm
    refine hcut ((hD.sub.antisymm fun v hv => ?_) ▸ hD.conn)
    obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hv
    by_contra h4
    exact h2 (Finset.mem_singleton.1 (h1 ▸ Finset.mem_sdiff.2 ⟨h3, h4⟩))
  · by_contra e
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hk
    exact h2 (hD.closed d hd k (Finset.mem_erase.2 ⟨e, h1⟩) hkd.symm)

/-- The set `K` is a triangle with vertices `y, a, b`. -/
structure IsTri (G : SimpleGraph V) (K : Finset V) (y a b : V) : Prop where
  eq : K = {y, a, b}
  ya : G.Adj y a
  yb : G.Adj y b
  ab : G.Adj a b

theorem IsTri.card {K : Finset V} {a b : V} (h : IsTri G K y a b) : K.card = 3 := by
  rw [h.eq]; exact Finset.card_eq_three.2 ⟨y, a, b, h.ya.ne, h.yb.ne, h.ab.ne, rfl⟩

theorem IsTri.symm {K : Finset V} {a b : V} (h : IsTri G K y a b) : IsTri G K y b a :=
  ⟨by rw [h.eq, Finset.pair_comm], h.yb, h.ya, h.ab.symm⟩

/-- A connected set `K` with two or three vertices that is not a triangle, with a new vertex `h` whose
only neighbour in `K` is `y`: a tree in which `h` is a leaf. -/
theorem hasFlexibleOrderFrom_pendant {K : Finset V} {h : V} (hK : Conn G K) (hyK : y ∈ K)
    (hhK : h ∉ K) (hhy : G.Adj h y) (hleaf : ∀ v ∈ K, G.Adj h v → v = y) (h2 : 2 ≤ K.card)
    (h3 : K.card ≤ 3) (hnt : ¬ ∃ a b, IsTri G K y a b) :
    HasFlexibleOrderFrom G (insert h K) h := by
  have hhe : ∀ v ∈ insert h K, G.Adj h v ↔ v = y := by
    intro v hv
    constructor
    · intro hv'
      exact hleaf v ((Finset.mem_insert.1 hv).resolve_left hv'.ne') hv'
    · rintro rfl; exact hhy
  have hc : (insert h K).card = K.card + 1 := Finset.card_insert_of_notMem hhK
  -- a second leaf suffices
  suffices hs : ∃ s ∈ K, s ≠ y ∧ ∃ t ∈ K, ∀ v ∈ K, G.Adj s v ↔ v = t by
    obtain ⟨s, hs, hsy, t, ht, hst⟩ := hs
    have hhs : h ≠ s := fun e => hhK (e ▸ hs)
    have hth : t ≠ h := fun e => hhK (e ▸ ht)
    refine hasFlexibleOrderFrom_small (hK.insert hyK hhy) (by omega) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem hs) hhs ⟨y, Finset.mem_insert_of_mem hyK, hhe⟩
      ⟨t, Finset.mem_insert_of_mem ht, fun v hv => ?_⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact iff_of_false (fun h' => hsy (hleaf s hs h'.symm)) hth.symm
    · exact hst v hv
  obtain ⟨a, ha, hay⟩ := Finset.exists_mem_ne (by omega : 1 < K.card) y
  by_cases h4 : K.card = 2
  · have hKe : K = {y, a} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hay.symm]; omega)).symm
      intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hyK
      · exact Finset.mem_singleton.1 hv ▸ ha
    obtain ⟨u, hu, v, hv, k1, k2, k3⟩ := hK.exists_adj (· = a) ha rfl hyK hay.symm
    have hva : v = y := by
      rw [hKe] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      exact hv.resolve_right k2
    have hay' : G.Adj a y := by rw [← k1, ← hva]; exact k3
    refine ⟨a, ha, hay, y, hyK, fun v hv => ?_⟩
    rw [hKe] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact iff_of_true hay' rfl
    · exact iff_of_false (fun h => h.ne rfl) hay
  · have h5 : K.card = 3 := by omega
    obtain ⟨b, hb, hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {y, a}) (t := K)
      (by rw [Finset.card_pair hay.symm]; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb'
    obtain ⟨hby, hba⟩ := hb'
    have hKe : K = {y, a, b} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by
        rw [Finset.card_eq_three.2 ⟨y, a, b, hay.symm, Ne.symm hby, Ne.symm hba, rfl⟩]
        omega)).symm
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hKm : ∀ v, v ∈ K ↔ v = y ∨ v = a ∨ v = b := fun v => by rw [hKe]; simp
    -- every vertex has a neighbour in `K`
    have hnb : ∀ v ∈ K, ∃ u ∈ K, G.Adj v u := by
      intro v hv
      obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < K.card) v
      obtain ⟨p, hp, q, hq, k1, k2, k3⟩ := hK.exists_adj (· = v) hv rfl hw hwv
      exact ⟨q, hq, k1 ▸ k3⟩
    -- a vertex other than `y` that is not adjacent to one of the two others is a leaf
    have key : ∀ s t n, s ∈ K → t ∈ K → s ≠ y → s ≠ t → s ≠ n → t ≠ n →
        (∀ v ∈ K, v = s ∨ v = t ∨ v = n) → ¬ G.Adj s n →
        ∃ s ∈ K, s ≠ y ∧ ∃ t ∈ K, ∀ v ∈ K, G.Adj s v ↔ v = t := by
      intro s t n hs ht hsy hst hsn htn hall hns
      obtain ⟨u, hu, hsu⟩ := hnb s hs
      have hst' : G.Adj s t := by
        rcases hall u hu with rfl | rfl | rfl
        · exact absurd rfl hsu.ne
        · exact hsu
        · exact absurd hsu hns
      refine ⟨s, hs, hsy, t, ht, fun v hv => ?_⟩
      rcases hall v hv with rfl | rfl | rfl
      · exact iff_of_false (fun h => h.ne rfl) hst
      · exact iff_of_true hst' rfl
      · exact iff_of_false hns htn.symm
    by_cases n1 : G.Adj y a
    · by_cases n2 : G.Adj y b
      · by_cases n3 : G.Adj a b
        · exact absurd ⟨a, b, hKe, n1, n2, n3⟩ hnt
        · exact key a y b ha hyK hay hay (Ne.symm hba) (Ne.symm hby)
            (fun v hv => by have := (hKm v).1 hv; tauto) n3
      · exact key b a y hb ha hby hba hby hay (fun v hv => by have := (hKm v).1 hv; tauto)
          fun h => n2 h.symm
    · exact key a b y ha hb hay (Ne.symm hba) hay hby (fun v hv => by have := (hKm v).1 hv; tauto)
        fun h => n1 h.symm

/-- The third case of the proof of `ind:Hcut`: if `|D_y| ≥ 4`, then `K_y` is a triangle, or `G` has a
flexible order with smallest vertex `x`. -/
theorem attach_or_triangle (ih : RootBelow.{u} W.card) (hx : x ∈ W)
    (hH : Conn G (W.erase x)) (hy : y ∈ W.erase x) (hcut : ¬ Conn G ((W.erase x).erase y))
    (hD : IsComp G ((W.erase x).erase y) D) (h4 : 4 ≤ D.card) (ht : ∃ t ∈ D, G.Adj x t)
    (hw : ∃ w ∈ D, ¬ G.Adj x w) :
    HasFlexibleOrderFrom G W x ∨ ∃ a b, IsTri G (W.erase x \ D) y a b := by
  by_cases hnt : ∃ a b, IsTri G (W.erase x \ D) y a b
  · exact Or.inr hnt
  refine Or.inl ?_
  obtain ⟨hyK, hK, hK2, hKD, hedge⟩ := split_facts hH hy hcut hD
  obtain ⟨d, hd, hyd⟩ := hD.exists_adj hH hy
  have hcard : (W.erase x).card = W.card - 1 := Finset.card_erase_of_mem hx
  have hWp := Finset.card_pos.2 ⟨x, hx⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = W.erase x \ D := ⟨_, rfl⟩
  rw [← hKdef] at hyK hK hK2 hKD hedge hnt
  have hKm : ∀ v, v ∈ K ↔ (v ≠ x ∧ v ∈ W) ∧ v ∉ D := fun v => by
    rw [hKdef, Finset.mem_sdiff, Finset.mem_erase]
  have hDW : ∀ v ∈ D, v ≠ x ∧ v ∈ W := fun v hv =>
    Finset.mem_erase.1 (Finset.mem_of_mem_erase (hD.sub hv))
  have hxD : x ∉ D := fun h => (hDW x h).1 rfl
  have hxK : x ∉ K := fun h => ((hKm x).1 h).1.1 rfl
  obtain ⟨t, htD, hxt⟩ := ht
  obtain ⟨w, hwD, hxw⟩ := hw
  have hcD : (insert x D).card = D.card + 1 := Finset.card_insert_of_notMem hxD
  have h1 : HasFlexibleOrderFrom G (insert x D) x :=
    hasOrder_of_rootBelow ih (hD.conn.insert htD hxt) (by omega) (by omega)
      (Finset.mem_insert_self _ _) (by rw [Finset.erase_insert hxD]; exact hD.conn)
      ⟨w, Finset.mem_insert_of_mem hwD, (hDW w hwD).1, hxw⟩
  have h2 := append_of_forall (R := K) h1 (by
      rw [Finset.disjoint_left]
      intro v hv hv'
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hxK hv'
      · exact ((hKm v).1 hv').2 hv) (Finset.mem_insert_self _ _)
    ⟨d, Finset.mem_insert_of_mem hd, (hDW d hd).1, y, hyK, hyd.symm⟩ (by
      rintro h hh hhx ⟨q, hq, hhq⟩
      have hhD := (Finset.mem_insert.1 hh).resolve_left hhx
      have hhK : h ∉ K := fun h' => ((hKm h).1 h').2 hhD
      have hleaf : ∀ v ∈ K, G.Adj h v → v = y := fun v hv hv' => hedge v hv h hhD hv'.symm
      have hhy : G.Adj h y := hleaf q hq hhq ▸ hhq
      have hcK : (insert h K).card = K.card + 1 := Finset.card_insert_of_notMem hhK
      by_cases h3 : K.card ≤ 3
      · exact hasFlexibleOrderFrom_pendant hK hyK hhK hhy hleaf hK2 h3 hnt
      · obtain ⟨v, hv, hvy⟩ := Finset.exists_mem_ne (by omega : 1 < K.card) y
        exact hasOrder_of_rootBelow ih (hK.insert hyK hhy) (by omega) (by omega)
          (Finset.mem_insert_self _ _) (by rwa [Finset.erase_insert hhK])
          ⟨v, Finset.mem_insert_of_mem hv, fun e => hhK (e ▸ hv), fun h' => hvy (hleaf v hv h')⟩)
  have e : insert x D ∪ K = W := by
    ext v
    rw [Finset.mem_union, Finset.mem_insert, hKm]
    constructor
    · rintro ((rfl | h) | h)
      · exact hx
      · exact (hDW v h).2
      · exact h.1.2
    · intro hv; tauto
  rwa [e] at h2

/-- If `K_y = {y, a, b}` is a triangle and every vertex of `Y` with a neighbour in `Z` is a cut vertex
of `H`, then `a, b ∈ Y`.  Also, `a` has only the neighbours `y` and `b` in `H`. -/
theorem triangle_adj (hH : Conn G (W.erase x)) (hx : x ∈ W) (h2 : ∀ v ∈ W, Conn G (W.erase v))
    (hall : ∀ v ∈ W.erase x, G.Adj x v → (∃ z ∈ W.erase x, ¬ G.Adj x z ∧ G.Adj v z) →
      ¬ Conn G ((W.erase x).erase v))
    (hy : y ∈ W.erase x) (hcut : ¬ Conn G ((W.erase x).erase y))
    (hD : IsComp G ((W.erase x).erase y) D) {a b : V} (hT : IsTri G (W.erase x \ D) y a b) :
    (G.Adj x a ∧ G.Adj x b) ∧ ∀ v ∈ W.erase x, G.Adj a v → v = y ∨ v = b := by
  obtain ⟨-, -, -, -, hedge⟩ := split_facts hH hy hcut hD
  -- the neighbours of `a` in `H`
  have hnb : ∀ a b, IsTri G (W.erase x \ D) y a b → ∀ v ∈ W.erase x, G.Adj a v → v = y ∨ v = b := by
    intro a b hT v hv hav
    have haK : a ∈ W.erase x \ D := by rw [hT.eq]; simp
    have hvD : v ∉ D := fun h => hT.ya.ne' (hedge a haK v h hav)
    have : v ∈ W.erase x \ D := Finset.mem_sdiff.2 ⟨hv, hvD⟩
    rw [hT.eq] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact Or.inl h
    · exact absurd h hav.ne'
    · exact Or.inr h
  have hmem : ∀ a b, IsTri G (W.erase x \ D) y a b → a ∈ W.erase x := fun a b hT =>
    (Finset.mem_sdiff.1 (by rw [hT.eq]; simp : a ∈ W.erase x \ D)).1
  have step : ∀ a b, IsTri G (W.erase x \ D) y a b → G.Adj x a → G.Adj x b := by
    intro a b hT hxa
    by_contra hxb
    refine hall a (hmem a b hT) hxa ⟨b, hmem b a hT.symm, hxb, hT.ab⟩
      (hH.erase hy hT.ya.ne fun v hv hav => ?_)
    rcases hnb a b hT v hv hav with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hT.yb.symm
  refine ⟨?_, hnb a b hT⟩
  by_cases hxa : G.Adj x a
  · exact ⟨hxa, step a b hT hxa⟩
  by_cases hxb : G.Adj x b
  · exact ⟨step b a hT.symm hxb, hxb⟩
  exfalso
  have ha := Finset.mem_erase.1 (hmem a b hT)
  obtain ⟨u, -, v, hv, k1, k2, k3⟩ := (h2 y (Finset.mem_of_mem_erase hy)).exists_adj
    (fun v => v = a ∨ v = b) (Finset.mem_erase.2 ⟨hT.ya.ne', ha.2⟩) (Or.inl rfl)
    (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hy).1.symm, hx⟩) (by
      rintro (e | e)
      · exact ha.1 e.symm
      · exact (Finset.mem_erase.1 (hmem b a hT.symm)).1 e.symm)
  obtain ⟨k4, k5⟩ := Finset.mem_erase.1 hv
  by_cases e : v = x
  · rcases k1 with rfl | rfl
    · exact hxa (e ▸ k3.symm)
    · exact hxb (e ▸ k3.symm)
  · have hvH := Finset.mem_erase.2 ⟨e, k5⟩
    rcases k1 with rfl | rfl
    · rcases hnb _ _ hT v hvH k3 with h | h
      · exact k4 h
      · exact k2 (Or.inr h)
    · rcases hnb _ _ hT.symm v hvH k3 with h | h
      · exact k4 h
      · exact k2 (Or.inl h)

/-- **Lemma `ind:Hcut`.**  If `H = G - x` has a cut vertex, then `G` has a flexible order whose
smallest vertex is `x`. -/
theorem hasFlexibleOrderFrom_Hcut (hpaw : PawRelaxedStatement)
    (ih : RootBelow.{u} W.card) (h7 : 7 ≤ W.card) (hx : x ∈ W)
    (hxn : ∃ v ∈ W, v ≠ x ∧ ¬ G.Adj x v) (h2 : ∀ v ∈ W, Conn G (W.erase v)) {c₀ : V}
    (hc₀ : c₀ ∈ W.erase x) (hcut : ¬ Conn G ((W.erase x).erase c₀)) :
    HasFlexibleOrderFrom G W x := by
  classical
  by_cases hnon : ∃ y ∈ W.erase x, G.Adj x y ∧ Conn G ((W.erase x).erase y) ∧
      ∃ v ∈ W.erase x, ¬ G.Adj x v ∧ G.Adj y v
  · obtain ⟨y, hy, hxy, hyc, hyZ⟩ := hnon
    exact hasFlexibleOrderFrom_of_noncut ih h7 hx h2 hc₀ hcut hy hxy hyc hyZ
  -- every vertex of `Y` with a neighbour in `Z` is a cut vertex
  have hall : ∀ v ∈ W.erase x, G.Adj x v → (∃ z ∈ W.erase x, ¬ G.Adj x z ∧ G.Adj v z) →
      ¬ Conn G ((W.erase x).erase v) := fun v hv hxv hz hc => hnon ⟨v, hv, hxv, hc, hz⟩
  have hH := h2 x hx
  have hcard : (W.erase x).card = W.card - 1 := Finset.card_erase_of_mem hx
  -- the component `Q` of the graph induced on `Z`
  obtain ⟨z₀, hz₀, hz₀x, hxz₀⟩ := hxn
  obtain ⟨Q, hQ, hz₀Q⟩ := exists_comp_mem (G := G) (S := (W.erase x).filter fun v => ¬ G.Adj x v)
    (a := z₀) (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hz₀x, hz₀⟩, hxz₀⟩)
  have hQm : ∀ v ∈ Q, v ∈ W.erase x ∧ ¬ G.Adj x v := fun v hv => Finset.mem_filter.1 (hQ.sub hv)
  -- the set `C` has at least two elements
  have hC : ∀ s ∈ W, s ∉ Q → s ≠ x → ∃ y ∈ W.erase x, y ≠ s ∧ G.Adj x y ∧ ∃ w ∈ Q, G.Adj y w := by
    intro s hs hsQ hsx
    obtain ⟨u, -, v, hv, k1, k2, k3⟩ := (h2 s hs).exists_adj (· ∈ Q)
      (Finset.mem_erase.2 ⟨fun e => hsQ (e ▸ hz₀Q), hz₀⟩) hz₀Q
      (Finset.mem_erase.2 ⟨hsx.symm, hx⟩) fun h => Finset.notMem_erase x W (hQm x h).1
    obtain ⟨k4, k5⟩ := Finset.mem_erase.1 hv
    have hvx : v ≠ x := by rintro rfl; exact (hQm u k1).2 k3.symm
    have hvH := Finset.mem_erase.2 ⟨hvx, k5⟩
    refine ⟨v, hvH, k4, ?_, u, k1, k3.symm⟩
    by_contra h
    exact k2 (hQ.closed u k1 v (Finset.mem_filter.2 ⟨hvH, h⟩) k3)
  obtain ⟨y₀, hy₀, hy₀x, hxy₀⟩ : ∃ y ∈ W, y ≠ x ∧ G.Adj x y := by
    obtain ⟨b, hb, hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {z₀, x}) (t := W)
      (by have := Finset.card_le_two (a := z₀) (b := x); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb'
    obtain ⟨p, hp, q, hq, k1, k2, k3⟩ := (h2 z₀ hz₀).exists_adj (· = x)
      (Finset.mem_erase.2 ⟨hz₀x.symm, hx⟩) rfl (Finset.mem_erase.2 ⟨hb'.1, hb⟩) hb'.2
    exact ⟨q, Finset.mem_of_mem_erase hq, k2, k1 ▸ k3⟩
  obtain ⟨y, hy, -, hxy, hyQ⟩ := hC y₀ hy₀ (fun h => (hQm y₀ h).2 hxy₀) hy₀x
  have hyW := Finset.mem_erase.1 hy
  obtain ⟨t, ht, hty, hxt, htQ⟩ := hC y hyW.2 (fun h => (hQm y h).2 hxy) hyW.1
  have cutOf : ∀ y ∈ W.erase x, G.Adj x y → (∃ w ∈ Q, G.Adj y w) →
      ¬ Conn G ((W.erase x).erase y) := fun y hy hxy ⟨w, hw, hyw⟩ =>
    hall y hy hxy ⟨w, (hQm w hw).1, (hQm w hw).2, hyw⟩
  have compOf : ∀ y ∈ W.erase x, G.Adj x y → ∃ D, IsComp G ((W.erase x).erase y) D ∧ Q ⊆ D :=
    fun y hy hxy => exists_comp (fun v hv => Finset.mem_erase.2
      ⟨fun e => (hQm v hv).2 (e ▸ hxy), (hQm v hv).1⟩) hQ.conn
  have memOf : ∀ y t D, y ∈ W.erase x → y ≠ t → (∃ w ∈ Q, G.Adj y w) →
      IsComp G ((W.erase x).erase t) D → Q ⊆ D → y ∈ D := fun y t D hy hyt ⟨w, hw, hyw⟩ hD hQD =>
    hD.closed w (hQD hw) y (Finset.mem_erase.2 ⟨hyt, hy⟩) hyw.symm
  -- `K_t` is contained in `D_y`
  have subOf : ∀ y t D E, t ∈ W.erase x → t ≠ y → y ∈ W.erase x → (∃ w ∈ Q, G.Adj y w) →
      (∃ w ∈ Q, G.Adj t w) → G.Adj x t → IsComp G ((W.erase x).erase y) D → Q ⊆ D →
      IsComp G ((W.erase x).erase t) E → Q ⊆ E → W.erase x \ E ⊆ D := by
    intro y t D E ht hty hy hyQ htQ hxt hD hQD hE hQE
    obtain ⟨htK, hK, -⟩ := split_facts hH ht (cutOf t ht hxt htQ) hE
    have hyE := memOf y t E hy hty.symm hyQ hE hQE
    refine hD.subset (fun v hv => ?_) hK htK (memOf t y D ht hty htQ hD hQD)
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hv
    exact Finset.mem_erase.2 ⟨fun e => h4 (e ▸ hyE), h3⟩
  have cardOf : ∀ D E, W.erase x \ E ⊆ D → Q ⊆ D → Q ⊆ E →
      (W.erase x \ E).card + Q.card ≤ D.card := by
    intro D E h3 h4 h5
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset h3 h4)
    · rw [Finset.disjoint_left]
      exact fun v hv hv' => (Finset.mem_sdiff.1 hv).2 (h5 hv')
  have hQpos : 0 < Q.card := Finset.card_pos.2 hQ.conn.1
  -- reduction to triangles
  have reduce : ∀ y t D E, y ∈ W.erase x → t ∈ W.erase x → t ≠ y → G.Adj x y → G.Adj x t →
      (∃ w ∈ Q, G.Adj y w) → (∃ w ∈ Q, G.Adj t w) → IsComp G ((W.erase x).erase y) D → Q ⊆ D →
      IsComp G ((W.erase x).erase t) E → Q ⊆ E → (W.erase x \ D).card ≤ (W.erase x \ E).card →
      HasFlexibleOrderFrom G W x ∨
        (∃ a b, IsTri G (W.erase x \ D) y a b) ∧ ∃ p q, IsTri G (W.erase x \ E) t p q := by
    intro y t D E hy ht hty hxy hxt hyQ htQ hD hQD hE hQE hle
    have c1 := cardOf D E (subOf y t D E ht hty hy hyQ htQ hxt hD hQD hE hQE) hQD hQE
    have c2 := cardOf E D (subOf t y E D hy hty.symm ht htQ hyQ hxy hE hQE hD hQD) hQE hQD
    have c3 := (split_facts hH hy (cutOf y hy hxy hyQ) hD).2.2.2.1
    rcases attach_or_triangle ih hx hH hy (cutOf y hy hxy hyQ) hD (by omega)
      ⟨t, memOf t y D ht hty htQ hD hQD, hxt⟩ ⟨z₀, hQD hz₀Q, hxz₀⟩ with h | ⟨a, b, hT⟩
    · exact Or.inl h
    have := hT.card
    rcases attach_or_triangle ih hx hH ht (cutOf t ht hxt htQ) hE (by omega)
      ⟨y, memOf y t E hy hty.symm hyQ hE hQE, hxy⟩ ⟨z₀, hQE hz₀Q, hxz₀⟩ with h | h
    · exact Or.inl h
    · exact Or.inr ⟨⟨a, b, hT⟩, h⟩
  obtain ⟨D, hD, hQD⟩ := compOf y hy hxy
  obtain ⟨E, hE, hQE⟩ := compOf t ht hxt
  have htri : HasFlexibleOrderFrom G W x ∨
      (∃ a b, IsTri G (W.erase x \ D) y a b) ∧ ∃ p q, IsTri G (W.erase x \ E) t p q := by
    rcases le_total (W.erase x \ D).card (W.erase x \ E).card with h | h
    · exact reduce y t D E hy ht hty hxy hxt hyQ htQ hD hQD hE hQE h
    · exact (reduce t y E D ht hy hty.symm hxt hxy htQ hyQ hE hQE hD hQD h).imp_right And.symm
  rcases htri with h | ⟨⟨a, b, hT⟩, p, q, hT'⟩
  · exact h
  -- both sets are triangles
  have cy := cutOf y hy hxy hyQ
  have ct := cutOf t ht hxt htQ
  obtain ⟨⟨hxa, hxb⟩, -⟩ := triangle_adj hH hx h2 hall hy cy hD hT
  obtain ⟨⟨hxp, hxq⟩, -⟩ := triangle_adj hH hx h2 hall ht ct hE hT'
  obtain ⟨-, hqn⟩ := triangle_adj hH hx h2 hall ht ct hE hT'.symm
  obtain ⟨hyK, -, -, c3, hedge⟩ := split_facts hH hy cy hD
  obtain ⟨-, -, -, -, hedge'⟩ := split_facts hH ht ct hE
  have hsub := subOf y t D E ht hty hy hyQ htQ hxt hD hQD hE hQE
  have hyE : y ∈ E := memOf y t E hy hty.symm hyQ hE hQE
  have htD : t ∈ D := memOf t y D ht hty htQ hD hQD
  have c4 := hT.card
  have c5 := hT'.card
  have hKa : a ∈ W.erase x \ D := by rw [hT.eq]; simp
  have hKb : b ∈ W.erase x \ D := by rw [hT.eq]; simp
  have hKp : p ∈ W.erase x \ E := by rw [hT'.eq]; simp
  have hKq : q ∈ W.erase x \ E := by rw [hT'.eq]; simp
  have hpD := hsub hKp
  have hqD := hsub hKq
  have hDW : ∀ v ∈ D, v ∈ W.erase x := fun v hv => Finset.mem_of_mem_erase (hD.sub hv)
  obtain ⟨w, hwQ, hyw⟩ := hyQ
  have hxw := (hQm w hwQ).2
  have hpy : ¬ G.Adj p y := fun h => hT'.ya.ne' (hedge' p hKp y hyE h)
  have hqy : ¬ G.Adj q y := fun h => hT'.yb.ne' (hedge' q hKq y hyE h)
  have hpw : ∀ w ∈ Q, ¬ G.Adj w p := fun w hw h => hT'.ya.ne' (hedge' p hKp w (hQE hw) h.symm)
  have hqw : ∀ w ∈ Q, ¬ G.Adj w q := fun w hw h => hT'.yb.ne' (hedge' q hKq w (hQE hw) h.symm)
  have nQE : ∀ w ∈ Q, ∀ v ∈ W.erase x \ E, w ≠ v := fun w hw v hv e =>
    (Finset.mem_sdiff.1 hv).2 (e ▸ hQE hw)
  have data : CliqueData G W D y a b x q :=
    { mem_iff := fun v => by
        have h3 : v ∈ W.erase x \ D ↔ v = y ∨ v = a ∨ v = b := by rw [hT.eq]; simp
        rw [Finset.mem_sdiff, Finset.mem_erase] at h3
        have h4 : v ∈ D → v ≠ x ∧ v ∈ W := fun h => Finset.mem_erase.1 (hDW v h)
        by_cases e : v = x
        · subst e; simp [hx]
        · tauto
      hy := (Finset.mem_sdiff.1 hyK).2
      ha := (Finset.mem_sdiff.1 hKa).2
      hb := (Finset.mem_sdiff.1 hKb).2
      hx := fun h => Finset.notMem_erase x W (hDW x h)
      ya := hT.ya
      yb := hT.yb
      yx := hxy.symm
      ab := hT.ab
      ax := hxa.symm
      bx := hxb.symm
      mid := fun v hv => ⟨fun h => hT.ya.ne' (hedge a hKa v hv h.symm),
        fun h => hT.yb.ne' (hedge b hKb v hv h.symm)⟩
      excl := ⟨w, hQD hwQ, hyw.symm, fun h => hxw h.symm⟩
      hz := hqD
      zx := hxq.symm
      zy := hqy }
  by_cases h9 : 9 ≤ W.card
  · -- `n ≥ 9`
    refine appendClique data (hasOrder_of_rootBelow ih hD.conn (by omega) (by omega) hqD ?_
      ⟨w, hQD hwQ, nQE w hwQ q hKq, fun h => hqw w hwQ h.symm⟩)
    refine hD.conn.erase htD hT'.yb.ne fun v hv hqv => ?_
    rcases hqn v (hDW v hv) hqv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hT'.ya.symm
  · -- `n = 8`
    have c1 := cardOf D E hsub hQD hQE
    have hQ1 : Q = {w} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hwQ)
      (by rw [Finset.card_singleton]; omega)).symm
    obtain ⟨w', hw', htw⟩ := htQ
    obtain rfl : w' = w := by rw [hQ1] at hw'; exact Finset.mem_singleton.1 hw'
    have hF : ({w', p, t, q} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_eq_three.2 ⟨p, t, q, hT'.ya.ne', hT'.ab.ne,
        hT'.yb.ne, rfl⟩]
      simp [nQE w' hw' p hKp, nQE w' hw' q hKq, htw.ne']
    have hDe : D = {w', p, t, q} := by
      refine (Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by omega)).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hQD hw'
      · exact hpD
      · exact htD
      · exact hqD
    rw [hDe] at data
    exact hasFlexibleOrderFrom_eight hpaw data htw.symm hT'.ya.symm hT'.ab hT'.yb (hpw w' hw')
      (hqw w' hw') (nQE w' hw' p hKp) (nQE w' hw' q hKq) hyw.symm (fun h => hxw h.symm) hxp.symm hpy

end Eppdc.TwoConn
