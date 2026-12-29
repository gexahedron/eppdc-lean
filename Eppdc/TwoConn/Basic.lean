module

public import Eppdc.InductionDefs
public import Eppdc.Joining

/-!
# Connected vertex sets

* `Conn G S`: the subgraph of `G` induced on the finite set `S` is connected, expressed through sets
  closed under neighbours; `conn_iff` is the link with `SimpleGraph.Connected`.
* `IsComp G S C`: `C` is the vertex set of a component of `G[S]`.
* Lemmas on inserting and deleting vertices.
-/

@[expose] public section

namespace Eppdc.TwoConn

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V} {S T C D : Finset V} {a b c v x : V}

/-- The subgraph induced on `S` is connected: `S` is non-empty, and every set that meets `S` and is
closed under neighbours in `S` contains `S`. -/
def Conn (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ X : V → Prop, (∃ a ∈ S, X a) →
    (∀ u ∈ S, X u → ∀ v ∈ S, G.Adj u v → X v) → ∀ v ∈ S, X v

theorem conn_iff : Conn G S ↔ (G.induce (S : Set V)).Connected := by
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    have : Nonempty (S : Set V) := ⟨⟨a, ha⟩⟩
    have hr : ∀ v : (S : Set V), (G.induce (S : Set V)).Reachable ⟨a, ha⟩ v := by
      rintro ⟨v, hv⟩
      obtain ⟨_, h'⟩ := h (fun v => ∃ hv : v ∈ S, (G.induce (S : Set V)).Reachable ⟨a, ha⟩ ⟨v, hv⟩)
        ⟨a, ha, ha, .refl _⟩ (by
          rintro u hu ⟨_, h1⟩ v hv huv
          have h3 : (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
          exact ⟨hv, h1.trans h3.reachable⟩) v hv
      exact h'
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  · intro h
    obtain ⟨a, ha⟩ := h.nonempty
    refine ⟨⟨a, ha⟩, ?_⟩
    rintro X ⟨b, hb, hX⟩ hcl
    exact Joining.forall_of_connected (W := S) h X hb hX hcl

theorem conn_of_connected {A : Set V} (h : (G.induce A).Connected) (e : A = S) : Conn G S := by
  subst e; exact conn_iff.2 h

theorem Conn.connected {A : Set V} (h : Conn G S) (e : A = S) : (G.induce A).Connected := by
  subst e; exact conn_iff.1 h

/-- In a connected set an edge leaves every proper non-empty part. -/
theorem Conn.exists_adj (h : Conn G S) (X : V → Prop) (ha : a ∈ S) (hX : X a) (hb : b ∈ S)
    (hb' : ¬ X b) : ∃ u ∈ S, ∃ v ∈ S, X u ∧ ¬ X v ∧ G.Adj u v := by
  by_contra hc
  push Not at hc
  exact hb' (h.2 X ⟨a, ha, hX⟩ (fun u hu hXu v hv huv => by
    by_contra h'
    exact hc u hu v hv hXu h' huv) b hb)

/-- A set with a vertex adjacent to all others is connected. -/
theorem conn_of_hub (hc : c ∈ S) (h : ∀ v ∈ S, v ≠ c → G.Adj c v) : Conn G S := by
  refine ⟨⟨c, hc⟩, ?_⟩
  rintro X ⟨a, ha, hX⟩ hcl v hv
  have h1 : X c := by
    by_cases e : a = c
    · exact e ▸ hX
    · exact hcl a ha hX c hc (h a ha e).symm
  by_cases e : v = c
  · exact e ▸ h1
  · exact hcl c hc h1 v hv (h v hv e)

/-- If every vertex of `S` lies in a connected part of `S` that contains `c`, then `S` is
connected. -/
theorem conn_of_parts (hc : c ∈ S) (h : ∀ v ∈ S, ∃ T ⊆ S, Conn G T ∧ v ∈ T ∧ c ∈ T) : Conn G S := by
  refine ⟨⟨c, hc⟩, ?_⟩
  rintro X ⟨a, ha, hX⟩ hcl v hv
  have key : ∀ T ⊆ S, Conn G T → ∀ u ∈ T, X u → ∀ w ∈ T, X w := fun T hT hT' u hu hXu =>
    hT'.2 X ⟨u, hu, hXu⟩ fun p hp hXp q hq => hcl p (hT hp) hXp q (hT hq)
  obtain ⟨T, hT, h1, h2, h3⟩ := h a ha
  obtain ⟨T', hT', h1', h2', h3'⟩ := h v hv
  exact key T' hT' h1' c h3' (key T hT h1 a h2 hX c h3) v h2'

variable [DecidableEq V]

omit [DecidableEq V] in
theorem conn_singleton (a : V) : Conn G {a} :=
  conn_of_hub (Finset.mem_singleton_self a) fun _ hv h => absurd (Finset.mem_singleton.1 hv) h

/-- Adding a vertex with a neighbour. -/
theorem Conn.insert (h : Conn G S) (hb : b ∈ S) (hab : G.Adj a b) : Conn G (insert a S) := by
  refine ⟨⟨a, Finset.mem_insert_self _ _⟩, ?_⟩
  rintro X ⟨c, hc, hX⟩ hcl
  have hb' : b ∈ Insert.insert a S := Finset.mem_insert_of_mem hb
  have ha' := Finset.mem_insert_self a S
  have h1 : X b := by
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hcl _ ha' hX b hb' hab
    · exact h.2 X ⟨c, hc, hX⟩ (fun u hu hXu v hv => hcl u (Finset.mem_insert_of_mem hu) hXu v
        (Finset.mem_insert_of_mem hv)) b hb
  intro v hv
  rcases Finset.mem_insert.1 hv with rfl | hv
  · exact hcl b hb' h1 _ ha' hab.symm
  · exact h.2 X ⟨b, hb, h1⟩ (fun u hu hXu v hv => hcl u (Finset.mem_insert_of_mem hu) hXu v
        (Finset.mem_insert_of_mem hv)) v hv

/-- Deleting a vertex `a` all of whose neighbours are equal or adjacent to `c`. -/
theorem Conn.erase (h : Conn G S) (hc : c ∈ S) (hca : c ≠ a)
    (hn : ∀ v ∈ S, G.Adj a v → v = c ∨ G.Adj v c) : Conn G (S.erase a) := by
  refine ⟨⟨c, Finset.mem_erase.2 ⟨hca, hc⟩⟩, ?_⟩
  rintro X ⟨b, hb, hX⟩ hcl v hv
  have hv' := Finset.mem_erase.1 hv
  have hb' := Finset.mem_erase.1 hb
  have hce := Finset.mem_erase.2 ⟨hca, hc⟩
  have := h.2 (fun v => (v ≠ a ∧ X v) ∨ (v = a ∧ X c)) ⟨b, hb'.2, Or.inl ⟨hb'.1, hX⟩⟩ (by
    rintro u hu (⟨h1, h2⟩ | ⟨rfl, h2⟩) v hv huv
    · by_cases e : v = a
      · subst e
        refine Or.inr ⟨rfl, ?_⟩
        rcases hn u hu huv.symm with rfl | h3
        · exact h2
        · exact hcl u (Finset.mem_erase.2 ⟨h1, hu⟩) h2 c hce h3
      · exact Or.inl ⟨e, hcl u (Finset.mem_erase.2 ⟨h1, hu⟩) h2 v (Finset.mem_erase.2 ⟨e, hv⟩) huv⟩
    · refine Or.inl ⟨huv.ne', ?_⟩
      rcases hn v hv huv with rfl | h3
      · exact h2
      · exact hcl c hce h2 v (Finset.mem_erase.2 ⟨huv.ne', hv⟩) h3.symm) v hv'.2
  rcases this with h1 | h1
  · exact h1.2
  · exact absurd h1.1 hv'.1

/-! ### Components -/

/-- `C` is the vertex set of a component of the graph induced on `S`. -/
structure IsComp (G : SimpleGraph V) (S C : Finset V) : Prop where
  sub : C ⊆ S
  conn : Conn G C
  closed : ∀ u ∈ C, ∀ v ∈ S, G.Adj u v → v ∈ C

omit [DecidableEq V] in
/-- A connected part of `S` that meets a component is contained in it. -/
theorem IsComp.subset (hC : IsComp G S C) (hT : T ⊆ S) (h : Conn G T) (ha : a ∈ T) (ha' : a ∈ C) :
    T ⊆ C := fun v hv =>
  h.2 (· ∈ C) ⟨a, ha, ha'⟩ (fun u _ hu' v hv huv => hC.closed u hu' v (hT hv) huv) v hv

omit [DecidableEq V] in
theorem IsComp.eq_of_mem (hC : IsComp G S C) (hD : IsComp G S D) (ha : a ∈ C) (ha' : a ∈ D) :
    C = D :=
  (hD.subset hC.sub hC.conn ha ha').antisymm (hC.subset hD.sub hD.conn ha' ha)

omit [DecidableEq V] in
theorem IsComp.eq_of_conn (hC : IsComp G S C) (h : Conn G S) : C = S := by
  obtain ⟨a, ha⟩ := hC.conn.1
  exact hC.sub.antisymm (hC.subset subset_rfl h (hC.sub ha) ha)

/-- Every connected part lies in a component. -/
theorem exists_comp (hT : T ⊆ S) (h : Conn G T) : ∃ C, IsComp G S C ∧ T ⊆ C := by
  classical
  obtain ⟨C, hC, hmax⟩ := (S.powerset.filter fun C => Conn G C ∧ T ⊆ C).exists_max_image
    Finset.card ⟨T, by simp [hT, h]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hC hmax
  refine ⟨C, ⟨hC.1, hC.2.1, fun u hu v hv huv => ?_⟩, hC.2.2⟩
  by_contra hvC
  have := hmax (insert v C) ⟨Finset.insert_subset hv hC.1, hC.2.1.insert hu huv.symm,
    hC.2.2.trans (Finset.subset_insert _ _)⟩
  rw [Finset.card_insert_of_notMem hvC] at this
  omega

theorem exists_comp_mem (ha : a ∈ S) : ∃ C, IsComp G S C ∧ a ∈ C := by
  obtain ⟨C, hC, h⟩ := exists_comp (G := G) (Finset.singleton_subset_iff.2 ha) (conn_singleton a)
  exact ⟨C, hC, h (Finset.mem_singleton_self a)⟩

/-- A disconnected set has a component that avoids a given connected part. -/
theorem exists_comp_disjoint (hT : T ⊆ S) (h : Conn G T) (hS : ¬ Conn G S) :
    ∃ C, IsComp G S C ∧ ∀ v ∈ C, v ∉ T := by
  obtain ⟨D, hD, hTD⟩ := exists_comp hT h
  obtain ⟨v, hv, hvD⟩ : ∃ v ∈ S, v ∉ D := by
    by_contra hc
    push Not at hc
    exact hS (hD.sub.antisymm hc ▸ hD.conn)
  obtain ⟨C, hC, hvC⟩ := exists_comp_mem (G := G) hv
  exact ⟨C, hC, fun u hu hu' => hvD (hC.eq_of_mem hD hu (hTD hu') ▸ hvC)⟩

/-- If all components of `S` contain `c`, then `S` is connected. -/
theorem conn_of_comps (hc : c ∈ S) (h : ∀ C, IsComp G S C → c ∈ C) : Conn G S :=
  conn_of_parts hc fun v hv => by
    obtain ⟨C, hC, hvC⟩ := exists_comp_mem (G := G) hv
    exact ⟨C, hC.sub, hC.conn, hvC, h C hC⟩

/-- If `S` is connected, then every component of `S - a` contains a neighbour of `a`. -/
theorem IsComp.exists_adj (h : Conn G S) (ha : a ∈ S) (hC : IsComp G (S.erase a) C) :
    ∃ v ∈ C, G.Adj a v := by
  obtain ⟨b, hb⟩ := hC.conn.1
  obtain ⟨u, hu, v, hv, h1, h2, h3⟩ := h.exists_adj (· ∈ C) (Finset.mem_of_mem_erase (hC.sub hb)) hb
    ha fun h' => Finset.notMem_erase a S (hC.sub h')
  by_cases e : v = a
  · exact ⟨u, h1, e ▸ h3.symm⟩
  · exact absurd (hC.closed u h1 v (Finset.mem_erase.2 ⟨e, hv⟩) h3) h2

/-! ### Non-separating mixed edges -/

/-- **Lemma `ind:nonsep`.**  Let `H` be a `2`-connected graph (here: at least three vertices, and no
cut vertex) whose vertex set is the disjoint union of non-empty sets `Y` and `Z`.  Then there are
adjacent `y ∈ Y` and `z ∈ Z` such that `H - {y, z}` is connected. -/
theorem exists_nonseparating_edge {H Y Z : Finset V} (h3 : 3 ≤ H.card) (hH : Conn G H)
    (h2 : ∀ v ∈ H, Conn G (H.erase v)) (hYZ : Y ∪ Z = H) (hd : Disjoint Y Z) (hY : Y.Nonempty)
    (hZ : Z.Nonempty) :
    ∃ y ∈ Y, ∃ z ∈ Z, G.Adj y z ∧ Conn G ((H.erase y).erase z) := by
  by_contra hcon
  push Not at hcon
  have hmem : ∀ v, v ∈ H ↔ v ∈ Y ∨ v ∈ Z := fun v => by rw [← hYZ, Finset.mem_union]
  have hnot : ∀ v, v ∈ Y → v ∉ Z := fun v h => Finset.disjoint_left.1 hd h
  let Mix : V → V → Prop := fun a b => (a ∈ Y ∧ b ∈ Z) ∨ (a ∈ Z ∧ b ∈ Y)
  have hsep : ∀ a b, Mix a b → G.Adj a b → ¬ Conn G ((H.erase a).erase b) := by
    rintro a b (⟨h1, h2⟩ | ⟨h1, h2⟩) hab
    · exact hcon a h1 b h2 hab
    · rw [Finset.erase_right_comm]; exact hcon b h2 a h1 hab.symm
  have hMH : ∀ {a b}, Mix a b → a ∈ H ∧ b ∈ H := by
    rintro a b (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨(hmem a).2 (Or.inl h1), (hmem b).2 (Or.inr h2)⟩
    · exact ⟨(hmem a).2 (Or.inr h1), (hmem b).2 (Or.inl h2)⟩
  -- every component of `H - {a, b}` contains neighbours of `a` and of `b`
  have hnb : ∀ a b, a ∈ H → b ∈ H → a ≠ b → ∀ C, IsComp G ((H.erase a).erase b) C →
      (∃ v ∈ C, G.Adj a v) ∧ ∃ v ∈ C, G.Adj b v := by
    intro a b ha hb hab C hC
    refine ⟨IsComp.exists_adj (h2 b hb) (Finset.mem_erase.2 ⟨hab, ha⟩)
      (by rwa [Finset.erase_right_comm]),
      IsComp.exists_adj (h2 a ha) (Finset.mem_erase.2 ⟨hab.symm, hb⟩) hC⟩
  have main : ∀ n, ∀ a b, Mix a b → G.Adj a b → ∀ C, IsComp G ((H.erase a).erase b) C →
      C.card = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a b hM hab C hC hn
    obtain ⟨ha, hb⟩ := hMH hM
    have hCH : ∀ v ∈ C, v ≠ a ∧ v ≠ b ∧ v ∈ H := fun v hv => by
      have := hC.sub hv
      simp only [Finset.mem_erase] at this
      tauto
    -- the components other than `C`
    have hother : ∀ v ∈ H, v ∉ C → v ≠ a → v ≠ b → ∃ D, Conn G D ∧ v ∈ D ∧
        (∀ u ∈ D, u ∈ H ∧ u ∉ C ∧ u ≠ a ∧ u ≠ b) ∧ (∃ u ∈ D, G.Adj a u) ∧ ∃ u ∈ D, G.Adj b u := by
      intro v hv hvC hva hvb
      obtain ⟨D, hD, hvD⟩ := exists_comp_mem (G := G) (S := (H.erase a).erase b) (a := v)
        (by simp [hva, hvb, hv])
      obtain ⟨h4, h5⟩ := hnb a b ha hb hab.ne D hD
      refine ⟨D, hD.conn, hvD, fun u hu => ?_, h4, h5⟩
      have := hD.sub hu
      simp only [Finset.mem_erase] at this
      exact ⟨this.2.2, fun h' => hvC (hC.eq_of_mem hD h' hu ▸ hvD), this.2.1, this.1⟩
    by_cases hmix : ∃ c ∈ C, ∃ d ∈ C, Mix c d ∧ G.Adj c d
    · obtain ⟨c, hc, d, hd', hcd, hadj⟩ := hmix
      have hO : Conn G (H \ C) := by
        have haO : a ∈ H \ C := Finset.mem_sdiff.2 ⟨ha, fun h => (hCH a h).1 rfl⟩
        have hbO : b ∈ H \ C := Finset.mem_sdiff.2 ⟨hb, fun h => (hCH b h).2.1 rfl⟩
        refine conn_of_parts haO fun v hv => ?_
        obtain ⟨hvH, hvC⟩ := Finset.mem_sdiff.1 hv
        by_cases hva : v = a
        · exact ⟨{a}, by simpa using haO, conn_singleton a, by simp [hva], by simp⟩
        by_cases hvb : v = b
        · refine ⟨insert a {b}, ?_, (conn_singleton b).insert (by simp) hab, by simp [hvb], by simp⟩
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        obtain ⟨D, hD, hvD, h4, ⟨u, hu, hau⟩, -⟩ := hother v hvH hvC hva hvb
        refine ⟨insert a D, Finset.insert_subset haO fun u hu => ?_, hD.insert hu hau,
          Finset.mem_insert_of_mem hvD, Finset.mem_insert_self _ _⟩
        exact Finset.mem_sdiff.2 ⟨(h4 u hu).1, (h4 u hu).2.1⟩
      obtain ⟨C', hC', hdis⟩ := exists_comp_disjoint (S := (H.erase c).erase d) (fun v hv => by
        obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 hv
        exact Finset.mem_erase.2 ⟨fun e => h5 (e ▸ hd'), Finset.mem_erase.2
          ⟨fun e => h5 (e ▸ hc), h4⟩⟩) hO (hsep c d hcd hadj)
      have hsub : C' ⊆ C.erase c := fun v hv => by
        have h4 := hC'.sub hv
        have h5 := hdis v hv
        simp only [Finset.mem_erase, Finset.mem_sdiff, not_and, not_not] at h4 h5 ⊢
        exact ⟨h4.2.1, h5 h4.2.2⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hc] at this
      have := Finset.card_pos.2 ⟨c, hc⟩
      exact ih C'.card (by omega) c d hcd hadj C' hC' rfl
    · push Not at hmix
      -- `C` is contained in `Y` or in `Z`
      have hone : (∀ v ∈ C, v ∈ Y) ∨ ∀ v ∈ C, v ∈ Z := by
        obtain ⟨c₀, hc₀⟩ := hC.conn.1
        rcases (hmem c₀).1 (hCH c₀ hc₀).2.2 with h4 | h4
        · refine Or.inl (hC.conn.2 (· ∈ Y) ⟨c₀, hc₀, h4⟩ fun u hu hu' v hv huv => ?_)
          rcases (hmem v).1 (hCH v hv).2.2 with h5 | h5
          · exact h5
          · exact absurd huv (hmix u hu v hv (Or.inl ⟨hu', h5⟩))
        · refine Or.inr (hC.conn.2 (· ∈ Z) ⟨c₀, hc₀, h4⟩ fun u hu hu' v hv huv => ?_)
          rcases (hmem v).1 (hCH v hv).2.2 with h5 | h5
          · exact absurd huv (hmix u hu v hv (Or.inr ⟨hu', h5⟩))
          · exact h5
      have key : ∀ s s' : V, (s = a ∧ s' = b ∨ s = b ∧ s' = a) → (∀ v ∈ C, Mix s v) → False := by
        intro s s' hss hs
        have h6 : s ∈ H ∧ s' ∈ H ∧ s ≠ s' ∧ (∃ v ∈ C, G.Adj s v) ∧ (∀ v, v ∉ C → v ≠ s → v ≠ s' →
            v ∈ H → ∃ D, Conn G D ∧ v ∈ D ∧ (∀ u ∈ D, u ∈ H ∧ u ∉ C ∧ u ≠ s) ∧ ∃ u ∈ D, G.Adj s' u)
            ∧ s ∉ C ∧ s' ∉ C := by
          obtain ⟨h7, h8⟩ := hnb a b ha hb hab.ne C hC
          have h9 : a ∉ C := fun h => (hCH a h).1 rfl
          have h10 : b ∉ C := fun h => (hCH b h).2.1 rfl
          rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨ha, hb, hab.ne, h7, fun v h1 h2 h3 h4 => ?_, h9, h10⟩
            obtain ⟨D, k1, k2, k3, k4, k5⟩ := hother v h4 h1 h2 h3
            exact ⟨D, k1, k2, fun u hu => ⟨(k3 u hu).1, (k3 u hu).2.1, (k3 u hu).2.2.1⟩, k5⟩
          · refine ⟨hb, ha, hab.ne', h8, fun v h1 h2 h3 h4 => ?_, h10, h9⟩
            obtain ⟨D, k1, k2, k3, k4, k5⟩ := hother v h4 h1 h3 h2
            exact ⟨D, k1, k2, fun u hu => ⟨(k3 u hu).1, (k3 u hu).2.1, (k3 u hu).2.2.2⟩, k4⟩
        obtain ⟨hsH, hs'H, hne, ⟨c, hc, hsc⟩, hoth, hsC, hs'C⟩ := h6
        have hO : Conn G ((H \ C).erase s) := by
          have hO' : s' ∈ (H \ C).erase s := by simp [hne.symm, hs'H, hs'C]
          refine conn_of_parts hO' fun v hv => ?_
          simp only [Finset.mem_erase, Finset.mem_sdiff] at hv
          by_cases e : v = s'
          · exact ⟨{s'}, by simpa using hO', conn_singleton s', by simp [e], by simp⟩
          obtain ⟨D, k1, k2, k3, u, hu, hu'⟩ := hoth v hv.2.2 hv.1 e hv.2.1
          refine ⟨insert s' D, Finset.insert_subset hO' fun w hw => ?_, k1.insert hu hu',
            Finset.mem_insert_of_mem k2, Finset.mem_insert_self _ _⟩
          have := k3 w hw
          simp only [Finset.mem_erase, Finset.mem_sdiff]; tauto
        obtain ⟨C', hC', hdis⟩ := exists_comp_disjoint (S := (H.erase s).erase c) (fun v hv => by
          simp only [Finset.mem_erase, Finset.mem_sdiff] at hv ⊢
          exact ⟨fun e => hv.2.2 (e ▸ hc), hv.1, hv.2.1⟩) hO (hsep s c (hs c hc) hsc)
        have hsub : C' ⊆ C.erase c := fun v hv => by
          have h4 := hC'.sub hv
          have h5 := hdis v hv
          simp only [Finset.mem_erase, Finset.mem_sdiff, not_and, not_not] at h4 h5 ⊢
          exact ⟨h4.1, h5 h4.2.1 h4.2.2⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hc] at this
        have := Finset.card_pos.2 ⟨c, hc⟩
        exact ih C'.card (by omega) s c (hs c hc) hsc C' hC' rfl
      rcases hM with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rcases hone with h6 | h6
      · exact key b a (Or.inr ⟨rfl, rfl⟩) fun v hv => Or.inr ⟨h5, h6 v hv⟩
      · exact key a b (Or.inl ⟨rfl, rfl⟩) fun v hv => Or.inl ⟨h4, h6 v hv⟩
      · exact key a b (Or.inl ⟨rfl, rfl⟩) fun v hv => Or.inr ⟨h4, h6 v hv⟩
      · exact key b a (Or.inr ⟨rfl, rfl⟩) fun v hv => Or.inl ⟨h5, h6 v hv⟩
  -- there is a mixed edge
  obtain ⟨y₀, hy₀⟩ := hY
  obtain ⟨z₀, hz₀⟩ := hZ
  obtain ⟨y, hy, z, hz, h4, h5, h6⟩ := hH.exists_adj (· ∈ Y) ((hmem y₀).2 (Or.inl hy₀)) hy₀
    ((hmem z₀).2 (Or.inr hz₀)) fun h => hnot _ h hz₀
  have h7 := ((hmem z).1 hz).resolve_left h5
  obtain ⟨v, hv⟩ : ((H.erase y).erase z).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h6.ne', hz⟩),
      Finset.card_erase_of_mem hy]
    omega
  obtain ⟨C, hC, -⟩ := exists_comp_mem (G := G) hv
  exact main _ y z (Or.inl ⟨h4, h7⟩) h6 C hC rfl

end Eppdc.TwoConn
