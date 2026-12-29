module

public import Eppdc.Leaf.Shapes
public import Eppdc.Leaf.Packs
public import Eppdc.Leaf.Universal
public import Eppdc.SmallStatements
public import Mathlib.Tactic.Tauto

/-!
# Components with four vertices (Lemma `ind:four`)

* `append_pair`: Lemma `lem:pair` for two new greatest vertices, when at most one contact is common.
* `four_append`: part (iii), the order of `G - {a₁, a₂}` is extended by `a₁, a₂`.
* `four_unit`: Lemma `ind:four` for graphs with at least seven vertices.  In parts (i) and (ii) the
  component is given as a fully linked unit.
-/

@[expose] public section

namespace Eppdc.Leaf

open Eppdc SimpleGraph Joining Branch TwoConn Pair

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {v x : V} {W C D : Finset V}

/-- Two adjacent vertices `a, b` are appended, in this order, to a flexible order of `D`. -/
theorem append_core {r : V → ℤ} {hr : Set.InjOn r D} (hmin : ∀ u ∈ D, r x ≤ r u) (hx : x ∈ D)
    (hf : IsFlexible (OGraph.induce G D r hr)) {a b : V} (ha : a ∉ D) (hb : b ∉ D)
    (hab : G.Adj a b) (hW : ∀ u, u ∈ W ↔ u = a ∨ u = b ∨ u ∈ D)
    (hea : ∃ c ∈ D, G.Adj c a ∧ ¬ G.Adj c b) {i : V} (hi : i ∈ D) (hic : G.Adj i a ∨ G.Adj i b)
    (himax : ∀ c ∈ D, G.Adj c a ∨ G.Adj c b → c ≠ i → r c < r i)
    (hcase : (G.Adj i a ∧ ¬ G.Adj i b) ∨ (G.Adj i b ∧ ¬ G.Adj i a) ∨
      ((G.Adj i a ∧ G.Adj i b) ∧ ∃ h ∈ D, h ≠ i ∧ G.Adj h b ∧ ¬ G.Adj h a ∧
        ∀ c ∈ D, G.Adj c a ∨ G.Adj c b → c ≠ i → c ≠ h → r c < r h)) :
    HasFlexibleOrderFrom G W x := by
  obtain ⟨r₁, hr₁, e1, l1⟩ := exists_rank_insert hr ha
  have hb' : b ∉ insert a D := by simp [hb, hab.ne']
  obtain ⟨r₂, hr₂, e2, l2⟩ := exists_rank_insert hr₁ hb'
  have hWe : insert b (insert a D) = W := by
    ext u; simp only [Finset.mem_insert, hW]; tauto
  rw [hWe] at hr₂
  have e3 : ∀ u ∈ D, r₂ u = r u := fun u hu => by
    rw [e2 u (Finset.mem_insert_of_mem hu), e1 u hu]
  have l3 : r₂ a < r₂ b := l2 a (Finset.mem_insert_self _ _)
  have l4 : ∀ u ∈ D, r₂ u < r₂ a := fun u hu => by
    rw [e3 u hu, e2 a (Finset.mem_insert_self _ _), ← e1 u hu]; exact l1 u hu
  have hT : W \ {a, b} = D := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, hW]
    constructor
    · tauto
    · intro hu
      exact ⟨Or.inr (Or.inr hu), by rintro (rfl | rfl) <;> contradiction⟩
  have haW : a ∈ W := (hW a).2 (Or.inl rfl)
  have hbW : b ∈ W := (hW b).2 (Or.inr (Or.inl rfl))
  have hDW : ∀ u ∈ D, u ∈ W := fun u hu => (hW u).2 (Or.inr (Or.inr hu))
  let E := OGraph.induce G W r₂ hr₂
  have hEad : ∀ c ∈ D, ∀ q, q ∈ W → (E.graph.Adj c q ↔ G.Adj c q) := fun c hc q hq =>
    ⟨fun h => h.1, fun h => ⟨h, hDW c hc, hq⟩⟩
  have htop : ∀ u ∈ E.verts, u ≠ a → u ≠ b → E.rank u < E.rank a := fun u hu h1 h2 =>
    l4 u (((hW u).1 hu).resolve_left h1 |>.resolve_left h2)
  have hD' : IsFlexible (E.sub (E.verts \ {a, b}) Finset.sdiff_subset) :=
    isFlexible_sub_of_agree hf e3 hT _
  have hmemD : ∀ {c}, c ∈ E.verts \ {a, b} → c ∈ D := fun {c} hc => by
    have : c ∈ W \ {a, b} := hc
    rwa [hT] at this
  have hmemD' : ∀ {c}, c ∈ D → c ∈ E.verts \ {a, b} := fun {c} hc => by
    change c ∈ W \ {a, b}; rwa [hT]
  have hE1 : ∃ c, ExclusiveTo E (E.verts \ {a, b}) a b c := by
    obtain ⟨c, hc, h1, h2⟩ := hea
    exact ⟨c, hmemD' hc, (hEad c hc a haW).2 h1, fun h => h2 ((hEad c hc b hbW).1 h)⟩
  have hlast : IsLastContact E (E.verts \ {a, b}) a b i := by
    refine ⟨⟨hmemD' hi, hic.imp (hEad i hi a haW).2 (hEad i hi b hbW).2⟩, ?_⟩
    rintro c ⟨hc, hc'⟩ hci
    have hc := hmemD hc
    change r₂ c < r₂ i
    rw [e3 c hc, e3 i hi]
    exact himax c hc (hc'.imp (hEad c hc a haW).1 (hEad c hc b hbW).1) hci
  refine ⟨r₂, hr₂, fun u hu => ?_, ?_⟩
  · rcases (hW u).1 hu with rfl | rfl | hu
    · exact (l4 x hx).le
    · exact ((l4 x hx).trans l3).le
    · rw [e3 x hx, e3 u hu]; exact hmin u hu
  · have hEab : E.graph.Adj a b := ⟨hab, haW, hbW⟩
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h, hh, hhi, h3, h4, h5⟩
    · exact isFlexible_upper_pair_one (E := E) haW hbW hEab l3 htop hD' hE1 hlast
        (Or.inl ⟨hmemD' hi, (hEad i hi a haW).2 h1, fun h => h2 h.1⟩)
    · exact isFlexible_upper_pair_one (E := E) haW hbW hEab l3 htop hD' hE1 hlast
        (Or.inr ⟨hmemD' hi, (hEad i hi b hbW).2 h1, fun h => h2 h.1⟩)
    · refine isFlexible_upper_pair_two (E := E) (h := h) haW hbW hEab l3 htop hD' hE1 hlast
        ⟨hmemD' hi, (hEad i hi a haW).2 h1, (hEad i hi b hbW).2 h2⟩
        ⟨⟨hmemD' hh, Or.inr ((hEad h hh b hbW).2 h3)⟩, i, hlast, hhi, ?_⟩
        ⟨hmemD' hh, (hEad h hh b hbW).2 h3, fun h => h4 h.1⟩
      rintro c ⟨hc, hc'⟩ hci hch
      have hc := hmemD hc
      change r₂ c < r₂ h
      rw [e3 c hc, e3 h hh]
      exact h5 c hc (hc'.imp (hEad c hc a haW).1 (hEad c hc b hbW).1) hci hch

/-- The claim in the proof of `ind:four`: `a` and `b` are adjacent, `a` has an exclusive contact, and
if there is a common contact, then it is the only one and `b` has an exclusive contact, too.  Then
`a` and `b` can be appended in a suitable order (`lem:pair`). -/
theorem append_pair (H : HasFlexibleOrderFrom G D x) (hx : x ∈ D) {a b : V} (ha : a ∉ D)
    (hb : b ∉ D) (hab : G.Adj a b) (hW : ∀ u, u ∈ W ↔ u = a ∨ u = b ∨ u ∈ D)
    (hea : ∃ c ∈ D, G.Adj c a ∧ ¬ G.Adj c b) (z : V)
    (hcom : ∀ c ∈ D, G.Adj c a → G.Adj c b → c = z ∧ ∃ c' ∈ D, G.Adj c' b ∧ ¬ G.Adj c' a) :
    HasFlexibleOrderFrom G W x := by
  classical
  obtain ⟨r, hr, hmin, hf⟩ := H
  have hstrict : ∀ {S : Finset V} {i}, S ⊆ D → i ∈ S → (∀ c ∈ S, r c ≤ r i) → ∀ c ∈ S, c ≠ i →
      r c < r i := fun hS hi h c hc hci =>
    lt_of_le_of_ne (h c hc) fun e => hci (hr (hS hc) (hS hi) e)
  obtain ⟨c₀, hc₀, hca, hcb⟩ := hea
  let S := D.filter fun c => G.Adj c a ∨ G.Adj c b
  have hSD : S ⊆ D := Finset.filter_subset _ _
  obtain ⟨i, hiS, himax⟩ := S.exists_max_image r ⟨c₀, Finset.mem_filter.2 ⟨hc₀, Or.inl hca⟩⟩
  have himax' := hstrict hSD hiS himax
  obtain ⟨hi, hic⟩ := Finset.mem_filter.1 hiS
  have m1 : ∀ c ∈ D, G.Adj c a ∨ G.Adj c b → c ≠ i → r c < r i := fun c hc h =>
    himax' c (Finset.mem_filter.2 ⟨hc, h⟩)
  by_cases hia : G.Adj i a
  · by_cases hib : G.Adj i b
    · -- the greatest contact is common
      obtain ⟨hiz, c₁, hc₁, h1, h2⟩ := hcom i hi hia hib
      have hci : c₀ ≠ i := by rintro rfl; exact hcb hib
      obtain ⟨h, hhS, hhmax⟩ := (S.erase i).exists_max_image r
        ⟨c₀, Finset.mem_erase.2 ⟨hci, Finset.mem_filter.2 ⟨hc₀, Or.inl hca⟩⟩⟩
      have hhmax' := hstrict ((Finset.erase_subset _ _).trans hSD) hhS hhmax
      obtain ⟨hhi, hhS'⟩ := Finset.mem_erase.1 hhS
      obtain ⟨hh, hhc⟩ := Finset.mem_filter.1 hhS'
      have m2 : ∀ c ∈ D, G.Adj c a ∨ G.Adj c b → c ≠ i → c ≠ h → r c < r h := fun c hc h' hci =>
        hhmax' c (Finset.mem_erase.2 ⟨hci, Finset.mem_filter.2 ⟨hc, h'⟩⟩)
      have hnc : ¬ (G.Adj h a ∧ G.Adj h b) := fun h' =>
        hhi ((hcom h hh h'.1 h'.2).1.trans hiz.symm)
      by_cases hhb : G.Adj h b
      · exact append_core hmin hx hf ha hb hab hW ⟨c₀, hc₀, hca, hcb⟩ hi hic m1
          (Or.inr (Or.inr ⟨⟨hia, hib⟩, h, hh, hhi, hhb, fun h' => hnc ⟨h', hhb⟩, m2⟩))
      · have hha := hhc.resolve_right hhb
        exact append_core hmin hx hf hb ha hab.symm (fun u => by rw [hW]; tauto) ⟨c₁, hc₁, h1, h2⟩
          hi hic.symm (fun c hc h' => m1 c hc h'.symm)
          (Or.inr (Or.inr ⟨⟨hib, hia⟩, h, hh, hhi, hha, hhb, fun c hc h' => m2 c hc h'.symm⟩))
    · exact append_core hmin hx hf ha hb hab hW ⟨c₀, hc₀, hca, hcb⟩ hi hic m1 (Or.inl ⟨hia, hib⟩)
  · exact append_core hmin hx hf ha hb hab hW ⟨c₀, hc₀, hca, hcb⟩ hi hic m1
      (Or.inr (Or.inl ⟨hic.resolve_left hia, hia⟩))

/-- The standing assumptions of `ind:four` with `n ≥ 7`: `v` is a vertex of the connected graph on
`W`, `x ≠ v` is a vertex whose deletion leaves a connected graph, and `C` is a component of `G - v`
that does not contain `x` and contains at least two neighbours of `v`. -/
structure CompSetup (G : SimpleGraph V) (W : Finset V) (x v : V) (C : Finset V) : Prop where
  conn : Conn G W
  card : 7 ≤ W.card
  ih : RootBelow.{u} W.card
  hv : v ∈ W
  hx : x ∈ W
  hxv : x ≠ v
  conn' : Conn G (W.erase x)
  comp : IsComp G (W.erase v) C
  hxC : x ∉ C

namespace CompSetup

variable (S : CompSetup G W x v C)
include S

/-- The component is contained in `W`. -/
theorem sub : C ⊆ W := S.comp.sub.trans (Finset.erase_subset _ _)

/-- The centre does not belong to the component. -/
theorem hvC : v ∉ C := fun h => Finset.notMem_erase v W (S.comp.sub h)

/-- The neighbours of a vertex of `C` are `v` and vertices of `C`. -/
theorem out {a q : V} (ha : a ∈ C) (hq : q ∈ W) (h : G.Adj a q) : q = v ∨ q ∈ C := by
  by_cases e : q = v
  · exact Or.inl e
  · exact Or.inr (S.comp.closed a ha q (Finset.mem_erase.2 ⟨e, hq⟩) h)

/-- `C` is a component of `G - x - v`, too. -/
theorem comp' : IsComp G ((W.erase x).erase v) C where
  sub u hu := by
    have h1 := Finset.mem_erase.1 (S.comp.sub hu)
    exact Finset.mem_erase.2 ⟨h1.1, Finset.mem_erase.2 ⟨fun e => S.hxC (e ▸ hu), h1.2⟩⟩
  conn := S.comp.conn
  closed u hu w hw h := S.comp.closed u hu w (by
    simp only [Finset.mem_erase] at hw ⊢; tauto) h

/-- `C` contains neither `v` nor `x`. -/
theorem card_lt : C.card + 2 ≤ W.card := by
  have : C ⊆ (W.erase x).erase v := S.comp'.sub
  have h := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨S.hxv.symm, S.hv⟩),
    Finset.card_erase_of_mem S.hx] at h
  have := S.card
  omega

/-- **`ind:four` (iii)**: `C = {p, q, a₁, a₂}`, where `p` is adjacent to `v` and to `q`, and `a₁`,
`a₂` satisfy the hypotheses of `append_pair`. -/
theorem four_append {p q a₁ a₂ : V} (hC : Four C p q a₁ a₂) (hvp : G.Adj v p) (hpq : G.Adj p q)
    (ha : G.Adj a₁ a₂) (hea : ∃ c, (c = v ∨ c = p ∨ c = q) ∧ G.Adj c a₁ ∧ ¬ G.Adj c a₂) (z : V)
    (hcom : ∀ c, (c = v ∨ c = p ∨ c = q) → G.Adj c a₁ → G.Adj c a₂ → c = z ∧
      ∃ c', (c' = v ∨ c' = p ∨ c' = q) ∧ G.Adj c' a₂ ∧ ¬ G.Adj c' a₁) :
    HasFlexibleOrderFrom G W x := by
  have hpC : p ∈ C := (hC.mem p).2 (by simp)
  have hqC : q ∈ C := (hC.mem q).2 (by simp)
  have h1C : a₁ ∈ C := (hC.mem a₁).2 (by simp)
  have h2C : a₂ ∈ C := (hC.mem a₂).2 (by simp)
  obtain ⟨D, hD⟩ : ∃ D, D = insert q (insert p (W \ C)) := ⟨_, rfl⟩
  have hmem : ∀ u, u ∈ D ↔ u = q ∨ u = p ∨ (u ∈ W ∧ u ∉ C) := fun u => by simp [hD]
  have hWD : ∀ u, u ∈ W ↔ u = a₁ ∨ u = a₂ ∨ u ∈ D := by
    intro u
    rw [hmem]
    by_cases hu : u ∈ C
    · have := (hC.mem u).1 hu
      exact iff_of_true (S.sub hu) (by tauto)
    · constructor
      · exact fun h => Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hu⟩)))
      · rintro (rfl | rfl | rfl | rfl | h)
        · exact S.sub h1C
        · exact S.sub h2C
        · exact S.sub hqC
        · exact S.sub hpC
        · exact h.1
  have h1D : a₁ ∉ D := fun h => by
    rcases (hmem _).1 h with e | e | h
    · exact hC.bc e.symm
    · exact hC.ac e.symm
    · exact h.2 h1C
  have h2D : a₂ ∉ D := fun h => by
    rcases (hmem _).1 h with e | e | h
    · exact hC.bd e.symm
    · exact hC.ad e.symm
    · exact h.2 h2C
  have hxD : x ∈ D := (hmem x).2 (Or.inr (Or.inr ⟨S.hx, S.hxC⟩))
  have hcontact : ∀ c, (c = v ∨ c = p ∨ c = q) → c ∈ D := by
    rintro c (rfl | rfl | rfl) <;> rw [hmem]
    · exact Or.inr (Or.inr ⟨S.hv, S.hvC⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  have hcontact' : ∀ c ∈ D, ∀ a ∈ C, G.Adj c a → c = v ∨ c = p ∨ c = q := by
    intro c hc a ha hca
    rcases (hmem c).1 hc with rfl | rfl | ⟨h1, h2⟩
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ((S.out ha h1 hca.symm).resolve_right h2)
  have hcard : D.card + 2 = W.card := by
    have : W = insert a₁ (insert a₂ D) := by ext u; rw [hWD]; simp
    rw [this, Finset.card_insert_of_notMem (by simp [h1D, ha.ne]), Finset.card_insert_of_notMem h2D]
  have hDc : Conn G D := by
    rw [hD]
    exact ((conn_sdiff_comp S.conn S.hv S.comp).insert (Finset.mem_sdiff.2 ⟨S.hv, S.hvC⟩)
      hvp.symm).insert (Finset.mem_insert_self _ _) hpq.symm
  have hDx : Conn G (D.erase x) := by
    have e : D.erase x = insert q (insert p ((W.erase x) \ C)) := by
      ext u
      simp only [Finset.mem_erase, hmem, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · tauto
      · rintro (rfl | rfl | h)
        · exact ⟨fun e => S.hxC (e ▸ hqC), Or.inl rfl⟩
        · exact ⟨fun e => S.hxC (e ▸ hpC), Or.inr (Or.inl rfl)⟩
        · tauto
    rw [e]
    have hv' : v ∈ W.erase x := Finset.mem_erase.2 ⟨S.hxv.symm, S.hv⟩
    exact ((conn_sdiff_comp S.conn' hv' S.comp').insert (Finset.mem_sdiff.2 ⟨hv', S.hvC⟩)
      hvp.symm).insert (Finset.mem_insert_self _ _) hpq.symm
  have h7 := S.card
  have H : HasFlexibleOrderFrom G D x := hasOrder_of_rootBelow S.ih hDc (by omega) (by omega) hxD hDx
    ⟨p, (hmem p).2 (Or.inr (Or.inl rfl)), fun e => S.hxC (e ▸ hpC), fun h =>
      (S.out hpC S.hx h.symm).elim S.hxv S.hxC⟩
  refine append_pair H hxD h1D h2D ha hWD ?_ z ?_
  · obtain ⟨c, hc, h⟩ := hea
    exact ⟨c, hcontact c hc, h⟩
  · intro c hc h1 h2
    obtain ⟨h3, c', hc', h4⟩ := hcom c (hcontact' c hc a₁ h1C h1) h1 h2
    exact ⟨h3, c', hcontact c' hc', h4⟩

/-- **`ind:four` (ii)**: a vertex `u ∈ C` is adjacent to `v` and to all other vertices of `C`, and
`v` has a non-neighbour in `C`. -/
theorem four_universal (h4 : C.card = 4) {u : V} (hu : u ∈ C) (hvu : G.Adj v u)
    (huniv : ∀ w ∈ C, w ≠ u → G.Adj u w) (hn : ∃ y ∈ C, ¬ G.Adj v y) :
    ∃ p : Pack G v, p.D = C ∧ p.Full := by
  obtain ⟨y, hy, hvy⟩ := hn
  have h7 := S.card
  have hc := Finset.card_insert_of_notMem S.hvC
  obtain ⟨r, hr, h1, h2⟩ := hasOrder_of_rootBelow S.ih (S.comp.conn.insert hu hvu) (by omega)
    (by omega) (Finset.mem_insert_self v C) (by rw [Finset.erase_insert S.hvC]; exact S.comp.conn)
    ⟨y, Finset.mem_insert_of_mem hy, fun e => S.hvC (e ▸ hy), hvy⟩
  have huv : u ≠ v := fun e => S.hvC (e ▸ hu)
  obtain ⟨p, h3, -, h5⟩ := exists_pack_full_single S.hvC ⟨u, hu⟩ h1 h2 fun σ hσ e => by
    have := first_arm_visits hσ (u := u) (v := v) (Finset.mem_insert_of_mem hu)
      (Finset.mem_insert_self v C) huv h1 fun w hw hwu => ⟨?_, Finset.mem_insert_of_mem hu, hw⟩
    · rw [e, List.mem_singleton] at this; exact huv this
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hvu.symm
      · exact huniv w hw hwu
  exact ⟨p, h3, h5⟩

/-- **`ind:four` (i)**: transport of the strong double systems of `ind:fourfull`. -/
theorem four_full {K : SimpleGraph (Fin 5)} (hK : ∃ 𝔖, StrongDouble (natOrder K) 0 𝔖) {a b c d : V}
    (hC : Four C a b c d)
    (hadj : ∀ i j, i < j → (G.Adj (![v, a, b, c, d] i) (![v, a, b, c, d] j) ↔ K.Adj i j)) :
    ∃ p : Pack G v, p.D = C ∧ p.Full := by
  classical
  obtain ⟨𝔖, h𝔖⟩ := hK
  have haC : a ∈ C := (hC.mem a).2 (by simp)
  have hbC : b ∈ C := (hC.mem b).2 (by simp)
  have hcC : c ∈ C := (hC.mem c).2 (by simp)
  have hdC : d ∈ C := (hC.mem d).2 (by simp)
  have hne : ∀ {w}, w ∈ C → v ≠ w := fun hw e => S.hvC (e ▸ hw)
  let φ : Fin 5 → V := ![v, a, b, c, d]
  have hφ : Function.Injective φ := by
    have key : ∀ i j : Fin 5, i < j → φ i ≠ φ j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | exact hne haC
        | exact hne hbC
        | exact hne hcC
        | exact hne hdC
        | exact hC.ab
        | exact hC.ac
        | exact hC.ad
        | exact hC.bc
        | exact hC.bd
        | exact hC.cd
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (key i j h)
    · exact h
    · exact absurd e.symm (key j i h)
  let r : V → ℤ := fun w => ((Function.invFun φ w : Fin 5) : ℕ)
  have hr₀ : ∀ i, r (φ i) = (i : ℕ) := fun i => by
    simp only [r, Function.leftInverse_invFun hφ i]
  have himg : ∀ w, w ∈ (insert v C : Finset V) ↔ ∃ i, φ i = w := by
    intro w
    rw [Finset.mem_insert, hC.mem]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [φ]
  have hr : Set.InjOn r (insert v C : Finset V) := by
    intro w hw w' hw' e
    obtain ⟨i, rfl⟩ := (himg w).1 (Finset.mem_coe.1 hw)
    obtain ⟨j, rfl⟩ := (himg w').1 (Finset.mem_coe.1 hw')
    rw [hr₀, hr₀] at e
    exact congrArg φ (Fin.ext (by omega))
  obtain ⟨𝔗, h𝔗, -⟩ := Double.strongDouble_transport (φ := φ)
    (D' := OGraph.induce G (insert v C) r hr) hφ.injOn (by
      ext w
      change w ∈ insert v C ↔ w ∈ Finset.univ.image φ
      rw [himg]; simp) (fun i _ j _ => by
      have h1 := adj_iff_of_lt (K := K) (φ := φ) hadj i j
      exact ⟨fun h => h1.1 h.1, fun h => ⟨h1.2 h, (himg _).2 ⟨i, rfl⟩, (himg _).2 ⟨j, rfl⟩⟩⟩)
    (fun i _ j _ => by
      change r (φ i) < r (φ j) ↔ ((i : ℕ) : ℤ) < ((j : ℕ) : ℤ)
      rw [hr₀, hr₀]) h𝔖
  obtain ⟨p, h1, -, h2⟩ := exists_pack_strong (G := G) S.hvC ⟨a, haC⟩ ⟨𝔗, h𝔗⟩
  exact ⟨p, h1, h2⟩

/-- **`ind:four` (iii) for a square** `p q r s`, where `v` is adjacent to `p` and not to `q`. -/
theorem square_append {p q r s : V} (hC : Four C p q r s) (h1 : G.Adj p q) (h2 : G.Adj q r)
    (h3 : G.Adj r s) (h4 : G.Adj p s) (h5 : ¬ G.Adj p r) (h6 : ¬ G.Adj q s) (hp : G.Adj v p) :
    HasFlexibleOrderFrom G W x := by
  refine S.four_append hC hp h1 h3 ⟨q, Or.inr (Or.inr rfl), h2, h6⟩ v ?_
  rintro c (rfl | rfl | rfl) k1 k2
  · exact ⟨rfl, p, Or.inr (Or.inl rfl), h4, h5⟩
  · exact absurd k1 h5
  · exact absurd k2 h6

/-- **`ind:four` (iii) for a paw** with the triangle `a, b, c` and the leaf `d` at `a`, where `v` is
adjacent to `b` and not to `a`. -/
theorem paw_append {a b c d : V} (hC : Four C a b c d) (h1 : G.Adj a b) (h2 : G.Adj a c)
    (h3 : G.Adj a d) (h4 : G.Adj b c) (h5 : ¬ G.Adj b d) (h6 : ¬ G.Adj c d) (ha : ¬ G.Adj v a)
    (hb : G.Adj v b) : HasFlexibleOrderFrom G W x := by
  have hC' : Four C b c a d := ⟨fun u => by rw [hC.mem]; tauto, hC.bc, hC.ab.symm, hC.bd,
    hC.ac.symm, hC.cd, hC.ad⟩
  refine S.four_append hC' hb h4 h3 ⟨b, Or.inr (Or.inl rfl), h1.symm, h5⟩ v ?_
  rintro w (rfl | rfl | rfl) k1 k2
  · exact absurd k1 ha
  · exact absurd k2 h5
  · exact absurd k2 h6

/-- **`ind:four` (iii) for a diamond** in which `c` and `d` are not adjacent, where `v` is adjacent
to `c` and `d` and not to `a` and `b`. -/
theorem diamond_append {a b c d : V} (hC : Four C a b c d) (h1 : G.Adj a b) (h2 : G.Adj a c)
    (h4 : G.Adj b c) (h5 : G.Adj b d) (h6 : ¬ G.Adj c d) (hb : ¬ G.Adj v b)
    (hc : G.Adj v c) (hd : G.Adj v d) : HasFlexibleOrderFrom G W x := by
  have hC' : Four C c a b d := ⟨fun u => by rw [hC.mem]; tauto, hC.ac.symm, hC.bc.symm, hC.cd,
    hC.ab, hC.ad, hC.bd⟩
  refine S.four_append hC' hc h2.symm h5 ⟨c, Or.inr (Or.inl rfl), h4.symm, h6⟩ a ?_
  rintro w (rfl | rfl | rfl) k1 k2
  · exact absurd k1 hb
  · exact absurd k2 h6
  · exact ⟨rfl, v, Or.inl rfl, hd, hb⟩

omit [DecidableEq V] S in
/-- The adjacency of five vertices, pair by pair. -/
theorem adj_five {K : SimpleGraph (Fin 5)} {a b c d : V} (h01 : G.Adj v a ↔ K.Adj 0 1)
    (h02 : G.Adj v b ↔ K.Adj 0 2) (h03 : G.Adj v c ↔ K.Adj 0 3) (h04 : G.Adj v d ↔ K.Adj 0 4)
    (h12 : G.Adj a b ↔ K.Adj 1 2) (h13 : G.Adj a c ↔ K.Adj 1 3) (h14 : G.Adj a d ↔ K.Adj 1 4)
    (h23 : G.Adj b c ↔ K.Adj 2 3) (h24 : G.Adj b d ↔ K.Adj 2 4) (h34 : G.Adj c d ↔ K.Adj 3 4) :
    ∀ i j, i < j → (G.Adj (![v, a, b, c, d] i) (![v, a, b, c, d] j) ↔ K.Adj i j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | exact h01
    | exact h02
    | exact h03
    | exact h04
    | exact h12
    | exact h13
    | exact h14
    | exact h23
    | exact h24
    | exact h34

/-- **`ind:four` (i)** for a square. -/
theorem square_full (f : ∃ 𝔖, StrongDouble (natOrder squareFull) 0 𝔖) {a b c d : V}
    (hC : Four C a b c d) (k1 : G.Adj a b) (k2 : G.Adj b c) (k3 : G.Adj c d) (k4 : G.Adj a d)
    (k5 : ¬ G.Adj a c) (k6 : ¬ G.Adj b d) (va : G.Adj v a)
    (vb : G.Adj v b) (vc : G.Adj v c) (vd : G.Adj v d) :
    ∃ p : Pack G v, p.D = C ∧ p.Full := by
  have key : ∀ i j, squareFull.Adj i j ↔ i ≠ j ∧ (i = 0 ∨ j = 0 ∨
      (i, j) ∈ [(1, 2), (2, 1), (1, 4), (4, 1), (2, 3), (3, 2), (3, 4), (4, 3)]) := by
    unfold squareFull
    simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  refine S.four_full f hC (adj_five ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> rw [key] <;> first
    | exact iff_of_true (by assumption) (by decide)
    | exact iff_of_false (by assumption) (by decide)

/-- **`ind:four` (i)** for a diamond. -/
theorem diamond_full (f : ∃ 𝔖, StrongDouble (natOrder diamondFull) 0 𝔖) {a b c d : V}
    (hC : Four C a b c d) (k1 : G.Adj a b) (k2 : G.Adj a c) (k3 : G.Adj a d) (k4 : G.Adj b c)
    (k5 : G.Adj b d) (k6 : ¬ G.Adj c d) (va : G.Adj v a)
    (vb : G.Adj v b) (vc : G.Adj v c) (vd : G.Adj v d) :
    ∃ p : Pack G v, p.D = C ∧ p.Full := by
  have hC' : Four C c a d b := ⟨fun u => by rw [hC.mem]; tauto, hC.ac.symm, hC.cd, hC.bc.symm,
    hC.ad, hC.ab, hC.bd.symm⟩
  have k2' := k2.symm
  have k4' := k4.symm
  have k5' := k5.symm
  have key : ∀ i j, diamondFull.Adj i j ↔ i ≠ j ∧ (i, j) ≠ (1, 3) ∧ (i, j) ≠ (3, 1) := by
    unfold diamondFull
    simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  refine S.four_full f hC' (adj_five ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> rw [key] <;> first
    | exact iff_of_true (by assumption) (by decide)
    | exact iff_of_false (by assumption) (by decide)

/-- **`ind:four` (i)** for a paw. -/
theorem paw_full (f : ∃ 𝔖, StrongDouble (natOrder pawFull) 0 𝔖) {a b c d : V}
    (hC : Four C a b c d) (k1 : G.Adj a b) (k2 : G.Adj a c) (k3 : G.Adj a d) (k4 : G.Adj b c)
    (k5 : ¬ G.Adj b d) (k6 : ¬ G.Adj c d) (va : G.Adj v a)
    (vb : G.Adj v b) (vc : G.Adj v c) (vd : G.Adj v d) :
    ∃ p : Pack G v, p.D = C ∧ p.Full := by
  have hC' : Four C d a b c := ⟨fun u => by rw [hC.mem]; tauto, hC.ad.symm, hC.bd.symm,
    hC.cd.symm, hC.ab, hC.ac, hC.bc⟩
  have k3' := k3.symm
  have k5' : ¬ G.Adj d b := fun h => k5 h.symm
  have k6' : ¬ G.Adj d c := fun h => k6 h.symm
  have key : ∀ i j, pawFull.Adj i j ↔ i ≠ j ∧ (i, j) ∉ [((1 : Fin 5), (3 : Fin 5)), (3, 1), (1, 4),
      (4, 1)] := by
    unfold pawFull
    simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  refine S.four_full f hC' (adj_five ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> rw [key] <;> first
    | exact iff_of_true (by assumption) (by decide)
    | exact iff_of_false (by assumption) (by decide)

/-- **`ind:four`** for a square with a neighbour of `v`: part (iii). -/
theorem square_unit {a b c d : V} (hC : Four C a b c d)
    (k1 : G.Adj a b) (k2 : G.Adj b c) (k3 : G.Adj c d) (k4 : G.Adj a d)
    (k5 : ¬ G.Adj a c) (k6 : ¬ G.Adj b d)
    {n₁ : V} (hm₁ : n₁ = a ∨ n₁ = b ∨ n₁ = c ∨ n₁ = d) (hv₁ : G.Adj v n₁) :
    HasFlexibleOrderFrom G W x := by
  -- the square
  by_cases va : G.Adj v a
  · by_cases vb : G.Adj v b
    · by_cases vc : G.Adj v c
      · -- `v` is adjacent to `a, b, c` and not to `d`
        have hC' : Four C c d a b := ⟨fun u => by rw [hC.mem]; tauto, hC.cd, hC.ac.symm,
          hC.bc.symm, hC.ad.symm, hC.bd.symm, hC.ab⟩
        exact S.square_append hC' k3 k4.symm k1 k2.symm (fun h => k5 h.symm)
          (fun h => k6 h.symm) vc
      · have hC' : Four C b c d a := ⟨fun u => by rw [hC.mem]; tauto, hC.bc, hC.bd,
          hC.ab.symm, hC.cd, hC.ac.symm, hC.ad.symm⟩
        exact S.square_append hC' k2 k3 k4.symm k1.symm k6 (fun h => k5 h.symm) vb
    · exact S.square_append hC k1 k2 k3 k4 k5 k6 va
  · -- `v` is adjacent to a vertex different from `a`
    rcases hm₁ with rfl | rfl | rfl | rfl
    · exact absurd hv₁ va
    · have hC' : Four C n₁ c d a := ⟨fun u => by rw [hC.mem]; tauto, hC.bc, hC.bd,
        hC.ab.symm, hC.cd, hC.ac.symm, hC.ad.symm⟩
      exact S.square_append hC' k2 k3 k4.symm k1.symm k6 (fun h => k5 h.symm) hv₁
    · have hC' : Four C n₁ d a b := ⟨fun u => by rw [hC.mem]; tauto, hC.cd, hC.ac.symm,
        hC.bc.symm, hC.ad.symm, hC.bd.symm, hC.ab⟩
      exact S.square_append hC' k3 k4.symm k1 k2.symm (fun h => k5 h.symm)
        (fun h => k6 h.symm) hv₁
    · have hC' : Four C n₁ a b c := ⟨fun u => by rw [hC.mem]; tauto, hC.ad.symm, hC.bd.symm,
        hC.cd.symm, hC.ab, hC.ac, hC.bc⟩
      exact S.square_append hC' k4.symm k1 k2 k3.symm (fun h => k6 h.symm) k5 hv₁

/-- **`ind:four`** for a diamond with two neighbours of `v`: part (ii) or (iii). -/
theorem diamond_unit {a b c d : V} (hC : Four C a b c d)
    (k1 : G.Adj a b) (k2 : G.Adj a c) (k3 : G.Adj a d) (k4 : G.Adj b c)
    (k5 : G.Adj b d) (k6 : ¬ G.Adj c d)
    (huniv : ∀ {u}, u ∈ C → G.Adj v u → (∀ w, w = a ∨ w = b ∨ w = c ∨ w = d → w ≠ u →
      G.Adj u w) → ∃ p : Pack G v, p.D = C ∧ p.Full)
    {n₁ : V} (hm₁ : n₁ = a ∨ n₁ = b ∨ n₁ = c ∨ n₁ = d) (hv₁ : G.Adj v n₁)
    {n₂ : V} (hm₂ : n₂ = a ∨ n₂ = b ∨ n₂ = c ∨ n₂ = d) (hnn : n₁ ≠ n₂) (hv₂ : G.Adj v n₂) :
    HasFlexibleOrderFrom G W x ∨ ∃ p : Pack G v, p.D = C ∧ p.Full := by
  have haC : a ∈ C := (hC.mem a).2 (by simp)
  have hbC : b ∈ C := (hC.mem b).2 (by simp)
  -- the diamond
  by_cases va : G.Adj v a
  · refine Or.inr (huniv haC va ?_)
    rintro w (rfl | rfl | rfl | rfl) hw
    exacts [absurd rfl hw, k1, k2, k3]
  by_cases vb : G.Adj v b
  · refine Or.inr (huniv hbC vb ?_)
    rintro w (rfl | rfl | rfl | rfl) hw
    exacts [k1.symm, absurd rfl hw, k4, k5]
  have key : ∀ {n}, (n = a ∨ n = b ∨ n = c ∨ n = d) → G.Adj v n → n = c ∨ n = d := by
    rintro n (rfl | rfl | h) h'
    · exact absurd h' va
    · exact absurd h' vb
    · exact h
  have hcd : G.Adj v c ∧ G.Adj v d := by
    rcases key hm₁ hv₁ with rfl | rfl <;> rcases key hm₂ hv₂ with rfl | rfl
    · exact absurd rfl hnn
    · exact ⟨hv₁, hv₂⟩
    · exact ⟨hv₂, hv₁⟩
    · exact absurd rfl hnn
  exact Or.inl (S.diamond_append hC k1 k2 k4 k5 k6 vb hcd.1 hcd.2)

/-- **`ind:four`** for a paw with two neighbours of `v`: part (ii) or (iii). -/
theorem paw_unit {a b c d : V} (hC : Four C a b c d)
    (k1 : G.Adj a b) (k2 : G.Adj a c) (k3 : G.Adj a d) (k4 : G.Adj b c)
    (k5 : ¬ G.Adj b d) (k6 : ¬ G.Adj c d)
    (huniv : ∀ {u}, u ∈ C → G.Adj v u → (∀ w, w = a ∨ w = b ∨ w = c ∨ w = d → w ≠ u →
      G.Adj u w) → ∃ p : Pack G v, p.D = C ∧ p.Full)
    {n₁ : V} (hm₁ : n₁ = a ∨ n₁ = b ∨ n₁ = c ∨ n₁ = d) (hv₁ : G.Adj v n₁)
    {n₂ : V} (hm₂ : n₂ = a ∨ n₂ = b ∨ n₂ = c ∨ n₂ = d) (hnn : n₁ ≠ n₂) (hv₂ : G.Adj v n₂) :
    HasFlexibleOrderFrom G W x ∨ ∃ p : Pack G v, p.D = C ∧ p.Full := by
  have haC : a ∈ C := (hC.mem a).2 (by simp)
  -- the paw
  by_cases va : G.Adj v a
  · refine Or.inr (huniv haC va ?_)
    rintro w (rfl | rfl | rfl | rfl) hw
    exacts [absurd rfl hw, k1, k2, k3]
  left
  by_cases vb : G.Adj v b
  · exact S.paw_append hC k1 k2 k3 k4 k5 k6 va vb
  by_cases vc : G.Adj v c
  · have hC' : Four C a c b d := ⟨fun u => by rw [hC.mem]; tauto, hC.ac, hC.ab, hC.ad,
      hC.bc.symm, hC.cd, hC.bd⟩
    exact S.paw_append hC' k2 k1 k3 k4.symm k6 k5 va vc
  exfalso
  have key : ∀ {n}, (n = a ∨ n = b ∨ n = c ∨ n = d) → G.Adj v n → n = d := by
    rintro n (rfl | rfl | rfl | h) h'
    · exact absurd h' va
    · exact absurd h' vb
    · exact absurd h' vc
    · exact h
  exact hnn ((key hm₁ hv₁).trans (key hm₂ hv₂).symm)

/-- **Lemma `ind:four`** for `n ≥ 7`.  Let `C` be a square, a diamond or a paw that contains at least
two neighbours of `v`.  Then the whole graph has a flexible order with smallest vertex `x` (part
(iii)), or `C` is a fully linked unit at `v` (a double unit in part (i) and a single unit in part
(ii)). -/
theorem four_unit (hfull : FourFullStatement)
    (h2 : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) {a b c d : V} (hC : Four C a b c d)
    (hs : (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj a d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d) ∨
       (G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ ¬ G.Adj c d) ∨
       (G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d)) :
    HasFlexibleOrderFrom G W x ∨ ∃ p : Pack G v, p.D = C ∧ p.Full := by
  have haC : a ∈ C := (hC.mem a).2 (by simp)
  have hbC : b ∈ C := (hC.mem b).2 (by simp)
  have hcC : c ∈ C := (hC.mem c).2 (by simp)
  have hdC : d ∈ C := (hC.mem d).2 (by simp)
  have h4 : C.card = 4 := by
    have : C = {a, b, c, d} := by ext u; rw [hC.mem]; simp
    rw [this, Finset.card_insert_of_notMem (by simp [hC.ab, hC.ac, hC.ad]),
      Finset.card_insert_of_notMem (by simp [hC.bc, hC.bd]), Finset.card_pair hC.cd]
  obtain ⟨f1, f2, f3⟩ := hfull
  by_cases hall : G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj v d
  · -- part (i)
    obtain ⟨va, vb, vc, vd⟩ := hall
    right
    rcases hs with ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩
    · exact S.square_full f1 hC k1 k2 k3 k4 k5 k6 va vb vc vd
    · exact S.diamond_full f2 hC k1 k2 k3 k4 k5 k6 va vb vc vd
    · exact S.paw_full f3 hC k1 k2 k3 k4 k5 k6 va vb vc vd
  · have hn : ∃ y ∈ C, ¬ G.Adj v y := by
      by_contra h
      push Not at h
      exact hall ⟨h a haC, h b hbC, h c hcC, h d hdC⟩
    have huniv : ∀ {u}, u ∈ C → G.Adj v u → (∀ w, w = a ∨ w = b ∨ w = c ∨ w = d → w ≠ u →
        G.Adj u w) → ∃ p : Pack G v, p.D = C ∧ p.Full := fun hu hvu h =>
      S.four_universal h4 hu hvu (fun w hw => h w ((hC.mem w).1 hw)) hn
    obtain ⟨n₁, hn₁, n₂, hn₂, hnn, hv₁, hv₂⟩ := h2
    have hm₁ := (hC.mem n₁).1 hn₁
    have hm₂ := (hC.mem n₂).1 hn₂
    rcases hs with ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩
    · exact Or.inl (S.square_unit hC k1 k2 k3 k4 k5 k6 hm₁ hv₁)
    · exact S.diamond_unit hC k1 k2 k3 k4 k5 k6 huniv hm₁ hv₁ hm₂ hnn hv₂
    · exact S.paw_unit hC k1 k2 k3 k4 k5 k6 huniv hm₁ hv₁ hm₂ hnn hv₂

end CompSetup

end Eppdc.Leaf
